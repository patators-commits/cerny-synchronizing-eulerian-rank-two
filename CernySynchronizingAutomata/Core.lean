module

public import CernySynchronizingAutomata.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

namespace Stage3Shunt

variable {α σ : Type}

abbrev CutDeck (σ : Type) := Set σ → Set σ → Prop

def A (M : DFA α σ) : CutDeck σ :=
  fun S T => ∃ a : α, ∀ q ∈ S, M.step q a ∈ T

def J (D : CutDeck σ) : ℕ → Set σ → Prop
  | 0, S => ∃ p : σ, ∀ q ∈ S, q = p
  | k + 1, S => J D k S ∨ ∃ T : Set σ, D S T ∧ J D k T

def IsCutHeight (d : Set σ → ℕ) : Prop :=
  Monotone d ∧
  (∀ S : Set σ, d S = 0 ↔ ∃ p : σ, ∀ q ∈ S, q = p) ∧
  ∀ S : Set σ, 0 < d S → ∃ f : σ → σ,
    d (f '' S) + 1 = d S ∧
    ∀ X : Set σ, d X ≤ d (f '' X) + 1

lemma J_iff_word (M : DFA α σ) (k : ℕ) (S : Set σ) :
    J (A M) k S ↔
      ∃ w : List α, w.length ≤ k ∧
        ∃ p : σ, ∀ q ∈ S, M.evalFrom q w = p := by
  induction k generalizing S with
  | zero =>
    rw [J]
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨[], le_rfl, p, hp⟩
    · rintro ⟨w, hw, p, hp⟩
      cases w with
      | nil => exact ⟨p, hp⟩
      | cons a w =>
        change w.length + 1 ≤ 0 at hw
        omega
  | succ k ih =>
    rw [J]
    constructor
    · rintro (hs | ⟨T, ⟨a, ha⟩, ht⟩)
      · obtain ⟨w, hw, p, hp⟩ := (ih S).mp hs
        exact ⟨w, hw.trans (Nat.le_succ k), p, hp⟩
      · obtain ⟨w, hw, p, hp⟩ := (ih T).mp ht
        exact ⟨a :: w, Nat.succ_le_succ hw, p,
          fun q hq => hp (M.step q a) (ha q hq)⟩
    · rintro ⟨w, hw, p, hp⟩
      cases w with
      | nil =>
        exact Or.inl ((ih S).mpr ⟨[], Nat.zero_le k, p, hp⟩)
      | cons a w =>
        let T : Set σ := {x | M.evalFrom x w = p}
        have hA : A M S T := ⟨a, fun q hq => hp q hq⟩
        exact Or.inr ⟨T, hA, (ih T).mpr
          ⟨w, Nat.le_of_succ_le_succ hw, p, fun _ hx => hx⟩⟩

lemma levels (M : DFA α σ) (h : M.IsSynchronizing) :
    ∃ d : Set σ → ℕ, ∀ (S : Set σ) (k : ℕ),
      d S ≤ k ↔ J (A M) k S := by
  classical
  obtain ⟨w, p, hp⟩ := h
  have hx : ∀ S : Set σ, ∃ k : ℕ, J (A M) k S := by
    intro S
    exact ⟨w.length, (J_iff_word M w.length S).mpr
      ⟨w, le_rfl, p, fun q _ => hp q⟩⟩
  refine ⟨fun S => Nat.find (hx S), ?_⟩
  intro S k
  constructor
  · intro hle
    obtain ⟨v, hv, r, hr⟩ :=
      (J_iff_word M (Nat.find (hx S)) S).mp (Nat.find_spec (hx S))
    exact (J_iff_word M k S).mpr ⟨v, hv.trans hle, r, hr⟩
  · intro hk
    exact Nat.find_min' (hx S) hk

lemma cut_height (M : DFA α σ) (d : Set σ → ℕ)
    (hd : ∀ (S : Set σ) (k : ℕ), d S ≤ k ↔ J (A M) k S) :
    IsCutHeight d := by
  have hself : ∀ S : Set σ, J (A M) (d S) S :=
    fun S => (hd S (d S)).mp le_rfl
  have hm : Monotone d := by
    intro S T hST
    obtain ⟨w, hw, p, hp⟩ :=
      (J_iff_word M (d T) T).mp (hself T)
    exact (hd S (d T)).mpr ((J_iff_word M (d T) S).mpr
      ⟨w, hw, p, fun q hq => hp q (hST hq)⟩)
  have hstep : ∀ (a : α) (X : Set σ),
      d X ≤ d ((fun q => M.step q a) '' X) + 1 := by
    intro a X
    let Y : Set σ := (fun q => M.step q a) '' X
    have he : A M X Y :=
      ⟨a, fun q hq => ⟨q, hq, rfl⟩⟩
    apply (hd X (d Y + 1)).mpr
    rw [J]
    exact Or.inr ⟨Y, he, hself Y⟩
  refine ⟨hm, ?_, ?_⟩
  · intro S
    have h0 : d S = 0 ↔ d S ≤ 0 := by omega
    rw [h0, hd S 0, J]
  · intro S hS
    have hnext : J (A M) (d S - 1 + 1) S :=
      (hd S (d S - 1 + 1)).mp (by omega)
    rw [J] at hnext
    rcases hnext with hprev | ⟨T, ⟨a, ha⟩, hT⟩
    · have hbad : d S ≤ d S - 1 :=
        (hd S (d S - 1)).mpr hprev
      omega
    · let f : σ → σ := fun q => M.step q a
      have hsub : f '' S ⊆ T := by
        rintro _ ⟨q, hq, rfl⟩
        exact ha q hq
      have hlow : d (f '' S) ≤ d S - 1 :=
        (hm hsub).trans ((hd T (d S - 1)).mpr hT)
      have hupp : d S ≤ d (f '' S) + 1 := hstep a S
      exact ⟨f, by omega, hstep a⟩

lemma realization (d : Set σ → ℕ) (h : IsCutHeight d) :
    ∃ (β : Type) (N : DFA β σ), N.IsSynchronizing ∧
      ∀ (S : Set σ) (k : ℕ), d S ≤ k ↔ J (A N) k S := by
  have he : d ∅ = 0 := by
    by_contra hn
    obtain ⟨f, hf, _⟩ := h.2.2 ∅ (Nat.pos_of_ne_zero hn)
    rw [Set.image_empty] at hf
    omega
  obtain ⟨p, _⟩ := (h.2.1 ∅).mp he
  let β := {f : σ → σ // ∀ X : Set σ, d X ≤ d (f '' X) + 1}
  let N : DFA β σ :=
    { step := fun q a => a.val q
      start := p
      accept := ∅ }
  have hd : ∀ (S : Set σ) (k : ℕ), d S ≤ k ↔ J (A N) k S := by
    intro S k
    induction k generalizing S with
    | zero =>
      have hz : d S ≤ 0 ↔ d S = 0 := by omega
      rw [hz, h.2.1 S, J]
    | succ k ih =>
      rw [J]
      constructor
      · intro hs
        by_cases ht : d S ≤ k
        · exact Or.inl ((ih S).mp ht)
        obtain ⟨f, hf, hg⟩ := h.2.2 S (by omega)
        let a : β := ⟨f, hg⟩
        exact Or.inr ⟨f '' S, ⟨a, fun q hq => ⟨q, hq, rfl⟩⟩,
          (ih (f '' S)).mp (by omega)⟩
      · rintro (hs | ⟨T, ⟨a, ha⟩, ht⟩)
        · exact ((ih S).mpr hs).trans (Nat.le_succ k)
        · have hsub : a.val '' S ⊆ T := by
            rintro _ ⟨q, hq, rfl⟩
            exact ha q hq
          exact (a.property S).trans
            (Nat.succ_le_succ ((h.1 hsub).trans ((ih T).mpr ht)))
  obtain ⟨w, _, q, hq⟩ :=
    (J_iff_word N (d Set.univ) Set.univ).mp
      ((hd Set.univ (d Set.univ)).mp le_rfl)
  exact ⟨β, N, ⟨w, q, fun x => hq x (Set.mem_univ x)⟩, hd⟩

lemma prepend (M : DFA α σ) (d : Set σ → ℕ)
    (hd : ∀ (S : Set σ) (k : ℕ), d S ≤ k ↔ J (A M) k S)
    (u : List α) {S T : Set σ}
    (hu : ∀ q ∈ S, M.evalFrom q u ∈ T) :
    d S ≤ d T + u.length := by
  obtain ⟨w, hw, p, hp⟩ :=
    (J_iff_word M (d T) T).mp ((hd T (d T)).mp le_rfl)
  have ha : ∀ (v : List α) (q : σ),
      M.evalFrom q (v ++ w) = M.evalFrom (M.evalFrom q v) w := by
    intro v
    induction v with
    | nil => intro q; rfl
    | cons a v ih => intro q; exact ih (M.step q a)
  apply (hd S _).mpr
  apply (J_iff_word M _ S).mpr
  refine ⟨u ++ w, ?_, p, ?_⟩
  · rw [List.length_append]
    omega
  · intro q hq
    rw [ha]
    exact hp _ (hu q hq)

lemma pair_bound [Fintype σ] (d : Set σ → ℕ)
    (h : IsCutHeight d) (x y : σ) :
    d {x, y} ≤ (Fintype.card σ).choose 2 := by
  classical
  let P := (Finset.univ : Finset σ).powersetCard 2
  have hc : Finset.range (d {x, y}) ⊆
      P.image (fun s : Finset σ => d (↑s) - 1) := by
    intro k hk
    have hlt := Finset.mem_range.mp hk
    have aux : ∀ i : ℕ, ∀ a b : σ, d {a, b} = k + 1 + i →
        ∃ r s : σ, d {r, s} = k + 1 := by
      intro i
      induction i with
      | zero =>
        intro a b hab
        exact ⟨a, b, by omega⟩
      | succ i ih =>
        intro a b hab
        obtain ⟨f, hf, _⟩ := h.2.2 {a, b} (by omega)
        rw [Set.image_insert_eq, Set.image_singleton] at hf
        exact ih (f a) (f b) (by omega)
    obtain ⟨a, b, hab⟩ :=
      aux (d {x, y} - (k + 1)) x y (by omega)
    have hne : a ≠ b := by
      intro he
      subst b
      have hz : d {a, a} = 0 := (h.2.1 _).mpr ⟨a, by simp⟩
      omega
    refine Finset.mem_image.mpr ⟨{a, b}, ?_, ?_⟩
    · exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by simp [hne]⟩
    · simp [hab]
  have hb := (Finset.card_le_card hc).trans Finset.card_image_le
  simpa only [P, Finset.card_range, Finset.card_powersetCard,
    Finset.card_univ] using hb

lemma forward_bound [Fintype σ] (M : DFA α σ) (d : Set σ → ℕ)
    (hd : ∀ (S : Set σ) (k : ℕ), d S ≤ k ↔ J (A M) k S)
    (B : ℕ) (hB : ∀ x y : σ, d {x, y} ≤ B) :
    d Set.univ ≤ (Fintype.card σ - 2) * B + 1 := by
  classical
  have h := cut_height M d hd
  have aux : ∀ k : ℕ, ∀ s : Finset σ, s.card ≤ k + 1 →
      d (↑s) ≤ k * B := by
    intro k
    induction k with
    | zero =>
      intro s hs
      have hz : d (↑s) = 0 := by
        apply (h.2.1 _).mpr
        by_cases he : s.Nonempty
        · obtain ⟨x, hx⟩ := he
          refine ⟨x, ?_⟩
          intro y hy
          by_contra hne
          have ht : 1 < s.card :=
            Finset.one_lt_card.mpr ⟨y, hy, x, hx, hne⟩
          omega
        · exact ⟨M.start, fun y hy => (he ⟨y, hy⟩).elim⟩
      simp [hz]
    | succ k ih =>
      intro s hs
      rw [Nat.succ_mul]
      by_cases hsmall : s.card ≤ k + 1
      · have ht := ih s hsmall
        omega
      obtain ⟨x, hx, y, hy, hne⟩ :=
        Finset.one_lt_card.mp (show 1 < s.card by omega)
      obtain ⟨u, hu, p, hp⟩ :=
        (J_iff_word M B {x, y}).mp ((hd _ B).mp (hB x y))
      let f : σ → σ := fun q => M.evalFrom q u
      have hxy : f x = f y :=
        (hp x (by simp)).trans (hp y (by simp)).symm
      have hlt : (s.image f).card < s.card := by
        refine lt_of_le_of_ne Finset.card_image_le ?_
        intro he
        have hi : Set.InjOn f (↑s : Set σ) :=
          Finset.card_image_iff.mp he
        exact hne (hi hx hy hxy)
      have ht := ih (s.image f) (by omega)
      have hp' : d (↑s) ≤ d (↑(s.image f)) + u.length :=
        prepend M d hd u
          (fun q hq => Finset.mem_image.mpr ⟨q, hq, rfl⟩)
      omega
  by_cases hz : d Set.univ = 0
  · omega
  obtain ⟨f, hf, _⟩ :=
    h.2.2 Set.univ (Nat.pos_of_ne_zero hz)
  let s := (Finset.univ : Finset σ).image f
  have he : (↑s : Set σ) = f '' Set.univ := by
    ext q
    simp [s]
  rw [← he] at hf
  have hlt : s.card < Fintype.card σ := by
    by_contra! hn
    have hs : s = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by simpa using hn)
    rw [hs, Finset.coe_univ] at hf
    omega
  have hb := aux (Fintype.card σ - 2) s (by omega)
  omega

set_option maxHeartbeats 800000 in
lemma short_test [Fintype σ] (M : DFA α σ) (f : σ → ℚ)
    (hx : ∃ w : List α, (∑ q : σ, f (M.evalFrom q w)) ≠ 0) :
    ∃ w : List α, w.length < Fintype.card σ ∧
      (∑ q : σ, f (M.evalFrom q w)) ≠ 0 := by
  classical
  let R (w : List α) : σ → ℚ := fun q => f (M.evalFrom q w)
  let V (k : ℕ) : Submodule ℚ (σ → ℚ) :=
    Submodule.span ℚ {g | ∃ w : List α, w.length < k ∧ R w = g}
  have gen (k : ℕ) (w : List α) (hw : w.length < k) :
      R w ∈ V k :=
    Submodule.subset_span ⟨w, hw, rfl⟩
  have hm : Monotone V := by
    intro i j hij
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    exact gen j w (hw.trans_le hij)
  have stable (k : ℕ) (hs : V (k + 1) ≤ V k) (w : List α) :
      R w ∈ V k := by
    induction w with
    | nil => exact hs (gen (k + 1) [] (by simp))
    | cons a w ih =>
      let T : (σ → ℚ) →ₗ[ℚ] (σ → ℚ) :=
        { toFun := fun g q => g (M.step q a)
          map_add' := by intro g r; rfl
          map_smul' := by intro c g; rfl }
      have ht : V k ≤ (V (k + 1)).comap T := by
        apply Submodule.span_le.mpr
        rintro _ ⟨v, hv, rfl⟩
        change R (a :: v) ∈ V (k + 1)
        exact gen _ _ (by simp only [List.length_cons]; omega)
      change T (R w) ∈ V k
      exact hs (ht ih)
  let L : (σ → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun g => ∑ q : σ, g q
      map_add' := by intro g r; simp [Finset.sum_add_distrib]
      map_smul' := by intro c g; simp [Finset.mul_sum] }
  obtain ⟨w, hw⟩ := hx
  by_contra hn
  have hk : V (Fintype.card σ) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    change (∑ q : σ, f (M.evalFrom q v)) = 0
    by_contra h
    exact hn ⟨v, hv, h⟩
  have hout : R w ∉ V (Fintype.card σ) := fun h => hw (hk h)
  have hd : ∀ k : ℕ, k ≤ Fintype.card σ + 1 →
      k ≤ Module.finrank ℚ (V k) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro h
      have hs : V k < V (k + 1) := by
        refine lt_of_le_not_ge (hm (Nat.le_succ k)) ?_
        intro he
        exact hout (hm (show k ≤ Fintype.card σ by omega)
          (stable k he w))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
        (Submodule.finrank_lt_finrank_of_lt hs))
  have hb := (hd (Fintype.card σ + 1) le_rfl).trans
    (V (Fintype.card σ + 1)).finrank_le
  rw [Module.finrank_fintype_fun_eq_card] at hb
  omega

set_option maxHeartbeats 800000 in
lemma balanced_growth [Fintype α] [Fintype σ]
    (M : DFA α σ) (hM : M.IsSynchronizing)
    (hbal : ∀ g : σ → ℚ, (∑ a : α, ∑ q : σ, g (M.step q a)) =
      (Fintype.card α : ℚ) * ∑ q : σ, g q)
    (S : Finset σ) (hs : 0 < S.card) (ht : S.card < Fintype.card σ) :
    ∃ (u : List α) (T : Finset σ), u.length < Fintype.card σ ∧
      S.card < T.card ∧ ∀ q ∈ T, M.evalFrom q u ∈ S := by
  classical
  let f : σ → ℚ := fun q =>
    (if q ∈ S then (Fintype.card σ : ℚ) else 0) - S.card
  let pre (w : List α) : Finset σ :=
    Finset.univ.filter (fun q => M.evalFrom q w ∈ S)
  have hn : (0 : ℚ) < Fintype.card σ := by
    exact_mod_cast (hs.trans ht)
  have heval (w : List α) :
      (∑ q : σ, f (M.evalFrom q w)) =
        ((pre w).card - (S.card : ℚ)) * Fintype.card σ := by
    dsimp [f, pre]
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    ring
  have hx : ∃ w : List α, (∑ q : σ, f (M.evalFrom q w)) ≠ 0 := by
    obtain ⟨w, p, hp⟩ := hM
    refine ⟨w, ?_⟩
    rw [heval]
    by_cases h : p ∈ S
    · have he : pre w = Finset.univ := by
        ext q
        simp [pre, hp, h]
      rw [he, Finset.card_univ]
      exact ne_of_gt (mul_pos
        (sub_pos.mpr (by exact_mod_cast ht)) hn)
    · have he : pre w = ∅ := by
        ext q
        simp [pre, hp, h]
      rw [he, Finset.card_empty, Nat.cast_zero]
      exact ne_of_lt (mul_neg_of_neg_of_pos
        (sub_neg.mpr (by exact_mod_cast hs)) hn)
  obtain ⟨w, hw, hw'⟩ := short_test M f hx
  have up : ∀ v : List α, (∑ q : σ, f (M.evalFrom q v)) ≠ 0 →
      ∃ u : List α, u.length ≤ v.length ∧
        0 < ∑ q : σ, f (M.evalFrom q u) := by
    intro v
    induction v with
    | nil =>
      intro hv
      have he : pre [] = S := by
        ext q
        change q ∈ Finset.univ.filter (fun x : σ => x ∈ S) ↔ q ∈ S
        simp
      rw [heval, he, sub_self, zero_mul] at hv
      exact (hv rfl).elim
    | cons a v ih =>
      intro hv
      let g : σ → ℚ := fun q => f (M.evalFrom q v)
      by_cases hz : (∑ q : σ, g q) = 0
      · have hb := hbal g
        rw [hz, mul_zero] at hb
        by_contra hbad
        have hle (b : α) : (∑ q : σ, g (M.step q b)) ≤ 0 := by
          exact le_of_not_gt (fun hpos => hbad ⟨b :: v, le_rfl, hpos⟩)
        have hlt :
            (∑ b : α, ∑ q : σ, g (M.step q b)) <
              ∑ _b : α, (0 : ℚ) :=
          Finset.sum_lt_sum (fun b _ => hle b)
            ⟨a, Finset.mem_univ a, lt_of_le_of_ne (hle a) hv⟩
        rw [hb] at hlt
        simpa using hlt
      · obtain ⟨u, hu, hu'⟩ := ih hz
        exact ⟨u, hu.trans (Nat.le_succ _), hu'⟩
  obtain ⟨u, hu, hg⟩ := up w hw'
  rw [heval] at hg
  have hc : (S.card : ℚ) < (pre u).card := by
    by_contra! h
    exact (not_lt_of_ge
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hn.le)) hg
  exact ⟨u, pre u, hu.trans_lt hw, by exact_mod_cast hc,
    fun q hq => (Finset.mem_filter.mp hq).2⟩

lemma balanced_height [Fintype α] [Fintype σ]
    (M : DFA α σ) (hM : M.IsSynchronizing)
    (hbal : ∀ g : σ → ℚ, (∑ a : α, ∑ q : σ, g (M.step q a)) =
      (Fintype.card α : ℚ) * ∑ q : σ, g q)
    (d : Set σ → ℕ)
    (hd : ∀ (S : Set σ) (k : ℕ), d S ≤ k ↔ J (A M) k S) :
    d Set.univ ≤ (Fintype.card σ - 1) ^ 2 := by
  classical
  have aux : ∀ k : ℕ, ∀ S : Finset σ, 0 < S.card →
      Fintype.card σ ≤ S.card + k →
      d Set.univ ≤ d (↑S) + k * (Fintype.card σ - 1) := by
    intro k
    induction k with
    | zero =>
      intro S _ hk
      have he : S = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          (by simpa using hk)
      simp [he]
    | succ k ih =>
      intro S hs hk
      rw [Nat.succ_mul]
      by_cases hsmall : Fintype.card σ ≤ S.card + k
      · have h := ih S hs hsmall
        omega
      obtain ⟨u, T, hu, ht, hmap⟩ :=
        balanced_growth M hM hbal S hs (by omega)
      have h1 : d (↑T) ≤ d (↑S) + u.length :=
        prepend M d hd u hmap
      have h2 := ih T (by omega) (by omega)
      omega
  let S : Finset σ := {M.start}
  have hz : d (↑S) = 0 :=
    ((cut_height M d hd).2.1 _).mpr ⟨M.start, by simp [S]⟩
  have h := aux (Fintype.card σ - 1) S (by simp [S])
    (by simp only [S, Finset.card_singleton]; omega)
  simpa only [hz, zero_add, pow_two] using h

lemma exit_word (M : DFA α σ) (d : Set σ → ℕ)
    (hd : ∀ (S : Set σ) (k : ℕ), d S ≤ k ↔ J (A M) k S)
    (k : ℕ) (hb : d Set.univ ≤ k) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ k := by
  obtain ⟨w, hw, p, hp⟩ :=
    (J_iff_word M k Set.univ).mp ((hd Set.univ k).mp hb)
  exact ⟨w, ⟨p, fun q => hp q (Set.mem_univ q)⟩, hw⟩

end Stage3Shunt

namespace CernyConjecture

open Stage3Shunt

/-- A universal cubic reset bound obtained from unordered pairs. -/
theorem reset_bound {α σ : Type} [Fintype σ]
    (M : DFA α σ) (hM : M.IsSynchronizing) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ (Fintype.card σ - 2) * (Fintype.card σ).choose 2 + 1 := by
  obtain ⟨d, hd⟩ := levels M hM
  exact exit_word M d hd _
    (forward_bound M d hd _ (pair_bound d (cut_height M d hd)))

/-- The quadratic bound for a synchronizing DFA with a rank-two letter. -/
theorem cerny_conjecture_rank_two {α σ : Type} [Fintype σ]
    (M : DFA α σ) (hM : M.IsSynchronizing)
    (hr : ∃ (a : α) (x y : σ), ∀ q : σ,
      M.step q a = x ∨ M.step q a = y) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ (Fintype.card σ - 1) ^ 2 := by
  classical
  by_cases hsmall : Fintype.card σ ≤ 1
  · refine ⟨[], ⟨M.start, ?_⟩, Nat.zero_le _⟩
    intro q
    change q = M.start
    by_contra hne
    have ht : 1 < (Finset.univ : Finset σ).card :=
      Finset.one_lt_card.mpr
        ⟨q, Finset.mem_univ q, M.start, Finset.mem_univ M.start, hne⟩
    rw [Finset.card_univ] at ht
    omega
  by_cases htwo : Fintype.card σ = 2
  · obtain ⟨w, hw, hb⟩ := reset_bound M hM
    refine ⟨w, hw, ?_⟩
    rw [htwo] at hb ⊢
    norm_num at hb ⊢
    exact hb
  have hn : 3 ≤ Fintype.card σ := by omega
  obtain ⟨d, hd⟩ := levels M hM
  obtain ⟨a, x, y, ha⟩ := hr
  have hp : d Set.univ ≤ d {x, y} + [a].length := by
    apply prepend M d hd [a]
    intro q _
    change M.step q a ∈ ({x, y} : Set σ)
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ha q
  have hb := pair_bound d (cut_height M d hd) x y
  have hnum : ∀ n : ℕ, 3 ≤ n → n.choose 2 + 1 ≤ (n - 1) ^ 2 := by
    intro n h
    rw [Nat.choose_two_right]
    have h1 := Nat.mul_le_mul_right (n - 1)
      (show n ≤ n - 1 + 1 by omega)
    have h2 := Nat.mul_le_mul_right (n - 1)
      (show 2 ≤ n - 1 by omega)
    rw [Nat.add_mul, one_mul] at h1
    rw [pow_two]
    omega
  apply exit_word M d hd
  have ht := hnum _ hn
  simp only [List.length_cons, List.length_nil] at hp
  omega

/-- The Černý bound for synchronizing Eulerian automata. -/
theorem cerny_conjecture_eulerian {α σ : Type} [Fintype α] [Fintype σ]
    (M : DFA α σ) (hM : M.IsSynchronizing)
    (hbal : ∀ g : σ → ℚ, (∑ a : α, ∑ q : σ, g (M.step q a)) =
      (Fintype.card α : ℚ) * ∑ q : σ, g q) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ (Fintype.card σ - 1) ^ 2 := by
  obtain ⟨d, hd⟩ := levels M hM
  exact exit_word M d hd _ (balanced_height M hM hbal d hd)

end CernyConjecture
