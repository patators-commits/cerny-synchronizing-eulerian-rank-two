module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace DFA

def IsSynchronizingWord {α σ : Type*} (M : DFA α σ) (w : List α) : Prop :=
  ∃ p : σ, ∀ q : σ, M.evalFrom q w = p

def IsSynchronizing {α σ : Type*} (M : DFA α σ) : Prop :=
  ∃ w : List α, M.IsSynchronizingWord w

end DFA

namespace CernyConjecture

theorem reset_bound {α σ : Type} [Fintype σ]
    (M : DFA α σ) (hM : M.IsSynchronizing) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ (Fintype.card σ - 2) * (Fintype.card σ).choose 2 + 1 := by
  sorry

theorem cerny_conjecture_rank_two {α σ : Type} [Fintype σ]
    (M : DFA α σ) (hM : M.IsSynchronizing)
    (hn : 3 ≤ Fintype.card σ)
    (hr : ∃ (a : α) (x y : σ), ∀ q : σ,
      M.step q a = x ∨ M.step q a = y) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ (Fintype.card σ - 1) ^ 2 := by
  sorry

theorem cerny_conjecture_eulerian {α σ : Type} [Fintype α] [Fintype σ]
    (M : DFA α σ) (hM : M.IsSynchronizing)
    (hbal : ∀ g : σ → ℚ, (∑ a : α, ∑ q : σ, g (M.step q a)) =
      (Fintype.card α : ℚ) * ∑ q : σ, g q) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ (Fintype.card σ - 1) ^ 2 := by
  sorry

end CernyConjecture
