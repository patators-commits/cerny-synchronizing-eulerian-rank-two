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
