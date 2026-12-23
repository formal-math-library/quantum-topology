import Canon.HigherCat.KTuplyMonoidal
import Canon.HigherFusion.Condensation.Envelope
import Canon.Lemmas.HigherCat.KMonoidalLevel

/-!
# Idempotent completions of braided monoidal (∞,1)-categories

A braided monoidal (∞,1)-category is given by its double delooping `Y`, and the (∞,1)-category
itself consists of the levels of `Y` with a `1` in the first two directions.  A functor of braided
monoidal (∞,1)-categories is an idempotent completion when it is one of the (∞,1)-categories that
underlie them.

## Main definition

* `Supplements.IsIdempotentCompletion φ`
-/

open CategoryTheory Simplicial HigherCat HigherFusion

namespace Supplements

/-- The levels of a braided monoidal (∞,1)-category with a `1` in the first two directions are an
(∞,1)-category. -/
theorem isCompleteNFoldSegal_underlying {Y : NUpleSimplicialSpace.{0} 3} (hY : IsKMonoidal 2 0 Y) :
    IsCompleteNFoldSegal (n := 1) ((shiftIndexFunctor 2 1).op ⋙ Y) := by
  have e : shiftIndexFunctor 2 1 = consAt 1 ⦋1⦌ ⋙ consAt 2 ⦋1⦌ :=
    Functor.pi_ext _ _ fun i => by fin_cases i <;> rfl
  have h := (IsHybrid.curry_obj (m := 1) (n := 2) hY.1 ⦋1⦌).curry_obj (m := 0) (n := 1) ⦋1⦌
  rw [e]
  exact ⟨h.1, h.2.1, fun i => h.2.2.1 i (Nat.zero_le _)⟩

/-- The functor `φ` of braided monoidal (∞,1)-categories, given by their double deloopings, is an
idempotent completion: on the underlying (∞,1)-categories it is fully faithful, every object of the
target is a retract of an image, and in the target all idempotents split. -/
def IsIdempotentCompletion {Y Y' : NUpleSimplicialSpace.{0} 3} (φ : Y ⟶ Y') : Prop :=
  IsFullyFaithful (n := 0) (Functor.whiskerLeft (shiftIndexFunctor 2 1).op φ) ∧
    CondensatesExhaust (n := 1) (Functor.whiskerLeft (shiftIndexFunctor 2 1).op φ) ∧
      IsCondensationComplete (n := 1) ((shiftIndexFunctor 2 1).op ⋙ Y')

end Supplements
