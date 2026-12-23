/-
Lifted extensions exist exactly when the fourth obstruction vanishes.
-/
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ExtensionRealisation
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ModelLift
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ObstructionClass

/-!
# The fourth obstruction decides extensions with a given lift

* `TensorCat.exists_fourthObstruction_liftedExtension_iff`: over a non-degenerate braided fusion
  category a lift has one fourth obstruction, and some extension has that lift exactly when it
  vanishes.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w t

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] {G : Type (max w t)} [Group G]
  (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier))

/-- A lift has one fourth obstruction, and an extension has that lift exactly when it vanishes. -/
theorem exists_fourthObstruction_liftedExtension_iff [Finite G]
    (hC : HasTrivialMugerCenter C.carrier) :
    ∃ x : groupCohomology (trivialUnitsModule.{w, t} k G) 4,
      (∀ y, IsFourthObstruction L y ↔ y = x) ∧ (Nonempty (LiftedExtension L) ↔ x = 0) := by
  obtain ⟨x, hx, hx'⟩ := LiftRealisation.existsUnique_isFourthObstruction L hC
  refine ⟨x, fun y => ⟨hx' y, fun h => h ▸ hx⟩, ?_, fun h => ?_⟩
  · rintro ⟨Y⟩
    exact (LiftRealisation.isFourthObstruction_eq_zero_iff hC hx).2
      ⟨Y.realisation ⟨inferInstance, hC⟩, fun p q p' q' => Y.assoc _ p q p' q',
        Y.central.gluingData.pentagon⟩
  · obtain ⟨R, a, ha⟩ := (LiftRealisation.isFourthObstruction_eq_zero_iff hC hx).1 h
    exact R.nonempty_liftedExtension inferInstance a ha

end TensorCat

end
