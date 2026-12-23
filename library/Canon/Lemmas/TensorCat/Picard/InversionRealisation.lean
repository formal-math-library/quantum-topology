/-
Realisations of a lift that moves a line.
-/
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ObstructionClass
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.Transport
import Canon.Lemmas.TensorCat.Picard.InversionLift

/-!
# Realisations of inversion

A lift of inversion on the lines of `ℤ/3` has a realisation and exactly one fourth obstruction; in
no realisation is the module category of the non-trivial element the regular one, as in the
realisation of the trivial lift.

* `TensorCat.InversionExample.exists_liftRealisation_inversion`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction

universe w v u t

/-- A lift that moves an object has no realisation by the regular module category there. -/
theorem LiftRealisation.isEmpty_of_moves {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k}
    [BraidedCategory C.carrier] [IsSemisimple C.carrier] {G : Type t} [Group G]
    {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)} {g : G} {b : C.carrier}
    (hb : IsEmpty ((autFunctor L g).obj b ≅ b)) :
    IsEmpty { R : LiftRealisation L // R.module g = SemisimpleModuleCat.self C } := by
  refine ⟨fun ⟨R, hR⟩ => ?_⟩
  have key : ∀ M : SemisimpleModuleCat k C, M = SemisimpleModuleCat.self C →
      (∀ (b : C.carrier) (m : M.carrier), b ⊙ₗ m ≅ (autFunctor L g).obj b ⊙ₗ m) → False := by
    rintro _ rfl t
    exact hb.false ((ρ_ ((autFunctor L g).obj b)).symm ≪≫ (t b (𝟙_ C.carrier)).symm ≪≫ ρ_ b)
  exact key _ hR (R.twist g)

namespace InversionExample

attribute [local instance] linesBraided lines_isFusion lines_isSemisimple

/-- **A realisation of a lift that is not trivial.** -/
theorem exists_liftRealisation_inversion :
    ∃ L : MonoidalFunctor (Discrete Two) (BraidedAutGroupoid ℂ lines.carrier),
      Nonempty (LiftRealisation L) ∧
      IsEmpty { R : LiftRealisation L // R.module Two.gen = SemisimpleModuleCat.self lines } ∧
      ∃! x : groupCohomology (trivialUnitsModule.{0, 1} ℂ Two) 4, IsFourthObstruction L x := by
  obtain ⟨L, hL⟩ := exists_lift_inversion
  exact ⟨L, LiftRealisation.nonempty L lines_hasTrivialMugerCenter,
    LiftRealisation.isEmpty_of_moves hL,
    LiftRealisation.existsUnique_isFourthObstruction L lines_hasTrivialMugerCenter⟩

end InversionExample

end TensorCat

end
