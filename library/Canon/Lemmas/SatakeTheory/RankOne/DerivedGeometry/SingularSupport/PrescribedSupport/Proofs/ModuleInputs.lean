import Canon.Bridge.Proofs.DerivedGeometry.ModuleShift
import Canon.DerivedGeometry.PerfectStack
import Canon.DerivedGeometry.SmoothPoints
import Canon.Lemmas.DerivedGeometry.DGHom.FiniteMaps
import Canon.Lemmas.DerivedGeometry.DGModule.FiniteCells
import Canon.Lemmas.DerivedGeometry.DGModule.FiniteCells.Induction
import Canon.Lemmas.DerivedGeometry.DGModule.SurjectiveBaseChange
import Canon.Lemmas.DerivedGeometry.EtaleLift.QuotientHomology
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Amplitude.Existence
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.HomotopyInverse
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.LinearBaseChange
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.Homology
import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentClosure
import Canon.Lemmas.DerivedGeometry.SingularSupport.PerfectCriterion
import Canon.Lemmas.InfinityCat.CompactTriangulated
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.Stable.CofibreDiagrams

/-!
# Coherent modules in the homotopy category of modules

Over a semifree algebra with finite type `H₀` and differentials perfect of Tor amplitude `[0, 1]`
the shifts of the unit are coherent with singular support in the zero section, coherent objects
are closed under retracts in the homotopy category, and a coherent module with singular support
in the zero section lies in every triangulated subcategory closed under retracts that contains
the unit: it is perfect, so a retract of a module built from the shifts of the unit by cones.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat InfinityFoundations Pretriangulated

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry
open DerivedGeometry.DGModule (homClass homCycleOfHom homComp homId homCycles)

variable {k : Type u} [Field k] [CharZero k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
  [Algebra.FiniteType k R.1.zeroHomology]
  (hA : (DG.differentials R.1).IsPerfectOfTorAmplitude 0 1)

include hA

omit [Algebra.FiniteType k R.1.zeroHomology] hA

variable {R} [HasShift (hoFunctor.obj (moduleCategory R)) ℤ]
  [Preadditive (hoFunctor.obj (moduleCategory R))]
  [HasZeroObject (hoFunctor.obj (moduleCategory R))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (moduleCategory R)) n).Additive]
  [Pretriangulated (hoFunctor.obj (moduleCategory R))]
  (φ : SuspensionIso (moduleCategory R) (shiftFunctor (hoFunctor.obj (moduleCategory R)) (1 : ℤ)))
  (hdist : ∀ T : Triangle (hoFunctor.obj (moduleCategory R)),
    T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
  (Q : ObjectProperty (hoFunctor.obj (moduleCategory R))) [Q.IsTriangulated]
  [Q.IsStableUnderRetracts]

include hdist in
/-- A triangulated subcategory contains the cone of a map between two of its modules. -/
theorem prop_moduleObject_cone {M N : SemifreeModule R.1.obj}
    (f : M.toDGModule ⟶ N.toDGModule) (hM : Q (hoObj (moduleObject R M)))
    (hN : Q (hoObj (moduleObject R N))) :
    Q (hoObj (moduleObject R (SemifreeModule.cone f))) := by
  have := quasicategory_moduleCategory R
  obtain ⟨q, e, hq⟩ := M.exists_isCellQuotient_cone f
  obtain ⟨z, h₀₁, hpo, h₀₀, h₁₀, h₁₁⟩ := exists_nullPushout_quotient hq
  obtain ⟨D, hD, hz⟩ :=
    exists_cofibreDiagram_of_square (isStableCategory_moduleCategory R) z h₀₁ hpo
  obtain ⟨i⟩ := nonempty_shift_one_iso φ M
  have hv : ∀ (a : Fin 2) (b : Fin 2),
      D.app _ (cofiberShapeVertex a.castSucc b) = z.app _ (unitSquareVertex a b) := fun a b => by
    rw [← hz]
    exact congrArg (D.app _) (Prod.ext
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; fin_cases a <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
  have h₂ := Q.ext_of_isTriangulatedClosed₂ _ ((hdist _).2 ⟨D, hD, ⟨Iso.refl _⟩⟩)
    (show Q (hoObj (D.app _ (cofiberShapeVertex 0 0))) from
      ((hv 0 0).trans h₀₀).symm ▸ hN)
    (show Q (hoObj (D.app _ (cofiberShapeVertex 1 1))) from
      ((hv 1 1).trans h₁₁).symm ▸ Q.prop_of_iso i (Q.le_shift (1 : ℤ) _ hM))
  exact ((hv 1 0).trans h₁₀) ▸ h₂

end SatakeTheory.RankOne.DerivedGeometry

end
