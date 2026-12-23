/-
The values of images of sections on an empty surface.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.EmptySurface
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Composition

/-!
# Values of images on an empty surface

The image of a section under an endomorphism of an empty labelled surface has the value of the
section times the anomaly of the integer of the morphism.

## Main results

* `FarTopology.ConformalBlocks.VacuaWeight.value_of_isSectionImage_empty`.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open _root_.ModularFunctor (LabelSet)
open scoped TensorProduct Manifold ContDiff

namespace FarTopology.ConformalBlocks.VacuaWeight

/-- On an empty surface the value of an image is the anomaly times the value. -/
theorem value_of_isSectionImage_empty {N : ℕ} {hN : 2 ≤ N} {K : ℕ}
    {X : Labeled (LevelLabel hN K)} [IsEmpty X.toMarkedSurface.surface.carrier] {f : X ⟶ X}
    {Φ Ψ : sectionSpace X} (h : IsSectionImage f Φ Ψ)
    (v : ∀ i : PointIndex X.toMarkedSurface 0,
      CFT.slModule hN (pointWeight hN (labelWeight X) i)) :
    Ψ.1 0 (EmptySurface.curve _) (PiTensorProduct.tprod ℂ v) =
      frameFactor (centralCharge N K) 0 f.toMorphism.weight *
        Φ.1 0 (EmptySurface.curve _) (PiTensorProduct.tprod ℂ v) := by
  have := EmptySurface.isEmpty_pointIndex X.toMarkedSurface
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℤ
      X.toMarkedSurface.surface.carrier ℤ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_of_subsingleton ℤ _ ℤ one_ne_zero
  obtain ⟨φ, hφ⟩ := Quot.exists_rep f.toMorphism.isotopyClass
  have e := h φ hφ 0 (EmptySurface.curve _) (EmptySurface.curve _)
    ⟨fun a => isEmptyElim (α := X.toMarkedSurface.surface.carrier) a, isEmptyElim, isEmptyElim,
      fun p => (IsEmpty.false (α := X.toMarkedSurface.surface.carrier) p.1).elim⟩ v v
    (fun p => (IsEmpty.false (α := X.toMarkedSurface.surface.carrier) p.1).elim) isEmptyElim
  rw [ghostFactor_of_subsingleton] at e
  refine e.trans (congrArg (· * _) (congrArg Complex.exp ?_))
  ring

end FarTopology.ConformalBlocks.VacuaWeight

end
