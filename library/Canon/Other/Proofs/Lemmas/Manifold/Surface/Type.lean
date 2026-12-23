import Canon.Other.Proofs.Lemmas.Manifold.Open.EuclideanSubset
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Manifold.Surface
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.RingTheory.FiniteType

/-!
# The type of a surface

The genus and the number of boundary circles of a surface are determined by its homeomorphism
type.
-/

noncomputable section

namespace Canon

variable {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {g b : ℕ}

/-- The type of a surface is a topological invariant. -/
theorem IsSurfaceOfType.of_homeomorph (h : IsSurfaceOfType g b X) (φ : X ≃ₜ Y) :
    IsSurfaceOfType g b Y := by
  have := h.compactSpace
  have := h.connectedSpace
  refine ⟨h.orientable.of_homeomorph φ, φ.compactSpace,
    φ.surjective.connectedSpace φ.continuous, ?_, fun y => ?_⟩
  · have hB : manifoldBoundary 2 Y = φ '' manifoldBoundary 2 X := (image_manifoldBoundary φ).symm
    let ψ : manifoldBoundary 2 X ≃ₜ manifoldBoundary 2 Y :=
      (φ.image _).trans (Homeomorph.setCongr hB.symm)
    exact h.boundaryComponents.map fun e => (Equiv.ofBijective ψ.continuous.connectedComponentsMap
      ⟨Function.LeftInverse.injective (g := ψ.symm.continuous.connectedComponentsMap) fun c => by
          obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
          exact congrArg ConnectedComponents.mk (ψ.symm_apply_apply x),
        Function.RightInverse.surjective (g := ψ.symm.continuous.connectedComponentsMap) fun c => by
          obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
          exact congrArg ConnectedComponents.mk (ψ.apply_symm_apply x)⟩).symm.trans e
  · obtain ⟨x, rfl⟩ := φ.surjective y
    exact (h.firstHomology x).map fun e =>
      ((MulEquiv.ofBijective (FundamentalGroup.map ⟨φ, φ.continuous⟩ x)
        (show Function.Bijective (FundamentalGroup.map ⟨φ, φ.continuous⟩ x) from
          (FundamentalGroupoidFunctor.equivOfHomotopyEquiv φ.toHomotopyEquiv).fullyFaithfulFunctor
            |>.map_bijective _ _)).abelianizationCongr.toAdditive).symm.trans e

/-- A surface has only one type. -/
theorem IsSurfaceOfType.unique {X : Type*} [TopologicalSpace X] {g b g' b' : ℕ}
    (h : IsSurfaceOfType g b X) (h' : IsSurfaceOfType g' b' X) : g = g' ∧ b = b' := by
  obtain ⟨e⟩ := h.boundaryComponents
  obtain ⟨e'⟩ := h'.boundaryComponents
  have hb : b = b' := by simpa using Fintype.card_congr (e.symm.trans e')
  obtain ⟨x⟩ := h.connectedSpace.toNonempty
  obtain ⟨f⟩ := h.firstHomology x
  obtain ⟨f'⟩ := h'.firstHomology x
  have hr := (f.symm.trans f').toIntLinearEquiv.finrank_eq
  simp only [Module.finrank_pi, Fintype.card_fin] at hr
  omega

end Canon

end
