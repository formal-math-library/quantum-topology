/-
Atoroidal pieces satisfy the hypotheses of the hyperbolisation theorem.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.Manifold3.AtoroidalPeripheral
import Canon.Lemmas.Manifold3.SeifertFibred.RegimeAtlas
import Canon.Lemmas.Manifold3.ToroidalBoundaryComponents
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.HalfAtlas

/-!
# Atoroidal pieces as in the hyperbolisation theorem

An orientable atoroidal toral piece has a smooth structure, and with it the hypotheses of
hyperbolisation for manifolds bounded by tori hold.

## Main results

* `NormalSurfaces.TorusUniqueness.IsToralPiece.hyperbolisation_induction`
-/

open TopManifold Manifold3
open scoped Manifold ContDiff

/-- **Atoroidal pieces.**  What follows from the hypotheses of the hyperbolisation theorem holds for
an orientable atoroidal toral piece. -/
theorem NormalSurfaces.TorusUniqueness.IsToralPiece.hyperbolisation_induction {P : Type}
    [TopologicalSpace P] (hX : IsToralPiece P) (hor : IsOrientableManifold P) (ha : IsAtoroidal P)
    (x : P) {C : Prop}
    (h : ∀ [T2Space P] [SecondCountableTopology P] [ChartedSpace (EuclideanHalfSpace 3) P]
      [IsManifold (𝓡∂ 3) ∞ P] [CompactSpace P] [ConnectedSpace P],
      Manifold.IsOrientableB (𝓡∂ 3) P → IsIrreducible P → HasToroidalBoundary P →
        (TopManifold.boundary 3 P).Nonempty → IsPi1Injective (TopManifold.boundary 3 P) →
        (∀ H : Subgroup (FundamentalGroup P x), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
          ∃ C ∈ FundamentalGroup.peripheralStructureB 3 P x, ∃ K ∈ C, H ≤ K) → C) : C := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have hm : IsTopologicalManifold 3 P := IsTopologicalManifold.ofOther hX.isIrreducible.1
  have := hor.1
  have := hor.2.1
  obtain ⟨cs, hsm⟩ := exists_smoothStructure_halfSpace hm
  let := cs
  have : IsManifold (𝓡∂ 3) ∞ P := hsm
  have : IsManifold (𝓡∂ 3) 1 P := IsManifold.of_le (n := ∞) (by simp)
  have hbe := hm.boundary_eq_other
  exact h hor.isOrientable ((isIrreducible_iff_other hm).2 hX.isIrreducible)
    (hasToroidalBoundary_of_forall_component hm fun y hy => by
      rw [hbe] at hy ⊢
      exact hX.nonempty_torus y hy)
    (hbe ▸ hX.boundary_nonempty) (hbe ▸ hX.isPi1Injective) (exists_peripheral_of_isAtoroidal ha x)
