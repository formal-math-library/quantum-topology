/-
Peripheral classes with equal displacements.
-/
import Canon.Lemmas.SpineCalculus.Peripheral.Displacement
import Canon.ThreeDIndex.Invariance.Proofs.Peripheral.ImageClass

/-!
# Peripheral classes with equal displacements

When the boundary consists of tori, a class of the boundary is told by its displacements along the
maps of the boundary to the circle.  So peripheral cycles of two triangulations of one manifold with
equal displacements represent one class of the boundary.
-/

noncomputable section

open scoped Manifold
open TuraevViro TuraevViro.GluedTetrahedra AlgebraicTopology

universe u

namespace SpineCalculus

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {T T' : GluedTetrahedra M}

/-- Peripheral cycles of two triangulations with equal displacements represent one class of the
boundary. -/
theorem isImageClass_refl_of_displacementOn_eq {r : ℕ} (hM : Nonempty (Manifold3.BoundaryTori M r))
    (hT : T.IsOrientedIdeal) (hT' : T'.IsOrientedIdeal) {φ : T.peripheralCycles}
    {φ' : T'.peripheralCycles} (h : ∀ ℓ : C((𝓡∂ 3).boundary M, Circle),
      displacementOn ℓ (chainClass _ (T'.peripheralChain (ContinuousMap.id M) φ'.1)) =
        displacementOn ℓ (chainClass _ (T.peripheralChain (ContinuousMap.id M) φ.1))) :
    T.IsImageClass (Homeomorph.refl M) T' (QuotientAddGroup.mk φ) (QuotientAddGroup.mk φ') := by
  have hS := truncationSurface_eq_boundary T
  have hS' := truncationSurface_eq_boundary T'
  obtain ⟨e, he, hd, hu⟩ := exists_tori hM
  obtain ⟨x, hx, -⟩ :=
    existsUnique_isImageClass hM (Homeomorph.refl M) hT hT' (QuotientAddGroup.mk φ)
  suffices QuotientAddGroup.mk φ' = x from this ▸ hx
  rw [isImageClass_iff hT hS hT' hS'] at hx
  obtain ⟨ℓ, hℓ⟩ := exists_isTorusCoordinates he hd hu
  refine displacementVec_fluxClass_injective (hT'.isTorusCusped hM) hS' he hu hℓ ?_
  dsimp only
  rw [hx]
  exact funext fun k => h (ℓ k)

end SpineCalculus

end
