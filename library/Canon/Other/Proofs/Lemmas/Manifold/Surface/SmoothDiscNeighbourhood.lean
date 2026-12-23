import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlaneDiffeomorph

/-!
# A smooth plane round a disc in a smooth surface

An embedded closed disc in a smooth surface without boundary lies in an open set of the surface
which is diffeomorphic to the plane and as small as prescribed.

## Main results

* `Canon.IsDiscMap.exists_smooth_plane`
-/

noncomputable section

open Set Metric Function TopologicalSpace Topology
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M]

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M] in
/-- A space modelled on the Euclidean plane has plane charts. -/
theorem hasPlaneCharts_of_chartedSpace_euclidean : HasPlaneCharts M := fun x =>
  ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x).trans
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph,
    by simp⟩

/-- A disc in a smooth surface without boundary lies in the image of a smooth open embedding of
the plane into a prescribed neighbourhood of it, with injective differential. -/
theorem IsDiscMap.exists_smooth_plane {g : ℂ → M} (hg : IsDiscMap g) {W : Set M} (hW : IsOpen W)
    (hgW : g '' closedBall 0 1 ⊆ W) :
    ∃ e : ℂ → M, IsOpenEmbedding e ∧ ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e ∧
      (∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z)) ∧ g '' closedBall 0 1 ⊆ range e ∧
      range e ⊆ W := by
  obtain ⟨Ψ, hΨ, hgΨ, hΨW⟩ :=
    hg.exists_isOpenEmbedding_plane hasPlaneCharts_of_chartedSpace_euclidean hW hgW
  let D : Opens M := ⟨range Ψ, hΨ.isOpen_range⟩
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  obtain ⟨φ⟩ := nonempty_diffeomorph_plane (I := 𝓡 2) (D := D)
    ⟨(hΨ.isEmbedding.toHomeomorph).symm.trans L.toHomeomorph⟩
  let ψ := L.toDiffeomorph.trans φ
  refine ⟨Subtype.val ∘ ψ, D.isOpen.isOpenEmbedding_subtypeVal.comp ψ.toHomeomorph.isOpenEmbedding,
    contMDiff_subtype_val.comp ψ.contMDiff, fun z => ?_, ?_, ?_⟩
  · have h : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (Subtype.val ∘ ψ) z :=
      (ψ.isLocalDiffeomorph z).comp (K := 𝓡 2) (P := M) (D.isLocalDiffeomorph_val (ψ z))
    rw [← h.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (h.mfderivToContinuousLinearEquiv (by simp)).injective
  · rw [range_comp, show range ψ = univ from ψ.toEquiv.range_eq_univ, image_univ, Subtype.range_val]
    exact hgΨ
  · rw [range_comp, show range ψ = univ from ψ.toEquiv.range_eq_univ, image_univ, Subtype.range_val]
    exact hΨW

end Canon
