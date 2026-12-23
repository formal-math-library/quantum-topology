/-
Cappings carried along a diffeomorphism of diagrams.
-/
import Canon.Lemmas.Surface.CapOff.Transported
import Canon.Lemmas.Sutured.CappedDiagram.Basic
import Canon.Lemmas.Sutured.Diffeomorphism.DiagramMap

/-!
# Cappings of diffeomorphic diagrams

A diffeomorphism of the surfaces of two balanced diagrams carries a capping of the first to a
capping of the second whose closed surface is diffeomorphic to the first, with orientation,
circles and basepoint.

## Main results

* `Sutured.BalancedDiagram.IsSurfaceIso.exists_capping`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Sutured.BalancedDiagram.IsSurfaceIso

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D D' : BalancedDiagram γ}
  {e : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface} {σ τ : Fin D.size ≃ Fin D'.size}

/-- **A capping of a diffeomorphic diagram.**  It holds the image of the compact set, and its
closed surface is that of the first diagram up to a diffeomorphism which carries circles to
circles and the basepoint to the basepoint, and which agrees with `e` on the open part. -/
theorem exists_capping (h : IsSurfaceIso D D' e σ τ) {K : Set D.Surface} (hK : IsCompact K)
    (C : D.Capping K) :
    ∃ (C' : D'.Capping (e '' K)) (f : C.Closed ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C'.Closed),
      (∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p : ℂ →L[ℝ] ℂ).det) ∧
      f C.base = C'.base ∧
      (∀ i, f '' range (C.lower i) = range (C'.lower (σ i))) ∧
      (∀ j, f '' range (C.upper j) = range (C'.upper (τ j))) ∧
      ∀ z, e z ∈ C'.map.source → z ∈ C.map.source ∧ C'.map (e z) = f (C.map z) := by
  obtain ⟨Y', _, _, _, _, _, f, ι', hdet, hι', hmap, hbase⟩ :=
    Surface.CapOff.exists_transported C.isCapOff
      (hK.union ((D.isCompact_iUnion_range D.isCurveFamily_lower).union
        (D.isCompact_iUnion_range D.isCurveFamily_upper))) e h.det_pos
  have hA := h.image_circleSet_lower
  have hB := h.image_circleSet_upper
  simp only [Manifold3.circleSet] at hA hB
  rw [image_union, image_union, hA, hB] at hι'
  refine ⟨⟨Y', ι', hι', f C.base, hbase _ C.base_notMem⟩, f, hdet, rfl, fun i => ?_, fun j => ?_,
    hmap⟩
  all_goals simp only [Capping.lower, Capping.upper, range_comp]
  · rw [← h.image_lower i]
    refine (image_image _ _ _).trans ((image_congr fun z hz => ?_).trans (image_image _ _ _).symm)
    exact (hmap z (hι'.subset_source (Or.inr (Or.inl (mem_iUnion.2 ⟨σ i,
      (h.image_lower i).subset (mem_image_of_mem e hz)⟩))))).2.symm
  · rw [← h.image_upper j]
    refine (image_image _ _ _).trans ((image_congr fun z hz => ?_).trans (image_image _ _ _).symm)
    exact (hmap z (hι'.subset_source (Or.inr (Or.inr (mem_iUnion.2 ⟨τ j,
      (h.image_upper j).subset (mem_image_of_mem e hz)⟩))))).2.symm

end Sutured.BalancedDiagram.IsSurfaceIso
