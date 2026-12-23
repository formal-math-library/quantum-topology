/-
A local criterion for smooth positively oriented parametrisations of faces.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Surface.IdealTriangulation.PositiveFace
import Canon.Manifold.Orientation.Euclidean

/-!
# A local criterion for smooth positive faces

A map of the ideal triangle is a smooth positive face as soon as near every point, read in the
plane, it is the restriction of a smooth map whose differential preserves the orientation.

* `Surface.isPositiveFace_of_preservesAt`: the criterion.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module

noncomputable section

namespace Surface

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The image of the standard basis of the plane under a linear isomorphism defines the image of
the standard orientation. -/
theorem orientation_map_basisFun (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] E') (h : finrank ℝ E' = 2) :
    (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map A).reindex (finCongr h.symm)).orientation =
      Orientation.reindex ℝ E' (finCongr A.finrank_eq)
        (Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) A
          (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
            (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
            (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation)) := by
  rw [← Basis.orientation_reindex, ← Basis.orientation_map, ← Basis.orientation_reindex]
  congr 1
  exact Basis.eq_of_apply_eq fun i => by simp

/-- A map of the ideal triangle which near every point is given, read in the plane, by a smooth map
whose differential preserves the orientation is a smooth positive face. -/
theorem isPositiveFace_of_preservesAt {o : Manifold.Orientation I S} (h : finrank ℝ E' = 2)
    {φ : idealTriangle → S}
    (hφ : ∀ (p : EuclideanSpace ℝ (Fin 2)), planeToTriangle p ∈ idealTriangle →
      ∃ G : EuclideanSpace ℝ (Fin 2) → S, ContMDiffAt (𝓡 2) I ∞ G p ∧
        (Manifold.Orientation.euclidean 2).PreservesAt o G p ∧
        ∀ᶠ q in 𝓝 p, ∀ hq : planeToTriangle q ∈ idealTriangle, G q = φ ⟨_, hq⟩) :
    IsPositiveFace o h φ := by
  classical
  let g : EuclideanSpace ℝ (Fin 2) → S := fun p =>
    if hp : planeToTriangle p ∈ idealTriangle then φ ⟨_, hp⟩ else φ IdealRealization.centre
  have hg : ∀ p (hp : planeToTriangle p ∈ idealTriangle), g p = φ ⟨_, hp⟩ := fun p hp => dif_pos hp
  have hG : ∀ {p} {G : EuclideanSpace ℝ (Fin 2) → S}, (∀ᶠ q in 𝓝 p,
      ∀ hq : planeToTriangle q ∈ idealTriangle, G q = φ ⟨_, hq⟩) →
      g =ᶠ[𝓝[planeToTriangle ⁻¹' idealTriangle] p] G := fun h' => by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds h', self_mem_nhdsWithin] with q hq hq'
    rw [hg q hq', hq hq']
  refine ⟨g, hg, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨G, hGs, -, hGφ⟩ := hφ p hp
    exact hGs.contMDiffWithinAt.congr_of_eventuallyEq_of_mem (hG hGφ) hp
  · obtain ⟨G, hGs, ⟨A, hA, hAo⟩, hGφ⟩ := hφ p hp
    have hp' : g p = G p := (hG hGφ).self_of_nhdsWithin hp
    have hd : mfderivWithin (𝓡 2) I g (planeToTriangle ⁻¹' idealTriangle) p =
        mfderiv (𝓡 2) I G p :=
      ((hG hGφ).mfderivWithin_eq hp').trans (mfderivWithin_eq_mfderiv
        (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_planeTriangle p hp))
        (hGs.mdifferentiableAt (by simp)))
    let A' : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] E' := A
    let t : S → Orientation ℝ E' (Fin (finrank ℝ E')) := fun s => o.toFun s
    refine ⟨(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map A', fun i => ?_, ?_⟩
    · have : A' ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i) =
          mfderiv (𝓡 2) I G p (EuclideanSpace.single i (1 : ℝ)) := by
        rw [show (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i = EuclideanSpace.single i (1 : ℝ) by
          simp]
        exact hA _
      exact this.trans (DFunLike.congr_fun hd _).symm
    · exact (orientation_map_basisFun A' h).trans (hAo.trans (congrArg t hp'.symm))

end Surface
