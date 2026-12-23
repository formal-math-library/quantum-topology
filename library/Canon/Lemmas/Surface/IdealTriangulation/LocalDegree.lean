/-
The faces of a smooth ideal triangulation have local degree one on their open triangles.
-/
import Canon.Lemmas.Surface.IdealTriangulation.PositiveFace
import Canon.Lemmas.Topology.LocalDegree
import Canon.Manifold.Orientation.Euclidean

/-!
# Smooth positive faces have local degree one

A smooth positive face of a surface modelled on the half-plane, read in the chart at the image of
an interior point of the triangle and followed by the linear map that takes the orientation of
the surface to the standard one, has derivative the identity there, so it preserves orientation
in the topological sense.

## Main statements

* `Surface.IsPositiveFace.subtypeVal`: a smooth positive face of an open subset is one of the
  surface.
* `Surface.IsPositiveFace.exists_localDegree`: the local degree of a smooth positive face at an
  interior point of the triangle is one.
-/

open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace Module

noncomputable section

namespace Surface

section Opens

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **A smooth positive face of an open subset.**  A map from the ideal triangle into an open
subset of a surface which is a smooth positive face of the open subset, for the restricted
orientation, is a smooth positive face of the surface. -/
theorem IsPositiveFace.subtypeVal {o : Manifold.Orientation I S} {h : finrank ℝ E' = 2}
    {U : Opens S} {φ₀ : idealTriangle → U} (hφ : IsPositiveFace (o.restrictOpens U) h φ₀) :
    IsPositiveFace o h fun x => (φ₀ x : S) := by
  obtain ⟨g, hg, hsm, hb⟩ := hφ
  refine ⟨fun p => (g p : S), fun p hp => congrArg Subtype.val (hg p hp),
    fun p hp => (ContMDiffWithinAt.subtypeVal_comp_iff U g _ p).2 (hsm p hp), fun p hp => ?_⟩
  obtain ⟨β, hβ1, hβ2⟩ := hb p hp
  have huniq : UniqueMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (planeToTriangle ⁻¹' idealTriangle) p :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_planeTriangle p hp)
  have hchain : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (fun p => (g p : S))
      (planeToTriangle ⁻¹' idealTriangle) p =
      (mfderiv I I (Subtype.val : U → S) (g p)).comp
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g
          (planeToTriangle ⁻¹' idealTriangle) p) :=
    mfderiv_comp_mfderivWithin p
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((hsm p hp).mdifferentiableWithinAt (by simp)) huniq
  refine ⟨β, fun i => ?_, hβ2⟩
  rw [hchain, Manifold.mfderiv_opens_subtype_val]
  exact hβ1 i

end Opens

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **Local degree of a smooth positive face.**  At a point `p` of the open plane triangle, a
smooth positive face, read in the chart of the surface at its image and followed by the inverse
of a linear isomorphism which takes the standard orientation to that of the surface, has local
degree one. -/
theorem IsPositiveFace.exists_localDegree {o : Manifold.Orientation (𝓡∂ 2) S}
    {h : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2} {φ : idealTriangle → S}
    (hφ : IsPositiveFace o h φ) (p : EuclideanSpace ℝ (Fin 2))
    (hp : planeToTriangle p ∈ idealTriangle) (hpos : ∀ i, 0 < planeToTriangle p i) :
    ∃ (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) A
          ((Manifold.Orientation.euclidean 2).toFun p) = o.toFun (φ ⟨_, hp⟩) ∧
        (∀ᶠ q in 𝓝 p, ∀ hq : planeToTriangle q ∈ idealTriangle,
          g q = A.symm (extChartAt (𝓡∂ 2) (φ ⟨_, hp⟩) (φ ⟨_, hq⟩))) ∧
        IsOrientationPreservingAt g p := by
  obtain ⟨g₀, hg₀, hsm, hb⟩ := hφ
  obtain ⟨b, hb1, hb2⟩ := hb p hp
  set D : Set (EuclideanSpace ℝ (Fin 2)) := planeToTriangle ⁻¹' idealTriangle with hD
  have hDn : D ∈ 𝓝 p :=
    Filter.mem_of_superset (isOpen_planeToTriangle_pos.mem_nhds hpos) fun q hq =>
      planeToTriangle_mem_of_pos hq
  -- the vectors of the frame in the model space
  let β : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := b
  let e₀ : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have he₀ : ∀ i, e₀ i = EuclideanSpace.single i (1 : ℝ) := fun i => by simp [e₀]
  let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := e₀.equiv β (Equiv.refl _)
  have hA : ∀ i, A (e₀ i) = β i := fun i => e₀.equiv_apply i β (Equiv.refl _)
  -- the face read in the chart, with its derivative
  have hgx : g₀ p = φ ⟨_, hp⟩ := hg₀ p hp
  set F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q => extChartAt (𝓡∂ 2) (g₀ p) (g₀ q) with hF
  have hm : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g₀ p :=
    ((hsm.contMDiffAt hDn).mdifferentiableAt (by simp))
  have hwr : writtenInExtChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) p g₀ = F := by
    funext q; rfl
  have hd : DifferentiableAt ℝ F p := by
    have h1 := hm.differentiableWithinAt_writtenInExtChartAt
    rw [hwr] at h1
    exact differentiableWithinAt_univ.1 (by simpa [chartAt_self_eq] using h1)
  have hfd : ∀ v, fderiv ℝ F p v =
      mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g₀ D p v := by
    intro v
    rw [mfderivWithin_of_mem_nhds hDn, hm.mfderiv, hwr]
    simp [chartAt_self_eq, fderivWithin_univ]
    rfl
  have hFA : ∀ i, fderiv ℝ F p (e₀ i) = A (e₀ i) := fun i => by
    rw [hA, hfd, he₀]
    exact (hb1 i).symm
  -- the derivative is the linear map of the frame
  let A' : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    A.toContinuousLinearEquiv
  have hAF : fderiv ℝ F p = (A' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    ContinuousLinearMap.coe_injective (e₀.ext hFA)
  refine ⟨A, fun q => A'.symm (F q), ?_, ?_, ?_⟩
  · change _root_.Orientation.map _ A
      (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) _ e₀.orientation) = _
    rw [← Basis.orientation_reindex, ← Basis.orientation_map]
    have e : (e₀.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).map A =
        β.reindex (finCongr h.symm) :=
      Basis.eq_of_apply_eq fun i => by
        simp only [Basis.map_apply, Basis.reindex_apply]
        exact hA _
    rw [e, ← hgx]
    exact hb2
  · filter_upwards with q hq
    simp only [hF, hg₀ q hq, hgx]
    rfl
  · have hderiv : HasFDerivAt (fun q => A'.symm (F q))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) p := by
      have h1 := (A'.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp
        p hd.hasFDerivAt
      rw [hAF] at h1
      simpa [Function.comp_def] using h1
    refine isOrientationPreservingAt_of_hasFDerivAt_id hderiv ?_
    have hcont : ∀ᶠ y in 𝓝 p, ContinuousAt g₀ y := by
      filter_upwards [isOpen_planeToTriangle_pos.mem_nhds hpos] with y hy
      exact (hsm.contMDiffAt (Filter.mem_of_superset (isOpen_planeToTriangle_pos.mem_nhds hy)
        fun q hq => planeToTriangle_mem_of_pos hq)).continuousAt
    have hsrc : ∀ᶠ y in 𝓝 p, g₀ y ∈ (extChartAt (𝓡∂ 2) (g₀ p)).source :=
      hm.continuousAt.eventually_mem (extChartAt_source_mem_nhds (g₀ p))
    filter_upwards [hcont, hsrc] with y hy hys
    exact A'.symm.continuous.continuousAt.comp
      ((continuousAt_extChartAt' hys).comp (x := y) hy)

end Surface
