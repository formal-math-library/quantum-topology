import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.DefectTQFT.Manifold.InverseNearCompact
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherNotions.CouponTurn.Extension
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Manifold3.WeakReducibility
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Prepare
import Canon.Surface.SmoothMulticurve

/-!
# Discs in the product of the plane and a line

`Canon.BoundsPlaneDiscIn W S` says that the subset `S` of `ℝ² × ℝ` is the rim of a smooth disc whose
inside lies in `W`.  The official smooth discs of a 3-manifold are `Manifold3.IsSmoothDisc`, and the
curves of a surface that bound a disc in the surface are `Surface.BoundsSmoothDisk`.

## Main results

* `Published3.Links.boundsPlaneDiscIn_iff_isSmoothDisc`: the first notion is the second one, read in
  `ℝ² × ℝ`.
* `Published3.Links.boundsSmoothDisk_iff_boundsPlaneDiscIn`: for a surface embedded in `ℝ² × ℝ` the
  third notion is the first one, `W` being the surface.
-/

open Function Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

/-- A set is the rim of a smooth disc of `ℝ² × ℝ` with its inside in `W` exactly when, in the linear
coordinates `Canon.planeLineCoord` of space, it is the boundary circle of a smooth disc whose other
points lie in `W`. -/
theorem boundsPlaneDiscIn_iff_isSmoothDisc (W S : Set Canon.PlaneLine) :
    Canon.BoundsPlaneDiscIn W S ↔
      ∃ D, Manifold3.IsSmoothDisc D (Canon.planeLineCoord ⁻¹' S) ∧
        D \ Canon.planeLineCoord ⁻¹' S ⊆ Canon.planeLineCoord ⁻¹' W := by
  set κ := Canon.planeLineCoord
  have hball : closedBall (0 : ℂ) 1 = ball 0 1 ∪ sphere 0 1 := ball_union_sphere.symm
  constructor
  · rintro ⟨d, hd, himm, hinj, hrim, hin⟩
    have hd' (z : ℂ) : HasFDerivAt d (fderiv ℝ d z) z := (hd.differentiable (by simp) z).hasFDerivAt
    refine ⟨(κ.symm ∘ d) '' closedBall 0 1, ⟨κ.symm ∘ d, ⟨univ, isOpen_univ, subset_univ _,
      (κ.symm.contDiff.comp hd).contMDiff.contMDiffOn⟩, κ.symm.injective.comp_injOn hinj,
      fun z hz => ?_, rfl, ?_⟩, ?_⟩
    · rw [mfderiv_eq_fderiv, (κ.symm.hasFDerivAt.comp z (hd' z)).fderiv]
      exact κ.symm.injective.comp (himm z (by simpa using hz))
    · rw [image_comp, hrim, κ.image_symm_eq_preimage]
    · rintro _ ⟨⟨z, hz, rfl⟩, hzS⟩
      rw [hball] at hz
      refine hz.elim (fun hz => ?_) fun hz => ?_
      · simpa using hin (mem_image_of_mem d hz)
      · refine absurd ?_ hzS
        simpa [← hrim] using mem_image_of_mem d hz
  · rintro ⟨_, ⟨f, ⟨U, hU, hKU, hf⟩, hinj, himm, rfl, hrim⟩, hin⟩
    have hf' : ContDiffOn ℝ ∞ f U := contMDiffOn_iff_contDiffOn.1 hf
    obtain ⟨d, hd, hdf⟩ := FurtherNotions.CouponTurn.exists_contDiff_eventuallyEq
      (isCompact_closedBall (0 : ℂ) 1) hU hKU (κ.contDiff.comp_contDiffOn hf')
    have hdf' (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : d z = κ (f z) := (hdf z hz).self_of_nhds
    have himage (A : Set ℂ) (hA : A ⊆ closedBall 0 1) : d '' A = κ '' (f '' A) := by
      rw [image_image]
      exact image_congr fun z hz => hdf' z (hA hz)
    refine ⟨d, hd, fun z hz => ?_, fun z hz w hw h => ?_, ?_, ?_⟩
    · have hz' : z ∈ closedBall (0 : ℂ) 1 := by simpa using hz
      have h := himm z hz'
      rw [mfderiv_eq_fderiv] at h
      rw [(hdf z hz').fderiv_eq, (κ.hasFDerivAt.comp z ((hf'.contDiffAt
        (hU.mem_nhds (hKU hz'))).differentiableAt (by simp)).hasFDerivAt).fderiv]
      exact κ.injective.comp h
    · rw [hdf' z hz, hdf' w hw] at h
      exact hinj hz hw (κ.injective h)
    · rw [himage _ sphere_subset_closedBall, hrim, image_preimage_eq _ κ.surjective]
    · rw [himage _ ball_subset_closedBall, image_subset_iff]
      rintro _ ⟨z, hz, rfl⟩
      refine hin ⟨mem_image_of_mem f (ball_subset_closedBall hz), fun h => ?_⟩
      rw [← hrim] at h
      obtain ⟨w, hw, hwz⟩ := h
      rw [hinj (sphere_subset_closedBall hw) (ball_subset_closedBall hz) hwz] at hw
      exact absurd (mem_sphere_zero_iff_norm.1 hw) (mem_ball_zero_iff.1 hz).ne

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- Let a surface be embedded in `ℝ² × ℝ`.  A subset bounds a smooth disc in the surface exactly
when it lies in the interior of the surface and is the rim of a smooth disc of `ℝ² × ℝ` whose inside
lies in the interior of the surface. -/
theorem boundsSmoothDisk_iff_boundsPlaneDiscIn {i : F → Canon.PlaneLine}
    (hi : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Canon.PlaneLine) ∞ i) (hemb : IsEmbedding i)
    (himm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, Canon.PlaneLine) i x)) (C : Set F) :
    Surface.BoundsSmoothDisk C ↔ C ⊆ (𝓡∂ 2).interior F ∧
      Canon.BoundsPlaneDiscIn (i '' (𝓡∂ 2).interior F) (i '' C) := by
  let κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  constructor
  · rintro ⟨e, hes, het, hball, rfl⟩
    have hint (x : F) (hx : x ∈ e.source) : x ∈ (𝓡∂ 2).interior F :=
      (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph (𝓡∂ 2) x).2 ⟨e, hx⟩
    have hU : IsOpen (κ ⁻¹' e.target) := e.open_target.preimage κ.continuous
    have hKU : closedBall (0 : ℂ) 1 ⊆ κ ⁻¹' e.target := fun z hz => hball (by simpa using hz)
    have hs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (e.symm ∘ κ) (κ ⁻¹' e.target) :=
      het.comp κ.contDiff.contMDiff.contMDiffOn Subset.rfl
    obtain ⟨d, hd, hdf⟩ := FurtherNotions.CouponTurn.exists_contDiff_eventuallyEq
      (isCompact_closedBall (0 : ℂ) 1) hU hKU
      (contMDiffOn_iff_contDiffOn.1 (hi.comp_contMDiffOn hs))
    have hdf' (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : d z = i (e.symm (κ z)) :=
      (hdf z hz).self_of_nhds
    have himage (r : Set ℂ) (hr : r ⊆ closedBall 0 1) : d '' r = i '' (e.symm '' (κ '' r)) := by
      rw [image_image, image_image]
      exact image_congr fun z hz => hdf' z (hr hz)
    refine ⟨?_, d, hd, fun z hz => ?_, fun z hz w hw h => ?_, ?_, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact hint _ (e.map_target (hball (sphere_subset_closedBall hv)))
    · have hz' : z ∈ closedBall (0 : ℂ) 1 := by simpa using hz
      have he : e.MDifferentiable (𝓡∂ 2) (𝓡 2) :=
        ⟨hes.mdifferentiableOn (by simp), het.mdifferentiableOn (by simp)⟩
      have h1 := (he.symm.mdifferentiableAt (x := κ z) (hKU hz')).hasMFDerivAt.comp z
        κ.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt
      have h2 := ((hi _).mdifferentiableAt (by simp)).hasMFDerivAt.comp z h1
      rw [(hdf z hz').fderiv_eq, ← mfderiv_eq_fderiv]
      refine (Eq.substr h2.mfderiv ?_ : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Canon.PlaneLine)
        (i ∘ e.symm ∘ κ) z))
      exact (himm _).comp ((he.symm.mfderiv_bijective (x := κ z) (hKU hz')).1.comp κ.injective)
    · rw [hdf' z hz, hdf' w hw] at h
      exact κ.injective (e.symm.injOn (hKU hz) (hKU hw) (hemb.injective h))
    · rw [himage _ sphere_subset_closedBall, κ.image_sphere, map_zero]
    · rw [himage _ ball_subset_closedBall, κ.image_ball, map_zero]
      refine image_mono ?_
      rintro _ ⟨v, hv, rfl⟩
      exact hint _ (e.map_target (hball (ball_subset_closedBall hv)))
  · rintro ⟨hC, d, hd, hdi, hinj, hrim, hin⟩
    -- the disc as a map from the closed ball into the surface
    have hmem (p : Manifold.ClosedBall 2) : κ.symm p.val ∈ closedBall (0 : ℂ) 1 := by
      simpa using p.norm_val_le
    have hu (p : Manifold.ClosedBall 2) : ∃ x ∈ (𝓡∂ 2).interior F, i x = d (κ.symm p.val) := by
      have h := hmem p
      rw [← ball_union_sphere] at h
      refine h.elim (fun h => hin (mem_image_of_mem d h)) fun h => ?_
      obtain ⟨x, hx, hxd⟩ := hrim.subset (mem_image_of_mem d h)
      exact ⟨x, hC hx, hxd⟩
    choose u huint hud using hu
    have hval : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Canon.PlaneLine) ∞
        fun p : Manifold.ClosedBall 2 => d (κ.symm p.val) :=
      (hd.comp κ.symm.contDiff).contMDiff.comp Manifold.ClosedBall.contMDiff_val
    have huc : Continuous u := hemb.isInducing.continuous_iff.2
      (hval.continuous.congr fun p => (hud p).symm)
    have hus : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ u := fun p =>
      Manifold.contMDiffAt_of_comp_eq_of_injective_mfderiv hi hval huc hud (himm _)
    -- a left inverse of the disc gives coordinates on the surface
    obtain ⟨g, hg, hgd⟩ := FurtherNotions.CouponTurn.exists_leftInverse hd
      (isCompact_closedBall (0 : ℂ) 1) hinj fun z hz => hdi z (by simpa using hz)
    let f : F → EuclideanSpace ℝ (Fin 2) := fun x => κ (g (i x))
    have hf : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ f := (κ.contDiff.comp hg).contMDiff.comp hi
    have hfu (p : Manifold.ClosedBall 2) : f (u p) = p.val := by
      simp only [f, hud, hgd _ (hmem p), κ.apply_symm_apply]
    have hloc (p : Manifold.ClosedBall 2) : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡 2) ∞ f (u p) := by
      refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) (huint p)
        (.of_forall hf) ?_
      have h1 := mfderiv_comp p ((hf (u p)).mdifferentiableAt (by simp))
        ((hus p).mdifferentiableAt (by simp))
      rw [show f ∘ u = Manifold.ClosedBall.val from funext hfu] at h1
      have hsurj : Surjective (mfderiv (𝓡∂ 2) (𝓡 2) f (u p)) := fun w => by
        obtain ⟨v, hv⟩ := (Manifold.ClosedBall.bijective_mfderiv_val p).2 w
        exact ⟨mfderiv (𝓡∂ 2) (𝓡∂ 2) u p v, (DFunLike.congr_fun h1 v).symm.trans hv⟩
      let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        (mfderiv (𝓡∂ 2) (𝓡 2) f (u p)).toLinearMap
      exact ⟨LinearMap.injective_iff_surjective (f := L).2 hsurj, hsurj⟩
    have : Nonempty F := ⟨u ⟨0, by simp⟩⟩
    obtain ⟨Φ, hKΦ, -, hΦf⟩ := DefectTQFT.exists_partialDiffeomorph_near_compact (f := f)
      (K := range u) (U := {x | IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡 2) ∞ f x})
      (isCompact_range huc) (by
        rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
        rw [hfu, hfu] at h
        rw [Manifold.ClosedBall.ext h]) (isOpen_iff_mem_nhds.2 fun x ⟨Ψ, hx, hΨ⟩ =>
          Filter.mem_of_superset (Ψ.open_source.mem_nhds hx) fun y hy => ⟨Ψ, hy, hΨ⟩)
      (range_subset_iff.2 hloc) fun x hx => hx
    have hsrc (p : Manifold.ClosedBall 2) : u p ∈ Φ.source := hKΦ (mem_range_self p)
    have hΦu (p : Manifold.ClosedBall 2) : Φ (u p) = p.val := by rw [hΦf, hfu]
    have hΦs (p : Manifold.ClosedBall 2) : Φ.symm p.val = u p := by
      rw [← hΦu]
      exact Φ.left_inv (hsrc p)
    refine ⟨Φ.toOpenPartialHomeomorph, Φ.contMDiffOn_toFun, Φ.contMDiffOn_invFun, ?_, ?_⟩
    · intro v hv
      have hv1 : ‖v‖ ≤ 1 := by simpa using hv
      exact mem_of_eq_of_mem (hΦu (.mk v hv1)).symm (Φ.map_source (hsrc _))
    refine Subset.antisymm (fun x hx => ?_) ?_
    · obtain ⟨z, hz, hzx⟩ := hrim.superset (mem_image_of_mem i hx)
      have hz1 : ‖κ z‖ = 1 := by simpa using hz
      have hux : u (.mk (κ z) hz1.le) = x := hemb.injective (by simp [hud, hzx])
      exact ⟨κ z, by simpa using hz1, (hΦs (.mk (κ z) hz1.le)).trans hux⟩
    · rintro _ ⟨v, hv, rfl⟩
      have hv1 : ‖v‖ = 1 := by simpa using hv
      obtain ⟨x, hx, hxd⟩ := hrim.subset (mem_image_of_mem d
        (show κ.symm v ∈ sphere (0 : ℂ) 1 by simpa using hv1))
      have hux : u (.mk v hv1.le) = x := hemb.injective ((hud _).trans hxd.symm)
      exact mem_of_eq_of_mem ((hΦs (.mk v hv1.le)).trans hux) hx

end Published3.Links
