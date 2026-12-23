import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OrientationChart
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Topology.Plane.BandStraightening
import Canon.Other.Proofs.Lemmas.Topology.Plane.Smoothing.Small

/-!
# The disc theorem in the plane

Two embeddings of the closed disc of radius two that preserve the orientation correspond, on the
smaller disc of radius `3/2`, by a homeomorphism of the plane that is the end of a compactly
supported motion: each is straightened to a real affine map, and the affine maps differ by a
translation and a linear map of positive determinant, which extend with compact support.

## Main results

* `Canon.exists_planeMotion_discs`: the disc theorem in the plane.
-/

open Set Metric Function Filter Topology
open scoped NNReal unitInterval

noncomputable section

namespace Canon

/-- An injective continuous map of the plane that fixes the points off a compact set is
bijective. -/
theorem bijective_of_fix_off_compact {h : ℂ → ℂ} (hc : Continuous h) (hi : Injective h)
    {K : Set ℂ} (hK : IsCompact K) (hf : ∀ z ∉ K, h z = z) : Bijective h := by
  refine ⟨hi, range_eq_univ.1 ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hout : ∀ z ∈ (ball (0 : ℂ) (R + 1))ᶜ, h z = z := fun z hz => hf z fun hzK => hz
    (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 (hR hzK)).trans_lt (lt_add_one R)))
  have hrange : range h = h '' closedBall 0 (R + 1) ∪ (ball 0 (R + 1))ᶜ := by
    refine subset_antisymm (range_subset_iff.2 fun z => ?_)
      (union_subset (image_subset_range _ _) fun z hz => ⟨z, hout z hz⟩)
    by_cases hz : z ∈ closedBall (0 : ℂ) (R + 1)
    · exact .inl (mem_image_of_mem h hz)
    · have hb : z ∈ (ball (0 : ℂ) (R + 1))ᶜ := fun hb => hz (ball_subset_closedBall hb)
      rw [hout z hb]
      exact .inr hb
  refine IsClopen.eq_univ ⟨?_, ?_⟩ (range_nonempty h)
  · rw [hrange]
    exact ((isCompact_closedBall 0 (R + 1)).image hc).isClosed.union isOpen_ball.isClosed_compl
  · rw [← image_univ]
    exact isOpen_image_of_continuousOn_injOn isOpen_univ hc.continuousOn hi.injOn

/-- A translation agrees on every disc with a homeomorphism fixed off a compact set. -/
theorem exists_homeomorph_translate (v : ℂ) (R : ℝ) :
    ∃ T : ℂ ≃ₜ ℂ, (∃ r, ∀ z, r < ‖z‖ → T z = z) ∧ ∀ z ∈ closedBall (0 : ℂ) R, T z = z + v := by
  set D : ℝ := ‖v‖ + 1 with hD
  have hD0 : 0 < D := by positivity
  set φ : ℂ → ℝ := fun y => max 0 (min 1 ((R + D - ‖y‖) / D)) with hφ
  have hg : ∀ y z : ℂ, |φ y - φ z| ≤ ‖y - z‖ / D := fun y z => by
    calc |φ y - φ z| ≤ |min 1 ((R + D - ‖y‖) / D) - min 1 ((R + D - ‖z‖) / D)| :=
          (abs_max_sub_max_le_max _ _ _ _).trans (by simp)
      _ ≤ |(R + D - ‖y‖) / D - (R + D - ‖z‖) / D| :=
          (abs_min_sub_min_le_max _ _ _ _).trans (by simp)
      _ ≤ ‖y - z‖ / D := by
          rw [← sub_div, abs_div, abs_of_pos hD0]
          refine div_le_div_of_nonneg_right ?_ hD0.le
          rw [show R + D - ‖y‖ - (R + D - ‖z‖) = ‖z‖ - ‖y‖ by ring, abs_sub_comm]
          exact abs_norm_sub_norm_le y z
  set f : ℂ → ℂ := fun y => y + φ y • v with hf
  have hA : ApproximatesLinearOn f
      ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) univ (‖v‖₊ / ‖D‖₊) := by
    intro y _ z _
    have e : f y - f z - ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (y - z) =
        (φ y - φ z) • v := by
      simp only [f, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply, sub_smul]
      abel
    rw [e, norm_smul, Real.norm_eq_abs, NNReal.coe_div, coe_nnnorm, coe_nnnorm,
      Real.norm_of_nonneg hD0.le, div_mul_eq_mul_div, mul_comm ‖v‖, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (hg y z) (norm_nonneg _)
  refine ⟨hA.toHomeomorph f (.inr ?_), ⟨R + D, fun z hz => ?_⟩, fun z hz => ?_⟩
  · have hlt : ‖v‖ / ‖D‖ < 1 := by
      rw [Real.norm_of_nonneg hD0.le, div_lt_one hD0, hD]
      linarith
    simpa [← NNReal.coe_lt_coe] using hlt
  · show f z = z
    have : (R + D - ‖z‖) / D ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hD0.le
    simp [f, φ, min_eq_right (this.trans zero_le_one), max_eq_left this]
  · show f z = z + v
    have hz' := mem_closedBall_zero_iff.1 hz
    have : 1 ≤ (R + D - ‖z‖) / D := (one_le_div hD0).2 (by linarith)
    simp [f, φ, min_eq_left this]

/-- A linear map that preserves the orientation agrees on every disc with a homeomorphism fixed off
a compact set. -/
theorem exists_homeomorph_linear {L : ℂ ≃L[ℝ] ℂ} (hL : IsPlaneOrientationPreservingAt L 0)
    (R : ℝ) :
    ∃ G : ℂ ≃ₜ ℂ, (∃ r, ∀ z, r < ‖z‖ → G z = z) ∧ ∀ z ∈ closedBall (0 : ℂ) R, G z = L z := by
  let c := Complex.orthonormalBasisOneI.repr
  let L' : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (c.symm.toContinuousLinearEquiv.trans L).trans c.toContinuousLinearEquiv
  have hdet := (isOrientationPreservingAt_linear_iff L' (c 0)).1
    (HasLocalClass.congr hL (Eventually.of_forall fun y => rfl))
  obtain ⟨G, ⟨g, C, hC, hg, hgC, -, rfl, hgi, -⟩, hGe⟩ :=
    LocalDiffeotopy.mem_extendableMaps_of_det_pos (A := (L' : _ →L[ℝ] _)) (by exact hdet) R
  let h : ℂ → ℂ := fun z => c.symm (g 1 (c z))
  have hgc : Continuous (g 1) := hg.continuous.comp (Continuous.prodMk_right 1)
  have hhc : Continuous h := c.symm.continuous.comp (hgc.comp c.continuous)
  have hK : IsCompact (c.symm '' C) := hC.image c.symm.continuous
  have hhf : ∀ z ∉ c.symm '' C, h z = z := fun z hz => by
    simp only [h]
    rw [hgC 1 _ fun hm => hz ⟨c z, hm, c.symm_apply_apply z⟩, c.symm_apply_apply]
  have hb := bijective_of_fix_off_compact hhc (c.symm.injective.comp ((hgi 1).comp c.injective))
    hK hhf
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  have hh : IsHomeomorph h := ⟨hhc, fun U hU => isOpen_image_of_continuousOn_injOn hU
    hhc.continuousOn hb.1.injOn, hb⟩
  refine ⟨hh.homeomorph h, ⟨r, fun z hz => ?_⟩, fun z hz => ?_⟩
  · exact hhf z fun hm => absurd (mem_closedBall_zero_iff.1 (hr hm)) (not_le.2 hz)
  · show h z = L z
    simp only [h]
    rw [hGe (c z) (by simpa using hz)]
    simp [L']

/-- A homeomorphism of the plane fixed off a compact set preserves the orientation. -/
theorem isPlaneOrientationPreservingAt_of_fix_off_compact (P : ℂ ≃ₜ ℂ) {r : ℝ}
    (hP : ∀ z, r < ‖z‖ → P z = z) (p : ℂ) : IsPlaneOrientationPreservingAt P p := by
  obtain ⟨τ, hτ, hτ1⟩ := exists_motion_of_bijective P.continuous P.bijective (a := 0)
    (fun z hz => hP z (by simpa using hz)) (subset_univ (closedBall (0 : ℂ) r))
  refine isPlaneOrientationPreservingAt_of_isotopy (fun t => τ (projIcc 0 1 zero_le_one t))
    (hτ.continuous.comp
      (((continuous_projIcc (h := zero_le_one (α := ℝ))).comp continuous_fst).prodMk continuous_snd))
    (fun t _ => (hτ.bijective _).1) (funext fun z => by simpa using hτ.zero z) ?_ p
  rw [projIcc_right]
  exact hτ1

/-- An embedded closed disc that preserves the orientation is carried to a linear map by a
homeomorphism fixed off a compact set. -/
theorem exists_homeomorph_disc_linear {e : ℂ → ℂ} (hc : ContinuousOn e (closedBall 0 2))
    (hi : InjOn e (closedBall 0 2))
    (hp : ∀ w ∈ ball (0 : ℂ) 2, IsPlaneOrientationPreservingAt e w) :
    ∃ (P : ℂ ≃ₜ ℂ) (L : ℂ ≃L[ℝ] ℂ), (∃ r, ∀ z, r < ‖z‖ → P z = z) ∧
      IsPlaneOrientationPreservingAt L 0 ∧ ∀ w ∈ closedBall (0 : ℂ) (3 / 2), P (e w) = L w := by
  obtain ⟨P, L, hP, hPL⟩ := exists_homeomorph_straighten_disc hc hi
  set c := e 0
  obtain ⟨b, hb⟩ := ((isCompact_closedBall (0 : ℂ) 2).image_of_continuousOn hc).isBounded
    |>.subset_closedBall 0
  have hPr : ∀ z, b < ‖z‖ → P z = z := fun z hz => hP z fun hm => absurd
    (mem_closedBall_zero_iff.1 (hb (image_mono ball_subset_closedBall hm))) (not_le.2 hz)
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℂ) (3 / 2)).image
    (L.continuous.const_add c)).isBounded.subset_closedBall 0
  obtain ⟨T, ⟨r, hr⟩, hT⟩ := exists_homeomorph_translate (-c) B
  have hTP : ∀ z, max b r < ‖z‖ → (P.trans T) z = z := fun z hz => by
    rw [Homeomorph.trans_apply, hPr z ((le_max_left _ _).trans_lt hz),
      hr z ((le_max_right _ _).trans_lt hz)]
  have he : ∀ w ∈ closedBall (0 : ℂ) (3 / 2), (P.trans T) (e w) = L w := fun w hw => by
    rw [Homeomorph.trans_apply, hPL w hw, hT _ (hB (mem_image_of_mem _ hw))]
    ring
  refine ⟨P.trans T, L, ⟨_, hTP⟩, ?_, he⟩
  refine IsPlaneOrientationPreservingAt.congr ?_
    (eventually_of_mem (closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 3 / 2)) he)
  exact ((SurfaceOrientation.isPositiveAt_plane (P.trans T).continuous.continuousAt
    (isPlaneOrientationPreservingAt_of_fix_off_compact _ hTP _)).comp (hp 0 (by simp))
    (hc.continuousAt (closedBall_mem_nhds _ (by norm_num))) univ_mem
    (P.trans T).continuous.continuousOn (P.trans T).injective.injOn).preserves

/-- **The disc theorem in the plane.** Two embedded closed discs of radius two that preserve the
orientation correspond on the disc of radius `3/2` by the end of a compactly supported motion. -/
theorem exists_planeMotion_discs {e e' : ℂ → ℂ} (hc : ContinuousOn e (closedBall 0 2))
    (hi : InjOn e (closedBall 0 2))
    (hp : ∀ w ∈ ball (0 : ℂ) 2, IsPlaneOrientationPreservingAt e w)
    (hc' : ContinuousOn e' (closedBall 0 2)) (hi' : InjOn e' (closedBall 0 2))
    (hp' : ∀ w ∈ ball (0 : ℂ) 2, IsPlaneOrientationPreservingAt e' w) :
    ∃ τ, IsPlaneMotion univ τ ∧ ∀ w ∈ closedBall (0 : ℂ) (3 / 2), τ 1 (e w) = e' w := by
  obtain ⟨P, L, ⟨r, hr⟩, hL, hP⟩ := exists_homeomorph_disc_linear hc hi hp
  obtain ⟨P', L', ⟨r', hr'⟩, hL', hP'⟩ := exists_homeomorph_disc_linear hc' hi' hp'
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℂ) (3 / 2)).image
    L.continuous).isBounded.subset_closedBall 0
  have hM : IsPlaneOrientationPreservingAt (L.symm.trans L') 0 := by
    have h := isPlaneOrientationPreservingAt_symm L.toHomeomorph.toOpenPartialHomeomorph
      (mem_univ (0 : ℂ)) hL
    simp only [Homeomorph.toOpenPartialHomeomorph_apply, ContinuousLinearEquiv.coe_toHomeomorph,
      map_zero] at h
    exact ((SurfaceOrientation.isPositiveAt_plane L'.continuous.continuousAt
      ((congrArg _ (map_zero L.symm).symm).mp hL')).comp h L.symm.continuous.continuousAt univ_mem
      L'.continuous.continuousOn L'.injective.injOn).preserves
  obtain ⟨G, ⟨s, hs⟩, hG⟩ := exists_homeomorph_linear hM B
  set Q := (P.trans G).trans P'.symm with hQ
  have hQf : ∀ z, max r (max s r') < ‖z‖ → Q z = z := fun z hz => by
    simp only [max_lt_iff] at hz
    rw [hQ, Homeomorph.trans_apply, Homeomorph.trans_apply, hr z hz.1, hs z hz.2.1,
      P'.symm_apply_eq, hr' z hz.2.2]
  obtain ⟨τ, hτ, hτ1⟩ := exists_motion_of_bijective Q.continuous Q.bijective (a := 0)
    (fun z hz => hQf z (by simpa using hz)) (subset_univ (closedBall (0 : ℂ) (max r (max s r'))))
  refine ⟨τ, hτ, fun w hw => ?_⟩
  rw [hτ1, hQ, Homeomorph.trans_apply, Homeomorph.trans_apply, hP w hw,
    hG _ (hB (mem_image_of_mem _ hw)), P'.symm_apply_eq, hP' w hw]
  simp

end Canon
