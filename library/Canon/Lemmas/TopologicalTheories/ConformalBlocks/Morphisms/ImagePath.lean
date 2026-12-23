/-
Images of smooth paths of pointed curves and of their motions.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Image

/-!
# Images of smooth paths

A diffeomorphism of marked surfaces carries smooth paths of pointed curves to smooth paths and
their motions to motions, with the same series at corresponding points.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.IsSmoothPath.image`: smooth paths.
* `FarTopology.ConformalBlocks.PointedCurve.IsMotion.image`: motions.
-/

open Set Filter Topology BordismB BordismB.MarkedSurface
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S T : MarkedSurface} {m : ℕ} {φ : Morphism.MarkedDiffeo S T}
  {c : ℝ → PointedCurve S m}

/-- A coordinate family is carried by a diffeomorphism of marked surfaces. -/
theorem IsCoordinateFamilyAt.image {z : ℝ → S.surface.carrier → ℂ} {t : ℝ} {x : S.surface.carrier}
    (h : IsCoordinateFamilyAt c z t x) (φ : Morphism.MarkedDiffeo S T) :
    IsCoordinateFamilyAt (fun τ => (c τ).image φ) (fun τ y => z τ (φ.1.symm y)) t (φ.1 x) := by
  obtain ⟨U, hU, hs, hh, hb⟩ := h
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun q : ℝ × T.surface.carrier => (q.1, φ.1.symm q.2)) :=
    contMDiff_fst.prodMk (φ.1.symm.contMDiff.comp contMDiff_snd)
  refine ⟨_, hc.continuous.continuousAt.preimage_mem_nhds
    (by rw [φ.1.symm_apply_apply]; exact hU), hs.comp hc.contMDiffOn (subset_preimage_image _ _
      |>.trans (preimage_mono (image_preimage_subset _ _))), fun τ y hy => ?_, ?_⟩
  · exact MDifferentiableAt.comp (M := ((c τ).image φ).complexStructure.Curve)
      (M' := (c τ).complexStructure.Curve) y
      (hh τ (φ.1.symm y) hy) (((c τ).isImage_image φ).mdifferentiable_symm y)
  · have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (z t) x :=
      ((hs.contMDiffAt hU).comp x
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    have e := φ.1.symm_apply_apply x
    have hcomp : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun y => z t (φ.1.symm y)) (φ.1 x) =
        (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (z t) x).comp (mfderiv (𝓡 2) (𝓡 2) φ.1.symm (φ.1 x)) := by
      have := mfderiv_comp (φ.1 x) (g := z t) (f := φ.1.symm) (by rwa [e])
        (φ.1.symm.mdifferentiable Morphism.infty_ne_zero _)
      rw [e] at this
      exact this
    rw [hcomp]
    exact hb.comp (φ.1.symm.mfderivToContinuousLinearEquiv Morphism.infty_ne_zero (φ.1 x)).bijective

/-- **The image of a smooth path is a smooth path.** -/
theorem IsSmoothPath.image (h : IsSmoothPath c) (φ : Morphism.MarkedDiffeo S T) :
    IsSmoothPath fun τ => (c τ).image φ := by
  refine ⟨fun t y => ?_, fun t j => ?_⟩
  · obtain ⟨z, hz⟩ := h.1 t (φ.1.symm y)
    exact ⟨_, φ.1.apply_symm_apply y ▸ hz.image φ⟩
  · obtain ⟨i, rfl⟩ := (indexEquiv φ m).surjective j
    obtain ⟨U, hU, hd, hs⟩ := h.2 t i
    have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (fun q : ℝ × T.surface.carrier => (q.1, φ.1.symm q.2)) :=
      contMDiff_fst.prodMk (φ.1.symm.contMDiff.comp contMDiff_snd)
    have e : φ.1.symm (((c t).image φ).point (indexEquiv φ m i)) = (c t).point i := by
      rw [((c t).isImage_image φ).point_eq, φ.1.symm_apply_apply]
    refine ⟨(fun q : ℝ × T.surface.carrier => (q.1, φ.1.symm q.2)) ⁻¹' U,
      hc.continuous.continuousAt.preimage_mem_nhds (by rw [e]; exact hU), fun q hq => ?_, ?_⟩
    · show φ.1.symm q.2 ∈ (c q.1).coordDomain ((indexEquiv φ m).symm (indexEquiv φ m i))
      rw [Equiv.symm_apply_apply]
      exact hd _ hq
    · refine (hs.comp hc.contMDiffOn subset_rfl).congr fun q _ => ?_
      show (c q.1).coord ((indexEquiv φ m).symm (indexEquiv φ m i)) (φ.1.symm q.2) = _
      rw [Equiv.symm_apply_apply]
      rfl

/-- The vector field carried by a diffeomorphism. -/
def pushField (φ : Morphism.MarkedDiffeo S T)
    (V : ∀ x : S.surface.carrier, TangentSpace (𝓡 2) x) (y : T.surface.carrier) :
    TangentSpace (𝓡 2) y :=
  mfderiv (𝓡 2) (𝓡 2) φ.1 (φ.1.symm y) (V (φ.1.symm y))

/-- The speed along the carried field of a carried family of functions. -/
theorem flowSpeed_comp_symm (φ : Morphism.MarkedDiffeo S T) {z : ℝ → S.surface.carrier → ℂ}
    {t : ℝ} (V : ∀ x : S.surface.carrier, TangentSpace (𝓡 2) x) {y : T.surface.carrier}
    (hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (z t) (φ.1.symm y)) :
    flowSpeed (fun τ y' => z τ (φ.1.symm y')) t (pushField φ V) y =
      flowSpeed z t V (φ.1.symm y) := by
  have h1 := mfderiv_comp_apply (x := φ.1.symm y) (φ.1.symm.mdifferentiable Morphism.infty_ne_zero
    (φ.1 (φ.1.symm y))) (φ.1.mdifferentiable Morphism.infty_ne_zero (φ.1.symm y))
      (V (φ.1.symm y))
  rw [show (φ.1.symm : T.surface.carrier → S.surface.carrier) ∘ φ.1 = id from
    funext φ.1.symm_apply_apply, mfderiv_id, φ.1.apply_symm_apply] at h1
  refine congrArg (deriv (fun τ => z τ (φ.1.symm y)) t + ·) ?_
  refine (mfderiv_comp_apply (x := y) (g := z t) (f := φ.1.symm) hd
    (φ.1.symm.mdifferentiable Morphism.infty_ne_zero y) _).trans ?_
  exact congrArg (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (z t) (φ.1.symm y)) h1.symm

/-- **The image of a motion is a motion**, with the same series at corresponding points. -/
theorem IsMotion.image {t : ℝ} {V : ∀ x : S.surface.carrier, TangentSpace (𝓡 2) x}
    {ℓ : PointIndex S m → LaurentSeries ℂ} (h : IsMotion c t V ℓ)
    (φ : Morphism.MarkedDiffeo S T) :
    IsMotion (fun τ => (c τ).image φ) t (pushField φ V)
      fun j => ℓ ((indexEquiv φ m).symm j) := by
  refine ⟨fun y hy => ?_, fun j => ?_⟩
  · have hx : φ.1.symm y ∉ range (c t).point := by
      rintro ⟨i, hi⟩
      exact hy ⟨indexEquiv φ m i, (((c t).isImage_image φ).point_eq i).trans
        (by rw [hi, φ.1.apply_symm_apply])⟩
    obtain ⟨z, hz, W, hW, hh⟩ := h.1 _ hx
    obtain ⟨U, hU, hs, -, -⟩ := id hz
    obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.1 hU
    refine ⟨_, φ.1.apply_symm_apply y ▸ hz.image φ,
      φ.1.symm ⁻¹' (W ∩ {x | (t, x) ∈ O}), φ.1.symm.continuous.continuousAt.preimage_mem_nhds
        (inter_mem hW ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
          (hO.mem_nhds hxO))), fun w hw => ?_⟩
    refine (MDifferentiableAt.comp (M := ((c t).image φ).complexStructure.Curve) w
      (hh (φ.1.symm w) hw.1)
      (((c t).isImage_image φ).mdifferentiable_symm w)).congr_of_eventuallyEq ?_
    filter_upwards [(φ.1.symm.continuous.tendsto w).eventually
      ((hO.preimage (continuous_const.prodMk continuous_id)).mem_nhds hw.2)] with y' hy'
    exact flowSpeed_comp_symm φ V (((hs.contMDiffAt (mem_of_superset (hO.mem_nhds hy') hOU)).comp
      _ (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp))
  · obtain ⟨i, rfl⟩ := (indexEquiv φ m).surjective j
    simp only [Equiv.symm_apply_apply]
    obtain ⟨-, hsrc, h0⟩ := (c t).insertion.2 i
    have ht : ((c t).insertion.coord i).target ∈ 𝓝 (0 : ℂ) :=
      h0 ▸ ((c t).insertion.coord i).open_target.mem_nhds
        (((c t).insertion.coord i).map_source hsrc)
    filter_upwards [h.2 i, mem_nhdsWithin_of_mem_nhds ht] with s hs hst
    have e : ((c t).image φ).coordInv (indexEquiv φ m i) s = φ.1 ((c t).coordInv i s) := by
      show φ.1 ((c t).coordInv ((indexEquiv φ m).symm (indexEquiv φ m i)) s) = _
      rw [Equiv.symm_apply_apply]
    have hfun : (fun τ => ((c τ).image φ).coord (indexEquiv φ m i)) =
        fun τ y => (c τ).coord i (φ.1.symm y) := by
      funext τ y
      show (c τ).coord ((indexEquiv φ m).symm (indexEquiv φ m i)) (φ.1.symm y) = _
      rw [Equiv.symm_apply_apply]
    rw [e, hfun, flowSpeed_comp_symm φ V, φ.1.symm_apply_apply]
    · exact hs
    · rw [φ.1.symm_apply_apply]
      exact (((c t).contMDiffOn_coord i).contMDiffAt (((c t).insertion.coord i).open_source.mem_nhds
        (((c t).insertion.coord i).map_target hst))).mdifferentiableAt (by simp)

end FarTopology.ConformalBlocks.PointedCurve

end
