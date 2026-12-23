/-
The frame sign of a trivial framed knot in a coordinate ball.
-/
import Canon.Lemmas.Skein.FrameSign.Chart
import Canon.Lemmas.Skein.FrameSign.Presentation
import Canon.Lemmas.Skein.TorusChart
import Canon.Lemmas.Skein.TrivialKnot

/-!
# The frame sign of a trivial framed knot

The image of the standard flat annulus under a coordinate ball of a parallelized manifold has
frame sign `1`: its loop of frames contracts, with the base point, to a planar frame at the
centre of the ball turning once around, and a full turn has sign `-1`.  So adding a trivial
framed knot to a family of bands does not change its frame sign.

## Main results

* `Skein.FrameSign.bandLoop_comp_tiltedBand`: the loop of frames of the image of the standard
  flat annulus under a map of `ℝ³` with injective differentials has sign `-1`.
* `Skein.FrameSign.linkSignOf_append_comp_tiltedBand`: a family of bands with one more band, the
  image of the standard flat annulus, has the same frame sign.
* `Skein.IsTrivialUnion.frameSign_eq`: the union of a framed link with a trivial framed knot has
  the frame sign of the link.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Skein.FrameSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {τ : TangentBundle J M → Fin 3 → ℝ}

/-- Two horizontal unit vectors at an angle `α` with `sin α ≠ 0` from each other are
independent. -/
theorem linearIndependent_planeDir_of_sin_ne_zero {α : ℝ} (hα : sin α ≠ 0) (θ : ℝ) :
    LinearIndependent ℝ ![planeDir θ, planeDir (θ + α)] := by
  simpa using linearIndependent_planeDir_add hα θ 0

/-- The core of the standard flat annulus is the circle of radius `3 / 2`. -/
theorem tiltedBand_zero_core (s : ℝ) :
    tiltedBand 0 (s, 0) = (3 / 2 : ℝ) • planeDir (2 * π * s) := by
  ext i
  fin_cases i <;> simp [tiltedBand, planeDir]

/-- The derivative of the standard flat annulus along its core. -/
theorem fderiv_tiltedBand_zero_fst (s : ℝ) :
    fderiv ℝ (tiltedBand 0) (s, 0) (1, 0) = (3 * π) • planeDir (2 * π * s + π / 2) := by
  have hθ : HasDerivAt (fun t : ℝ => 2 * π * (s + t)) (2 * π) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add s).const_mul (2 * π)
  ext i
  have key := TorusChart.hasDerivAt_line_apply (differentiable_tiltedBand 0 (s, 0)) (1, 0) i
  fin_cases i
  · have h0 : HasDerivAt (fun t : ℝ => (3 / 2 : ℝ) * cos (2 * π * (s + t)))
        (3 / 2 * (-sin (2 * π * s) * (2 * π))) 0 := by
      simpa using hθ.cos.const_mul (3 / 2 : ℝ)
    have h := key.unique (by simpa [tiltedBand] using h0)
    simp only [Fin.zero_eta] at h ⊢
    rw [h]
    simp [planeDir, cos_add_pi_div_two]
    ring
  · have h0 : HasDerivAt (fun t : ℝ => (3 / 2 : ℝ) * sin (2 * π * (s + t)))
        (3 / 2 * (cos (2 * π * s) * (2 * π))) 0 := by
      simpa using hθ.sin.const_mul (3 / 2 : ℝ)
    have h := key.unique (by simpa [tiltedBand] using h0)
    simp only [Fin.mk_one] at h ⊢
    rw [h]
    simp [planeDir, sin_add_pi_div_two]
    ring
  · have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const _ _
    have h := key.unique (by simpa [tiltedBand] using h0)
    simp only [Fin.reduceFinMk] at h ⊢
    rw [h]
    simp [planeDir]

/-- The derivative of the standard flat annulus across its core. -/
theorem fderiv_tiltedBand_zero_snd (s : ℝ) :
    fderiv ℝ (tiltedBand 0) (s, 0) (0, 1) = (1 / 2 : ℝ) • planeDir (2 * π * s) := by
  have hr : HasDerivAt (fun t : ℝ => (3 / 2 : ℝ) + t / 2) (1 / 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).div_const 2).const_add (3 / 2 : ℝ)
  ext i
  have key := TorusChart.hasDerivAt_line_apply (differentiable_tiltedBand 0 (s, 0)) (0, 1) i
  fin_cases i
  · have h0 : HasDerivAt (fun t : ℝ => ((3 / 2 : ℝ) + t / 2) * cos (2 * π * s))
        (1 / 2 * cos (2 * π * s)) 0 := hr.mul_const _
    have h := key.unique (by simpa [tiltedBand] using h0)
    simp only [Fin.zero_eta] at h ⊢
    rw [h]
    simp [planeDir]
  · have h0 : HasDerivAt (fun t : ℝ => ((3 / 2 : ℝ) + t / 2) * sin (2 * π * s))
        (1 / 2 * sin (2 * π * s)) 0 := hr.mul_const _
    have h := key.unique (by simpa [tiltedBand] using h0)
    simp only [Fin.mk_one] at h ⊢
    rw [h]
    simp [planeDir]
  · have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const _ _
    have h := key.unique (by simpa [tiltedBand] using h0)
    simp only [Fin.reduceFinMk] at h ⊢
    rw [h]
    simp [planeDir]

/-- **The loop of frames of a trivial framed knot.**  Let `φ` be a smooth map of `ℝ³` into a
parallelized manifold whose differentials are injective.  The loop of frames of the image under
`φ` of the standard flat annulus has sign `-1`: moving the base point along the radii to the
centre deforms it to a planar frame turning once around at one point. -/
theorem bandLoop_comp_tiltedBand (hτ : IsParallelization J τ)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J ∞ φ)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ x)) :
    bandLoop J τ (fun p => φ (tiltedBand 0 p)) = -1 := by
  have hα : sin (-(π / 2)) ≠ 0 := by simp
  -- the loop of frames of the band, in the chart
  have h0 : (fun t : ℝ => bandFrame J τ (fun p => φ (tiltedBand 0 p)) (t, 0)) =
      fun t => chartFrame J τ φ ((1 - (0 : ℝ)) • (3 / 2 : ℝ) • planeDir (2 * π * t))
        (planeDir (2 * π * t + π / 2)) (planeDir (2 * π * t)) := by
    funext t
    rw [bandFrame_chart_comp ((hφ.mdifferentiable (by simp)) _)
      (differentiable_tiltedBand 0 (t, 0)), fderiv_tiltedBand_zero_fst,
      fderiv_tiltedBand_zero_snd, tiltedBand_zero_core, sub_zero, one_smul]
    unfold chartFrame
    rw [hτ.chartVec_smul, hτ.chartVec_smul]
    have h3 := flagFrame_smul_add
      (chartVec J τ φ ((3 / 2 : ℝ) • planeDir (2 * π * t)) (planeDir (2 * π * t + π / 2)))
      (chartVec J τ φ ((3 / 2 : ℝ) • planeDir (2 * π * t)) (planeDir (2 * π * t)))
      (α := 3 * π) (by positivity) 0 (γ := 1 / 2) (by norm_num)
    rw [zero_smul, zero_add] at h3
    exact h3
  -- the deformation: the base point `(1 - c) • (3 / 2) • planeDir (2πt)` moves to the centre
  have hG : ContinuousOn
      (fun q : ℝ × ℝ => chartFrame J τ φ ((1 - q.2) • (3 / 2 : ℝ) • planeDir (2 * π * q.1))
        (planeDir (2 * π * q.1 + π / 2)) (planeDir (2 * π * q.1)))
      (uIcc (0 : ℝ) 1 ×ˢ uIcc (0 : ℝ) 1) := by
    have hpv : Continuous fun q : ℝ × ℝ => planeDir (2 * π * q.1) :=
      continuous_planeDir.comp (by fun_prop)
    have hpv' : Continuous fun q : ℝ × ℝ => planeDir (2 * π * q.1 + π / 2) :=
      continuous_planeDir.comp (by fun_prop)
    have hpv₂ : Continuous fun q : ℝ × ℝ => (3 / 2 : ℝ) • planeDir (2 * π * q.1) :=
      hpv.const_smul (3 / 2 : ℝ)
    have hbase : Continuous fun q : ℝ × ℝ => (1 - q.2) • (3 / 2 : ℝ) • planeDir (2 * π * q.1) :=
      (continuous_const.sub continuous_snd).smul hpv₂
    refine hτ.continuousOn_chartFrame hφ hbase.continuousOn hpv'.continuousOn hpv.continuousOn
      (fun _ _ => hinj _) fun q _ => ?_
    have h := linearIndependent_planeDir_of_sin_ne_zero hα (2 * π * q.1 + π / 2)
    rwa [add_neg_cancel_right] at h
  have hab : ∀ c ∈ uIcc (0 : ℝ) 1,
      chartFrame J τ φ ((1 - c) • (3 / 2 : ℝ) • planeDir (2 * π * 0))
          (planeDir (2 * π * 0 + π / 2)) (planeDir (2 * π * 0)) =
        chartFrame J τ φ ((1 - c) • (3 / 2 : ℝ) • planeDir (2 * π * 1))
          (planeDir (2 * π * 1 + π / 2)) (planeDir (2 * π * 1)) := by
    intro c _
    have e1 : 2 * π * 1 = 2 * π * 0 + 2 * π := by ring
    have e2 : 2 * π * 1 + π / 2 = 2 * π * 0 + π / 2 + 2 * π := by ring
    rw [e2, e1, planeDir_add_two_pi, planeDir_add_two_pi]
  have h := FundamentalGroup.segValue_eq_of_homotopy_loop (φ := spin) (η := spider)
    (G := fun q : ℝ × ℝ => chartFrame J τ φ ((1 - q.2) • (3 / 2 : ℝ) • planeDir (2 * π * q.1))
      (planeDir (2 * π * q.1 + π / 2)) (planeDir (2 * π * q.1))) hG hab
  -- the end of the deformation is a planar frame turning at the centre
  have h1 : (fun t : ℝ => chartFrame J τ φ ((1 - (1 : ℝ)) • (3 / 2 : ℝ) • planeDir (2 * π * t))
      (planeDir (2 * π * t + π / 2)) (planeDir (2 * π * t))) =
      (fun θ => chartFrame J τ φ 0 (planeDir θ) (planeDir (θ + -(π / 2)))) ∘
        fun t : ℝ => 2 * π * t + π / 2 := by
    funext t
    simp only [Function.comp, sub_self, zero_smul, add_neg_cancel_right]
  have hF : ContinuousOn
      (fun θ : ℝ => chartFrame J τ φ 0 (planeDir θ) (planeDir (θ + -(π / 2)))) univ :=
    hτ.continuousOn_chartFrame hφ continuousOn_const continuous_planeDir.continuousOn
      (continuous_planeDir.comp (continuous_id.add continuous_const)).continuousOn
      (fun _ _ => hinj 0) fun θ _ => linearIndependent_planeDir_of_sin_ne_zero hα θ
  have e1 : 2 * π * 0 + π / 2 = π / 2 := by ring
  have e2 : 2 * π * 1 + π / 2 = π / 2 + 2 * π := by ring
  rw [← h0, h1] at h
  unfold bandLoop
  rw [seg, h, FundamentalGroup.segValue_comp (s := univ) ordConnected_univ hF (by fun_prop)
    (mapsTo_univ _ _), e1, e2]
  exact hτ.seg_chartFrame_planeDir hφ (hinj 0) hα (π / 2)

/-- The image of the standard flat annulus under a smooth map of `ℝ³` into a parallelized
manifold with injective differentials has frame sign `1`. -/
theorem bandSign_comp_tiltedBand (hτ : IsParallelization J τ)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J ∞ φ)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ x)) :
    bandSign J τ (fun p => φ (tiltedBand 0 p)) = 1 := by
  rw [bandSign, bandLoop_comp_tiltedBand hτ hφ hinj, neg_neg]

/-- **Adding a trivial framed knot.**  A family of bands in a parallelized manifold with one more
band, the image of the standard flat annulus under a smooth map of `ℝ³` with injective
differentials, has the same frame sign. -/
theorem linkSignOf_append_comp_tiltedBand (hτ : IsParallelization J τ)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J ∞ φ)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ x)) {n : ℕ}
    (b : Fin n → ℝ × ℝ → M) :
    linkSignOf J τ (Fin.append b fun _ : Fin 1 => fun p => φ (tiltedBand 0 p)) =
      linkSignOf J τ b := by
  unfold linkSignOf
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.append_right_eq_snoc, Fin.snoc_castSucc, Fin.snoc_last]
  rw [bandSign_comp_tiltedBand hτ hφ hinj, mul_one]

end Skein.FrameSign

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] [T2Space M] {τ : TangentBundle J M → Fin 3 → ℝ}

/-- **The frame sign of a union with a trivial framed knot.**  In an oriented parallelized
manifold, the disjoint union of a framed link `L` and a trivial framed knot has the same frame
sign as `L`. -/
theorem IsTrivialUnion.frameSign_eq (hτ : FrameSign.IsParallelization J τ)
    {o : Manifold.Orientation J M} {L L' : FramedLink J M} (h : IsTrivialUnion o L L') :
    L'.frameSign J τ = L.frameSign J τ := by
  obtain ⟨φ, hφ, hdisj, hL'⟩ := h
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have hL0 : (L : Set M) = bandSet b := hL
  have hab := SkeinModule.isBandFamily_comp_tiltedBand hφ 0
  have hasub : bandSet (fun _ : Fin 1 => fun p => φ (tiltedBand 0 p)) = φ '' standardAnnulus := by
    rw [bandSet_comp φ fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero]
  have hann : standardAnnulus ⊆ standardBall := by
    rw [← bandSet_tiltedBand_zero]
    rintro x ⟨-, s, t, ht, rfl⟩
    exact tiltedBand_mem_standardBall 0 ht
  have hc : IsBandFamily J (Fin.append b fun _ : Fin 1 => fun p => φ (tiltedBand 0 p)) :=
    hb.append hab (by
      rw [hasub, ← hL0]
      exact (hdisj.mono_left (image_mono hann)).symm)
  have hset : (L' : Set M) =
      bandSet (Fin.append b fun _ : Fin 1 => fun p => φ (tiltedBand 0 p)) := by
    rw [hL', bandSet_append, hasub, hL0]
  have hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ x) := by
    intro x
    obtain ⟨B, hB, -⟩ := hφ.2.1 x
    have hBe : ⇑(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ x) = ⇑B :=
      funext fun v => (hB v).symm
    rw [hBe]
    exact B.injective
  rw [FramedLink.frameSign_eq hτ hc hset, FramedLink.frameSign_eq hτ hb hL0]
  exact FrameSign.linkSignOf_append_comp_tiltedBand hτ hφ.1 hinj b

end Skein
