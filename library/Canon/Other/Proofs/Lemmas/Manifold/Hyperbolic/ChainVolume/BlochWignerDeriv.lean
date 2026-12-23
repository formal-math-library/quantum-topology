import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.BlochWigner
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The differential of the Bloch–Wigner function

Away from `0` and `1` the Bloch–Wigner function is differentiable, on the real axis too, with
differential `log |z| d arg (1 - z) - log |1 - z| d arg z`.

## Main results

* `Canon.hasFDerivAt_blochWigner`
-/

noncomputable section

open Complex Filter Topology Metric Set

namespace Canon

/-- The differential of the Bloch–Wigner function at a point. -/
def blochWignerDifferential (z : ℂ) : ℂ →L[ℝ] ℝ :=
  imCLM.comp ((((Real.log ‖z‖ : ℂ) * -(1 - z)⁻¹ - (Real.log ‖1 - z‖ : ℂ) * z⁻¹)) •
    (1 : ℂ →L[ℝ] ℂ))

/-- The value of the differential on a tangent vector. -/
theorem blochWignerDifferential_apply (z h : ℂ) :
    blochWignerDifferential z h =
      Real.log ‖z‖ * (-h / (1 - z)).im - Real.log ‖1 - z‖ * (h / z).im := by
  have e : ((Real.log ‖z‖ : ℂ) * -(1 - z)⁻¹ - (Real.log ‖1 - z‖ : ℂ) * z⁻¹) * h =
      (Real.log ‖z‖ : ℂ) * (-h / (1 - z)) - (Real.log ‖1 - z‖ : ℂ) * (h / z) := by ring
  simp only [blochWignerDifferential, ContinuousLinearMap.comp_apply,
    imCLM_apply, smul_apply, one_apply_eq_self, smul_eq_mul, e]
  simp

variable {w : ℂ}

/-- A choice of the argument near a point other than `0`. -/
theorem exists_hasFDerivAt_argument (h0 : w ≠ 0) :
    ∃ a : ℂ → ℝ, ∀ᶠ z in 𝓝 w, z = ‖z‖ * exp (a z * I) ∧
      HasFDerivAt a (imCLM.comp (z⁻¹ • (1 : ℂ →L[ℝ] ℂ))) z := by
  refine ⟨fun z => (log (z / w)).im + w.arg, ?_⟩
  have h : ∀ᶠ z in 𝓝 w, z / w ∈ slitPlane := by
    refine (continuous_id.div_const w).continuousAt.preimage_mem_nhds
      (isOpen_slitPlane.mem_nhds ?_)
    simp [h0, slitPlane]
  filter_upwards [h] with z hz
  have hz0 : z ≠ 0 := fun e => slitPlane_ne_zero hz (by simp [e])
  refine ⟨?_, ?_⟩
  · have hp := polar_mul (norm_mul_exp_arg_mul_I (z / w)).symm (norm_mul_exp_arg_mul_I w).symm
    rw [div_mul_cancel₀ z h0] at hp
    simpa [log_im] using hp
  · have hd : HasDerivAt (fun u : ℂ => log (u / w)) z⁻¹ z := by
      have := ((hasDerivAt_id z).div_const w).clog hz
      refine this.congr_deriv ?_
      simp only [id_eq]
      field_simp
    have h2 := (imCLM.hasFDerivAt.comp z (hd.hasFDerivAt.restrictScalars ℝ)).add_const w.arg
    refine h2.congr_fderiv ?_
    ext v
    simp [mul_comm]

/-- The Bloch–Wigner function is continuous away from `0` and `1`. -/
theorem continuousAt_blochWigner (h0 : w ≠ 0) (h1 : w ≠ 1) : ContinuousAt blochWigner w := by
  obtain ⟨a, ha⟩ := exists_hasFDerivAt_argument h0
  obtain ⟨b, hb⟩ := exists_hasFDerivAt_argument (sub_ne_zero.2 h1.symm)
  have hb' := (continuous_const.sub continuous_id : Continuous fun z : ℂ => 1 - z).continuousAt
    (x := w) |>.eventually hb
  have hc : ContinuousAt (fun z => triangleValue (a z) (b (1 - z))) w := by
    have h3 := ha.self_of_nhds.2.continuousAt
    have h4 : ContinuousAt (fun z => b (1 - z)) w :=
      ContinuousAt.comp (g := b) (hb.self_of_nhds.2.continuousAt) (by fun_prop)
    simp only [triangleValue]
    exact ((continuous_lobachevsky.continuousAt.comp h3).add
      (continuous_lobachevsky.continuousAt.comp (h4.sub h3))).sub
        (continuous_lobachevsky.continuousAt.comp h4)
  refine hc.congr ?_
  filter_upwards [ha, hb', eventually_ne_nhds h0, eventually_ne_nhds h1] with z za zb z0 z1
  exact (blochWigner_eq_triangleValue z0 z1 za.1 zb.1).symm

/-- The three angles of a triangle that is not flat have sines other than `0`. -/
theorem sin_argument_ne_zero {a b : ℝ} (hw : w.im ≠ 0) (ha : w = ‖w‖ * exp (a * I))
    (hb : 1 - w = ‖1 - w‖ * exp (b * I)) :
    Real.sin a ≠ 0 ∧ Real.sin b ≠ 0 ∧ Real.sin (b - a) ≠ 0 := by
  have h0 : w ≠ 0 := fun e => hw (by simp [e])
  refine ⟨fun h => hw ?_, fun h => hw ?_, fun h => hw ?_⟩
  · rw [ha]
    simp [exp_ofReal_mul_I_im, h]
  · have := congrArg im hb
    simpa [exp_ofReal_mul_I_im, h] using this
  · have := congrArg im (polar_div hb ha)
    rw [mul_im, exp_ofReal_mul_I_im, ofReal_re, ofReal_im, h] at this
    simpa [sub_div, div_self h0, inv_im, normSq_eq_zero, h0] using this

/-- Off the real axis the differential is the one that the Lobachevsky functions give. -/
theorem hasFDerivAt_blochWigner_of_im_ne_zero (hw : w.im ≠ 0) :
    HasFDerivAt blochWigner (blochWignerDifferential w) w := by
  have h0 : w ≠ 0 := fun e => hw (by simp [e])
  have h1 : w ≠ 1 := fun e => hw (by simp [e])
  obtain ⟨a, ha⟩ := exists_hasFDerivAt_argument h0
  obtain ⟨b, hb⟩ := exists_hasFDerivAt_argument (sub_ne_zero.2 h1.symm)
  have hb' := (continuous_const.sub continuous_id : Continuous fun z : ℂ => 1 - z).continuousAt
    (x := w) |>.eventually hb
  set T : ℂ → ℝ := fun z => triangleValue (a z) (b (1 - z)) with hT
  have hsub : HasFDerivAt (fun z : ℂ => 1 - z) (-(1 : ℂ →L[ℝ] ℂ)) w :=
    (hasFDerivAt_id (𝕜 := ℝ) w).const_sub (1 : ℂ)
  have hda := ha.self_of_nhds.2
  have hdb := hb.self_of_nhds.2.comp w hsub
  have key : ∀ v : ℂ, HasDerivAt (fun t : ℝ => T (w + t • v)) (blochWignerDifferential w v) 0 := by
    intro v
    have hl : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
    have e := hasDerivAt_triangleValue (w := w) (t := (0 : ℝ)) hw
      (hda.comp_hasDerivAt_of_eq 0 hl (by simp)) (hdb.comp_hasDerivAt_of_eq 0 hl (by simp))
      (by simpa using ha.self_of_nhds.1) (by simpa using hb.self_of_nhds.1)
    refine e.congr_deriv ?_
    rw [blochWignerDifferential_apply]
    simp [div_eq_inv_mul]
  have hd : DifferentiableAt ℝ T w := by
    have hs : ∀ {θ : ℝ}, Real.sin θ ≠ 0 → DifferentiableAt ℝ lobachevsky θ := fun h =>
      (hasDerivAt_lobachevsky_of_sin_ne_zero h).differentiableAt
    obtain ⟨na, nb, nc⟩ := sin_argument_ne_zero hw ha.self_of_nhds.1 hb.self_of_nhds.1
    exact (((hs na).comp w hda.differentiableAt).add
      ((hs nc).comp w (hdb.differentiableAt.sub hda.differentiableAt))).sub
        ((hs nb).comp w hdb.differentiableAt)
  have hT' : HasFDerivAt T (blochWignerDifferential w) w := by
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext v
    have hl : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
    exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).unique (key v)
  refine hT'.congr_of_eventuallyEq ?_
  filter_upwards [ha, hb', eventually_ne_nhds h0, eventually_ne_nhds h1] with z za zb z0 z1
  exact blochWigner_eq_triangleValue z0 z1 za.1 zb.1

/-- The differential is continuous away from `0` and `1`. -/
theorem continuousAt_blochWignerDifferential (h0 : w ≠ 0) (h1 : w ≠ 1) :
    ContinuousAt blochWignerDifferential w := by
  have h1' : 1 - w ≠ 0 := sub_ne_zero.2 h1.symm
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hn' : ‖1 - w‖ ≠ 0 := norm_ne_zero_iff.2 h1'
  unfold blochWignerDifferential
  refine ContinuousAt.clm_comp continuousAt_const ?_
  refine ContinuousAt.smul (f := fun z : ℂ => (Real.log ‖z‖ : ℂ) * -(1 - z)⁻¹ -
    (Real.log ‖1 - z‖ : ℂ) * z⁻¹) ?_ continuousAt_const
  fun_prop (disch := assumption)

/-- The Bloch–Wigner function is differentiable away from `0` and `1`. -/
theorem hasFDerivAt_blochWigner (h0 : w ≠ 0) (h1 : w ≠ 1) :
    HasFDerivAt blochWigner (blochWignerDifferential w) w := by
  by_cases hw : w.im = 0
  swap
  · exact hasFDerivAt_blochWigner_of_im_ne_zero hw
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (isOpen_ne.mem_nhds h0) (isOpen_ne.mem_nhds h1))
  have side : ∀ s : ℝ, s ≠ 0 → HasFDerivWithinAt blochWigner (blochWignerDifferential w)
      (closure (ball w (r / 2) ∩ {z : ℂ | 0 < s * z.im})) w := by
    intro s hs
    have hopen : IsOpen (ball w (r / 2) ∩ {z : ℂ | 0 < s * z.im}) :=
      isOpen_ball.inter (isOpen_lt continuous_const (continuous_const.mul continuous_im))
    have hsub : ∀ z ∈ closure (ball w (r / 2) ∩ {z : ℂ | 0 < s * z.im}), z ≠ 0 ∧ z ≠ 1 := by
      intro z hz
      exact hball (closedBall_subset_ball (by linarith : r / 2 < r)
        (closure_ball_subset_closedBall (closure_mono inter_subset_left hz)))
    have him : ∀ z ∈ ball w (r / 2) ∩ {z : ℂ | 0 < s * z.im}, z.im ≠ 0 := fun z hz e => by
      simpa [e] using hz.2
    refine hasFDerivWithinAt_closure_of_tendsto_fderiv (fun z hz =>
      (hasFDerivAt_blochWigner_of_im_ne_zero (him z hz)).differentiableAt.differentiableWithinAt)
      ((convex_ball _ _).inter ?_) hopen
      (fun z hz => (continuousAt_blochWigner (hsub z hz).1 (hsub z hz).2).continuousWithinAt) ?_
    · exact convex_halfSpace_gt (s • imLm).isLinear 0
    · refine Tendsto.congr' ?_
        ((continuousAt_blochWignerDifferential h0 h1).tendsto.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (hasFDerivAt_blochWigner_of_im_ne_zero (him z hz)).fderiv.symm
  refine ((side 1 one_ne_zero).union (side (-1) (by norm_num))).hasFDerivAt ?_
  refine Filter.mem_of_superset (ball_mem_nhds w (half_pos hr)) fun z hz => ?_
  rcases lt_trichotomy z.im 0 with h | h | h
  · exact Or.inr (subset_closure ⟨hz, by simpa using h⟩)
  · refine Or.inl (mem_closure_iff_nhds_basis nhds_basis_ball |>.2 fun ε hε => ?_)
    obtain ⟨t, ht, htε, htb⟩ : ∃ t : ℝ, 0 < t ∧ t < ε ∧ z + t * I ∈ ball w (r / 2) := by
      have hc : Tendsto (fun t : ℝ => z + t * I) (𝓝[>] 0) (𝓝 z) := by
        have : Continuous fun t : ℝ => z + t * I := by fun_prop
        simpa using this.tendsto 0 |>.mono_left nhdsWithin_le_nhds
      obtain ⟨t, ⟨htb, hte⟩, ht⟩ := ((hc.eventually (isOpen_ball.mem_nhds hz)).and
        (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hε))).and self_mem_nhdsWithin
        |>.exists
      exact ⟨t, ht, hte, htb⟩
    exact ⟨z + t * I, ⟨htb, by simp [h, ht]⟩, by simp [abs_of_pos ht, htε]⟩
  · exact Or.inl (subset_closure ⟨hz, by simpa using h⟩)

end Canon
