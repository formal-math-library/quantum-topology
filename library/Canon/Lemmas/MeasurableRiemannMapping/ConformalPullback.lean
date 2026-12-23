/-
Solutions for a coefficient and for its pullback by a univalent function.
-/
import Canon.Lemmas.MeasurableRiemannMapping.Closure
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Conformal pullback of solutions

If the coefficient of `K` on an open set `V` is the pullback of that of `H` by a univalent `φ`,
then `H ∘ φ ∘ K⁻¹` is holomorphic on `K '' V`.  Near a point of `V` the coefficient of `K` is
approximated by smooth ones equal to the pullback of the smoothed coefficient of `H`, so the
composites of the smooth solutions are holomorphic there and converge uniformly.

## Main results

* `MeasurableRiemann.ae_comp_of_injOn`: null sets pull back under univalent functions.
* `MeasurableRiemann.differentiableOn_comp_symm_of_pullback`: the holomorphy.
-/

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff
open StableMappingClass.Moduli

noncomputable section

namespace MeasurableRiemann

variable {k : ℝ} {φ : ℂ → ℂ} {V : Set ℂ}

/-- What holds almost everywhere holds at almost every image of a univalent function. -/
theorem ae_comp_of_injOn (hV : IsOpen V) (hφ : DifferentiableOn ℂ φ V) (hi : InjOn φ V)
    {P : ℂ → Prop} (h : ∀ᵐ w, P w) : ∀ᵐ z, z ∈ V → P (φ z) := by
  classical
  obtain ⟨N, hsub, hNm, hN⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hg : Measurable (V.piecewise φ 0) :=
    hφ.continuousOn.measurable_piecewise continuousOn_const hV.measurableSet
  set S := V ∩ V.piecewise φ 0 ⁻¹' N
  have hS : MeasurableSet S := hV.measurableSet.inter (hg hNm)
  have himg : volume (φ '' S) = 0 := by
    refine measure_mono_null ?_ hN
    rintro _ ⟨z, ⟨hz, hzN⟩, rfl⟩
    simpa [hz] using hzN
  have hder : ∀ z ∈ S, HasFDerivWithinAt φ
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv φ z)).restrictScalars ℝ) S z := fun z hz =>
    ((hφ.differentiableAt (hV.mem_nhds hz.1)).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hS hder (hi.mono inter_subset_left),
    lintegral_eq_zero_iff' (aemeasurable_ofReal_abs_det_fderivWithin volume hS hder)] at himg
  filter_upwards [(ae_restrict_iff' hS).1 himg] with z hz hzV
  by_contra hP
  refine deriv_ne_zero_of_injOn hV hφ hi hzV ?_
  have h0 := hz ⟨hzV, show V.piecewise φ 0 z ∈ N by simpa [hzV] using hsub hP⟩
  simpa [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_apply,
    LinearMap.det_ring] using h0

/-- A map with the coefficient of a homeomorphism at a point differs from it there by a map with
`∂̄ = 0`. -/
theorem wirtingerBar_comp_symm_eq_zero_of_eq (h₁ : k < 1) {e : ℂ ≃ₜ ℂ} (he : IsNormalised k e)
    {G : ℂ → ℂ} {z m : ℂ} (hG : DifferentiableAt ℝ G z) (hm : ‖m‖ ≤ k)
    (hez : wirtingerBar e z = m * wirtinger e z) (hGz : wirtingerBar G z = m * wirtinger G z) :
    DifferentiableAt ℝ (G ∘ e.symm) (e z) ∧ wirtingerBar (G ∘ e.symm) (e z) = 0 := by
  have hd : DifferentiableAt ℝ (G ∘ e.symm) (e z) :=
    DifferentiableAt.comp (e z) (by rwa [e.symm_apply_apply])
      ((he.symm h₁).contDiff.differentiable one_ne_zero _)
  obtain ⟨c1, c2⟩ := wirtinger_comp (f := G ∘ e.symm) (g := e) (z := z) hd
    (he.contDiff.differentiable one_ne_zero _)
  rw [show (G ∘ e.symm) ∘ e = G from funext fun x => congrArg G (e.symm_apply_apply x), hez]
    at c1 c2
  rw [hGz, c1, map_mul] at c2
  set B := wirtingerBar (G ∘ e.symm) (e z)
  have hB : B * conj (wirtinger e z) * (1 - m * conj m) = 0 := by linear_combination -c2
  have hne : (1 : ℂ) - m * conj m ≠ 0 := fun h => by
    rw [mul_conj, sub_eq_zero] at h
    have h' : normSq m = 1 := by exact_mod_cast h.symm
    rw [normSq_eq_norm_sq] at h'
    nlinarith [norm_nonneg m]
  exact ⟨hd, by simpa [hne, he.wirtinger_ne_zero z] using hB⟩

/-- **Conformal pullback.**  If on `V` the coefficient of `K` is the pullback by a univalent `φ` of
the coefficient of `H`, then `H ∘ φ ∘ K⁻¹` is holomorphic on `K '' V`. -/
theorem differentiableOn_comp_symm_of_pullback (h₀ : 0 ≤ k) (h₁ : k < 1) {κ ρ p r : ℂ → ℂ}
    {H K : ℂ ≃ₜ ℂ} (hκm : AEStronglyMeasurable κ volume) (hκb : ∀ᵐ z, ‖κ z‖ ≤ k)
    (hρm : AEStronglyMeasurable ρ volume) (hρb : ∀ᵐ z, ‖ρ z‖ ≤ k)
    (H0 : H 0 = 0) (H1 : H 1 = 1) (hH : HasWeakWirtinger H p fun z => κ z * p z)
    (K0 : K 0 = 0) (K1 : K 1 = 1) (hK : HasWeakWirtinger K r fun z => ρ z * r z)
    (hV : IsOpen V) (hφ : DifferentiableOn ℂ φ V) (hi : InjOn φ V)
    (hρ : ∀ᵐ z, z ∈ V → ρ z = κ (φ z) * (conj (deriv φ z) / deriv φ z)) :
    DifferentiableOn ℂ (fun w => H (φ (K.symm w))) (K '' V) := by
  rintro _ ⟨z₀, hz₀, rfl⟩
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨ε, hε, hεV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hz₀)
  set b : ContDiffBump z₀ := ⟨ε / 2, ε, by positivity, half_lt_self hε⟩
  have hlκ := locallyIntegrable_of_ae_bound hκm hκb
  have hlρ := locallyIntegrable_of_ae_bound hρm hρb
  set ρn : ℕ → ℂ → ℂ := fun n z =>
    (b z : ℂ) * (mollifyCutoff n κ (φ z) * (conj (deriv φ z) / deriv φ z)) +
      (1 - (b z : ℂ)) * mollifyCutoff n ρ z with hρn
  have hbC : ContDiff ℝ ∞ fun z => (b z : ℂ) := ofRealCLM.contDiff.comp b.contDiff
  have hsmooth : ∀ n, ContDiff ℝ ∞ (ρn n) := fun n => by
    refine ContDiff.add ?_ ((contDiff_const.sub hbC).mul (contDiff_mollifyCutoff hlρ n))
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ V
    · have hd : ContDiffAt ℝ ∞ (deriv φ) z :=
        ((((hφ.deriv hV).contDiffOn hV).restrict_scalars ℝ).contDiffAt (hV.mem_nhds hz))
      exact hbC.contDiffAt.mul ((((contDiff_mollifyCutoff hlκ n).contDiffAt).comp z
        (((hφ.contDiffOn hV).restrict_scalars ℝ).contDiffAt (hV.mem_nhds hz))).mul
          (((conjCLE.contDiff.contDiffAt).comp z hd).mul
            (hd.inv (deriv_ne_zero_of_injOn hV hφ hi hz))))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      have hnot : z ∉ tsupport b := fun h => hz (hεV (b.tsupport_eq ▸ h))
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hnot] with x hx
      simp [hx]
  have hcs : ∀ n, HasCompactSupport (ρn n) := fun n =>
    ((b.hasCompactSupport.comp_left ofReal_zero).mul_right).add
      (hasCompactSupport_mollifyCutoff n).mul_left
  have hbd : ∀ n z, ‖ρn n z‖ ≤ k := fun n z => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_div, norm_conj, norm_real,
      show (1 : ℂ) - (b z : ℂ) = ((1 - b z : ℝ) : ℂ) by push_cast; exact rfl, norm_real,
      Real.norm_of_nonneg b.nonneg, Real.norm_of_nonneg (sub_nonneg.2 b.le_one)]
    calc b z * (‖mollifyCutoff n κ (φ z)‖ * (‖deriv φ z‖ / ‖deriv φ z‖)) +
          (1 - b z) * ‖mollifyCutoff n ρ z‖ ≤ b z * (k * 1) + (1 - b z) * k :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul (norm_mollifyCutoff_le hκb n _)
          (div_self_le_one _) (by positivity) h₀) b.nonneg)
          (mul_le_mul_of_nonneg_left (norm_mollifyCutoff_le hρb n z) (sub_nonneg.2 b.le_one))
      _ = k := by ring
  have hlim : ∀ᵐ z, Tendsto (fun n => ρn n z) atTop (𝓝 (ρ z)) := by
    filter_upwards [ae_tendsto_mollifyCutoff hlρ, hρ,
      ae_comp_of_injOn hV hφ hi (ae_tendsto_mollifyCutoff hlκ)] with z hz hzρ hzκ
    by_cases hzV : z ∈ V
    · have := ((tendsto_const_nhds (x := (b z : ℂ))).mul ((hzκ hzV).mul_const
        (conj (deriv φ z) / deriv φ z))).add
          ((tendsto_const_nhds (x := 1 - (b z : ℂ))).mul hz)
      rw [← hzρ hzV, show (b z : ℂ) * ρ z + (1 - b z) * ρ z = ρ z by ring] at this
      exact this
    · have hb0 : b z = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hzV (hεV (b.tsupport_eq ▸ h))
      simpa [hρn, hb0] using hz
  choose e he hes heb using fun n => exists_smooth_normalised h₁ (hsmooth n) (hcs n) (hbd n)
  choose g hg hgs hgb using fun n => exists_smooth_normalised h₁ (contDiff_mollifyCutoff hlκ n)
    (hasCompactSupport_mollifyCutoff (g := κ) n) (norm_mollifyCutoff_le hκb n)
  obtain ⟨σ, hσ, hug⟩ := exists_subseq_tendsto_of_coefficients h₀ h₁
    (fun n => (contDiff_mollifyCutoff hlκ n).continuous) (norm_mollifyCutoff_le hκb) hκm hκb
    (ae_tendsto_mollifyCutoff hlκ) hg hgs hgb H0 H1 hH (ae_of_all _ fun z => rfl)
  obtain ⟨τ, hτ, hue⟩ := exists_subseq_tendsto_of_coefficients h₀ h₁
    (fun n => (hsmooth (σ n)).continuous) (fun n => hbd (σ n)) hρm hρb
    (hlim.mono fun z hz => hz.comp hσ.tendsto_atTop)
    (e := fun n => e (σ n)) (fun n => he _) (fun n => hes _) (fun n => heb _) K0 K1 hK
    (ae_of_all _ fun z => rfl)
  set i := fun n => σ (τ n)
  obtain ⟨t, ht, htδ⟩ := Metric.continuousAt_iff.1
    (K.symm.continuous.continuousAt (x := K z₀)) (ε / 8) (by positivity)
  simp only [K.symm_apply_apply] at htδ
  have hball : ∀ w ∈ ball (K z₀) t, w ∈ closedBall (0 : ℂ) (‖K z₀‖ + t) := fun w hw => by
    have := norm_le_norm_add_norm_sub' w (K z₀)
    rw [mem_ball, dist_eq_norm] at hw
    rw [mem_closedBall_zero_iff]
    exact this.trans (add_le_add le_rfl hw.le)
  have hclose : ∀ᶠ n in atTop, ∀ w ∈ ball (K z₀) t, dist ((e (i n)).symm w) z₀ < ε / 4 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hue _).2 (ε / 8) (by positivity)]
      with n hn w hw
    have h1 := hn w (hball w hw)
    rw [dist_comm] at h1
    exact (dist_triangle _ (K.symm w) _).trans_lt (by linarith [htδ hw])
  have hhol : ∀ᶠ n in atTop,
      DifferentiableOn ℂ (fun w => g (i n) (φ ((e (i n)).symm w))) (ball (K z₀) t) := by
    filter_upwards [hclose] with n hn w hw
    set z := (e (i n)).symm w
    have hz : z ∈ ball z₀ (ε / 2) := mem_ball.2 (by linarith [hn w hw])
    have hzV : z ∈ V := hεV (closedBall_subset_closedBall (half_le_self hε.le)
      (ball_subset_closedBall hz))
    have hρz : ρn (i n) z = mollifyCutoff (i n) κ (φ z) * (conj (deriv φ z) / deriv φ z) := by
      simp [hρn, b.one_of_mem_closedBall (ball_subset_closedBall hz)]
    have hφz := hφ.differentiableAt (hV.mem_nhds hzV)
    have hgz : DifferentiableAt ℝ (g (i n)) (φ z) :=
      (hg (i n)).contDiff.differentiable one_ne_zero _
    have hφ' := deriv_ne_zero_of_injOn hV hφ hi hzV
    obtain ⟨c1, c2⟩ := wirtinger_comp hgz (hφz.restrictScalars ℝ)
    obtain ⟨i1, i2⟩ := wirtinger_of_differentiableAt hφz
    rw [i1, i2, map_zero, mul_zero, add_zero] at c1
    rw [i1, i2, mul_zero, zero_add, hgb (i n)] at c2
    have hGz : wirtingerBar ((g (i n) : ℂ → ℂ) ∘ φ) z =
        ρn (i n) z * wirtinger ((g (i n) : ℂ → ℂ) ∘ φ) z := by
      rw [c1, c2, hρz]
      field_simp
    obtain ⟨hd, h0⟩ := wirtingerBar_comp_symm_eq_zero_of_eq h₁ (he (i n))
      (hgz.comp z (hφz.restrictScalars ℝ)) (hbd _ _) (heb _ z) hGz
    rw [(e (i n)).apply_symm_apply] at hd h0
    exact (differentiableAt_of_wirtingerBar_eq_zero hd h0).differentiableWithinAt
  have hC : IsCompact (closedBall z₀ ε) := isCompact_closedBall _ _
  obtain ⟨S, hS⟩ := (hC.image_of_continuousOn (hφ.continuousOn.mono hεV)).isBounded.exists_norm_le
  have huc := hC.uniformContinuousOn_of_continuous
    (H.continuous.comp_continuousOn (hφ.continuousOn.mono hεV))
  have hunif : TendstoUniformlyOn (fun n w => g (i n) (φ ((e (i n)).symm w)))
      (fun w => H (φ (K.symm w))) atTop (ball (K z₀) t) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun η hη => ?_
    obtain ⟨δ, hδ, hδH⟩ := Metric.uniformContinuousOn_iff.1 huc (η / 2) (half_pos hη)
    filter_upwards [hclose, Metric.tendstoUniformlyOn_iff.1 (hue _).2 δ hδ,
      hτ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.1 (hug S).1 (η / 2) (half_pos hη))]
      with n hn hen hgn w hw
    have hmem : (e (i n)).symm w ∈ closedBall z₀ ε :=
      mem_closedBall.2 ((hn w hw).le.trans (div_le_self hε.le (by norm_num)))
    refine (dist_triangle _ (H (φ ((e (i n)).symm w))) _).trans_lt ?_
    have h1 : dist (H (φ (K.symm w))) (H (φ ((e (i n)).symm w))) < η / 2 :=
      hδH _ (mem_closedBall.2 ((htδ hw).le.trans (div_le_self hε.le (by norm_num)))) _ hmem
          (hen w (hball w hw))
    have h2 : dist (H (φ ((e (i n)).symm w))) (g (i n) (φ ((e (i n)).symm w))) < η / 2 :=
      hgn _ (mem_closedBall_zero_iff.2 (hS _ (mem_image_of_mem φ hmem)))
    linarith
  exact ((hunif.tendstoLocallyUniformlyOn).differentiableOn hhol isOpen_ball).differentiableAt
    (ball_mem_nhds _ ht)

end MeasurableRiemann
