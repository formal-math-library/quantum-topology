/-
The flux of a solution through the fibres of a line of zeros.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Zeros
import Canon.Lemmas.SeibergWitten.ZeroLine.FluxParts
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The flux through a fibre of a line of zeros

Over a fibre of a line of zeros a solution of the Seiberg-Witten equations consists of a connection
`q` and two parts `α`, `β` of the spinor. In the model `α` is holomorphic, `β` is antiholomorphic
and `ᾱ β = m z̄`. The flux through the fibre is an integral of these data, cut off far out, with a
logarithm `l` of `α / z`. It is bounded, and if `β` has no zeros then it is quadratic in the
differences from the model.

## Main definition

* `SeibergWitten.ZeroLine.fibreFlux`

## Main results

* `SeibergWitten.ZeroLine.norm_fibreFlux_le`: the flux is bounded.
* `SeibergWitten.ZeroLine.norm_fibreFlux_le_integral`: the flux is quadratic.
-/

open Complex MeasureTheory Metric SeibergWitten.PlaneVortex Set StableMappingClass.Moduli Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

/-- The flux through a fibre of a solution with the connection `q` and the parts `α` and `β` of the
spinor, for the cut-off function `ρ` and a logarithm `l` of `α / z`. -/
def fibreFlux (m : ℂ) (ρ q α β l : ℂ → ℂ) : ℂ :=
  ∫ z, (ρ z * (-dbar q α z * conj (β z) - I * conj m * z * q z) -
    2 * wirtingerBar ρ z * (conj m * z * l z))

variable {m : ℂ} {ρ q α β l : ℂ → ℂ} {K r s N M δ : ℝ}

/-- The operators of a smooth connection take smooth functions to smooth functions. -/
theorem contDiffOn_dbar {U : Set ℂ} (hU : IsOpen U) (hq : ContDiffOn ℝ ∞ q U)
    (hα : ContDiffOn ℝ ∞ α U) :
    ContDiffOn ℝ ∞ (dbar q α) U ∧ ContDiffOn ℝ ∞ (del q α) U :=
  ⟨(contDiffOn_const.mul (contDiffOn_wirtinger hU hα).2).sub ((contDiffOn_const.mul hq).mul hα),
    (contDiffOn_const.mul (contDiffOn_wirtinger hU hα).1).sub
      ((contDiffOn_const.mul (conjCLE.contDiff.comp_contDiffOn hq)).mul hα)⟩

private theorem norm_integral_le {F : ℂ → ℂ} {C : ℝ} (h0 : ∀ z ∉ closedBall (0 : ℂ) s, F z = 0)
    (hC : ∀ z ∈ closedBall (0 : ℂ) s, ‖F z‖ ≤ C) :
    ‖∫ z, F z‖ ≤ C * volume.real (closedBall (0 : ℂ) s) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  exact norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top hC

/-- The derivatives of a function with a logarithm. -/
theorem wirtinger_of_eq_mul_exp {z : ℂ} (hl : DifferentiableAt ℝ l z) (hz : z ≠ 0)
    (h : α =ᶠ[𝓝 z] fun w => w * exp (l w)) :
    wirtinger α z = α z * (1 / z + wirtinger l z) ∧ wirtingerBar α z = α z * wirtingerBar l z := by
  have h1 := wirtinger_mul (f := fun w : ℂ => w) (g := fun w => exp (l w)) (z := z)
    differentiableAt_id hl.cexp
  have h2 := wirtinger_of_differentiableAt (f := fun w : ℂ => w) (z := z) differentiableAt_id
  have h3 := wirtinger_exp hl
  rw [(wirtinger_congr h).1, (wirtinger_congr h).2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2,
    h.self_of_nhds]
  constructor
  · simp
    field_simp
  · ring

/-- **The flux through a fibre is bounded.** -/
theorem norm_fibreFlux_le (hK : 0 < K) (hsr : s < r) (hρ : ContDiff ℝ ∞ ρ)
    (hs : tsupport ρ ⊆ closedBall 0 s) (hρK : ∀ z ∈ tsupport (fderiv ℝ ρ), K < ‖z‖)
    (hM : ∀ z, ‖ρ z‖ ≤ M ∧ ‖wirtinger ρ z‖ ≤ M ∧ ‖wirtingerBar ρ z‖ ≤ M)
    (hq : ContDiffOn ℝ ∞ q (ball 0 r)) (hα : ContDiffOn ℝ ∞ α (ball 0 r))
    (hβ : ContDiffOn ℝ ∞ β (ball 0 r)) (hl : ContDiffOn ℝ ∞ l {z ∈ ball 0 r | K < ‖z‖})
    (hαl : ∀ z ∈ ball (0 : ℂ) r, K < ‖z‖ → α z = z * exp (l z))
    (hN : ∀ z ∈ closedBall (0 : ℂ) s, ‖dbar q α z‖ ≤ N ∧ ‖del q α z‖ ≤ N ∧ ‖β z‖ ≤ N ∧
      |(wirtinger q z).im| ≤ N ∧ (K < ‖z‖ → 1 ≤ N * ‖α z‖)) :
    ‖fibreFlux m ρ q α β l‖ ≤ (M * N ^ 2 + ‖m‖ * s ^ 2 * (M * N + M * N ^ 2 + M / K)) *
      volume.real (closedBall (0 : ℂ) s) := by
  have hc : HasCompactSupport ρ :=
    (isCompact_closedBall 0 s).of_isClosed_subset (isClosed_tsupport ρ) hs
  have hU : IsOpen (ball (0 : ℂ) r) := isOpen_ball
  have hV : IsOpen {z ∈ ball (0 : ℂ) r | K < ‖z‖} :=
    hU.inter (isOpen_lt continuous_const continuous_norm)
  have hρU : tsupport ρ ⊆ ball 0 r := hs.trans (closedBall_subset_ball hsr)
  have hρV : tsupport (fderiv ℝ ρ) ⊆ {z ∈ ball (0 : ℂ) r | K < ‖z‖} := fun z hz =>
    ⟨hρU (tsupport_fderiv_subset ℝ hz), hρK z hz⟩
  have hf : ContDiffOn ℝ ∞ (fun z => -I / 2 * q z) (ball 0 r) := contDiffOn_const.mul hq
  have hg : ContDiffOn ℝ ∞ (fun z => -I / 2 * conj (q z)) (ball 0 r) :=
    contDiffOn_const.mul (conjCLE.contDiff.comp_contDiffOn hq)
  obtain ⟨k1, k2⟩ := integral_moment hU hV hρ hc hρU hρV (hf.of_le (by simp)) (hg.of_le (by simp))
    (hl.of_le (by simp))
  have i1 : Integrable fun z => ρ z * (dbar q α z * conj (β z)) :=
    integrable_mul_of_tsupport_subset hU hρ.continuous hc hρU
      ((contDiffOn_dbar hU hq hα).1.continuousOn.mul
        (continuous_conj.comp_continuousOn hβ.continuousOn))
  have e1 : fibreFlux m ρ q α β l = -(∫ z, ρ z * (dbar q α z * conj (β z))) +
      2 * conj m * ∫ z, z * (ρ z * (-I / 2 * q z) - wirtingerBar ρ z * l z) := by
    rw [← integral_const_mul, ← integral_neg, ← integral_add i1.fun_neg (k1.const_mul _), fibreFlux]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    ring
  have hd {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f (ball 0 r)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
      DifferentiableAt ℝ f z := (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have b1 := norm_integral_le (s := s) (F := fun z => ρ z * (dbar q α z * conj (β z)))
    (C := M * N ^ 2) (fun z hz => by simp [image_eq_zero_of_notMem_tsupport fun h => hz (hs h)])
    fun z hz => by
      rw [norm_mul, norm_mul, RCLike.norm_conj, sq]
      have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN z hz).1
      gcongr
      · exact (norm_nonneg _).trans (hM z).1
      · exact (hM z).1
      · exact (hN z hz).1
      · exact (hN z hz).2.2.1
  have b2 := norm_integral_le (s := s) (F := fun z => z ^ 2 / 2 * (ρ z *
      (wirtinger (fun z => -I / 2 * q z) z - wirtingerBar (fun z => -I / 2 * conj (q z)) z) +
        (wirtinger ρ z * (-I / 2 * q z + wirtingerBar l z) -
          wirtingerBar ρ z * (-I / 2 * conj (q z) + wirtinger l z))))
    (C := s ^ 2 / 2 * (M * N + M * N ^ 2 + M / K)) (fun z hz => by
      have h := fun h => hz (hs h)
      simp [image_eq_zero_of_notMem_tsupport h, wirtinger_of_notMem_tsupport h])
    fun z hz => by
      have hz' : z ∈ ball (0 : ℂ) r := closedBall_subset_ball hsr hz
      obtain ⟨n1, n2, -, n3, n4⟩ := hN z hz
      obtain ⟨m1, m2, m3⟩ := hM z
      have hN0 : 0 ≤ N := (norm_nonneg _).trans n1
      have hM0 : 0 ≤ M := (norm_nonneg _).trans m1
      have c1 : wirtinger (fun z => -I / 2 * q z) z -
          wirtingerBar (fun z => -I / 2 * conj (q z)) z = (wirtinger q z).im := by
        have hqc : DifferentiableAt ℝ (fun w => conj (q w)) z :=
          conjCLE.differentiableAt.comp z (hd hq hz')
        rw [(wirtinger_const_mul _ (hd hq hz')).1, (wirtinger_const_mul _ hqc).2,
          (wirtinger_conj (hd hq hz')).2, im_eq_sub_conj, eq_div_iff (by simp)]
        linear_combination -(wirtinger q z - conj (wirtinger q z)) * I_sq
      have c2 : ‖wirtinger ρ z * (-I / 2 * q z + wirtingerBar l z)‖ ≤ M * (N ^ 2 / 2) ∧
          ‖wirtingerBar ρ z * (-I / 2 * conj (q z) + wirtinger l z)‖ ≤
            M * (N ^ 2 / 2 + 1 / K) := by
        by_cases hzρ : z ∈ tsupport (fderiv ℝ ρ)
        · have hzK := hρK z hzρ
          have hz0 : z ≠ 0 := norm_pos_iff.1 (hK.trans hzK)
          have h1 := wirtinger_of_eq_mul_exp (α := α)
            ((hl.contDiffAt (hV.mem_nhds (hρV hzρ))).differentiableAt (by simp)) hz0
            (by filter_upwards [hV.mem_nhds (hρV hzρ)] with w hw using hαl w hw.1 hw.2)
          have h2 := n4 hzK
          have hα0 : α z ≠ 0 := fun h => by
            rw [h, norm_zero, mul_zero] at h2
            exact absurd h2 (by norm_num)
          have h3 : -I / 2 * q z + wirtingerBar l z = dbar q α z / α z / 2 := by
            rw [dbar, h1.2]
            field_simp
            ring
          have h4 : -I / 2 * conj (q z) + wirtinger l z = del q α z / α z / 2 - 1 / z := by
            rw [del, h1.1]
            field_simp
            ring
          have h5 {x : ℂ} (hx : ‖x‖ ≤ N) : ‖x / α z / 2‖ ≤ N ^ 2 / 2 := by
            rw [norm_div, norm_div, Complex.norm_ofNat]
            gcongr
            rw [div_le_iff₀ (norm_pos_iff.2 hα0)]
            nlinarith
          rw [norm_mul, norm_mul, h3, h4]
          constructor
          · gcongr
            exact h5 n1
          · gcongr
            refine (norm_sub_le _ _).trans (add_le_add (h5 n2) ?_)
            rw [norm_div, norm_one]
            gcongr
        · rw [image_eq_zero_of_notMem_tsupport fun h => hzρ ((tsupport_wirtinger_subset ρ).1 h),
            image_eq_zero_of_notMem_tsupport fun h => hzρ ((tsupport_wirtinger_subset ρ).2 h),
            zero_mul, zero_mul, norm_zero]
          constructor <;> positivity
      have hzs : ‖z‖ ≤ s := mem_closedBall_zero_iff.1 hz
      rw [c1, norm_mul, norm_div, norm_pow, Complex.norm_ofNat]
      gcongr
      refine (norm_add_le _ _).trans ?_
      have h6 : ‖ρ z * ((wirtinger q z).im : ℂ)‖ ≤ M * N := by
        rw [norm_mul, norm_real]
        gcongr
        exact n3
      have h7 := (norm_sub_le _ _).trans (add_le_add c2.1 c2.2)
      refine (add_le_add h6 h7).trans_eq ?_
      ring
  rw [e1, k2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_mul, norm_neg, norm_mul, Complex.norm_ofNat, RCLike.norm_conj]
  refine (add_le_add b1 (mul_le_mul_of_nonneg_left b2 (by positivity))).trans_eq ?_
  ring

/-- **The flux through a fibre is quadratic** if the second part of the spinor has no zeros. -/
theorem norm_fibreFlux_le_integral (hK : 0 < K) (hsr : s < r) (hρ : ContDiff ℝ ∞ ρ)
    (hs : tsupport ρ ⊆ closedBall 0 s) (hρK : ∀ z ∈ tsupport (fderiv ℝ ρ), K < ‖z‖)
    (hM : ∀ z, ‖ρ z‖ ≤ M ∧ ‖wirtinger ρ z‖ ≤ M ∧ ‖wirtingerBar ρ z‖ ≤ M)
    (hq : ContDiffOn ℝ ∞ q (ball 0 r)) (hα : ContDiffOn ℝ ∞ α (ball 0 r))
    (hβ : ContDiffOn ℝ ∞ β (ball 0 r)) (hl : ContDiffOn ℝ ∞ l {z ∈ ball 0 r | K < ‖z‖})
    (hαl : ∀ z ∈ ball (0 : ℂ) r, K < ‖z‖ → α z = z * exp (l z)) (hm : m ≠ 0) (hδ : 0 < δ)
    (hβδ : ∀ z ∈ closedBall (0 : ℂ) s, δ ≤ ‖β z‖)
    (hP : ∀ z ∈ closedBall (0 : ℂ) s, K < ‖z‖ →
      ‖conj (α z) * β z - m * conj z‖ ≤ ‖m‖ * ‖z‖ / 4) :
    ‖fibreFlux m ρ q α β l‖ ≤ (M / δ + 2 * M / (‖m‖ * K)) * ∫ z in closedBall (0 : ℂ) s,
      (‖del q β z‖ ^ 2 + ‖conj (α z) * β z - m * conj z‖ ^ 2) := by
  have hc : HasCompactSupport ρ :=
    (isCompact_closedBall 0 s).of_isClosed_subset (isClosed_tsupport ρ) hs
  have hB : IsOpen (ball (0 : ℂ) r) := isOpen_ball
  have hsB : closedBall (0 : ℂ) s ⊆ ball 0 r := closedBall_subset_ball hsr
  set γ : ℂ → ℂ := fun z => conj (β z) with hγ
  have hγB : ContDiffOn ℝ ∞ γ (ball 0 r) := conjCLE.contDiff.comp_contDiffOn hβ
  set P : ℂ → ℂ := fun z => α z * γ z - conj m * z with hPdef
  have hPB : ContDiffOn ℝ ∞ P (ball 0 r) :=
    (hα.mul hγB).sub (contDiffOn_const.mul contDiffOn_id)
  have hPn (z : ℂ) : ‖P z‖ = ‖conj (α z) * β z - m * conj z‖ := by
    rw [← RCLike.norm_conj (P z)]
    simp [hPdef, hγ]
  set U : Set ℂ := ball 0 r ∩ γ ⁻¹' {0}ᶜ with hUdef
  have hU : IsOpen U := hγB.continuousOn.isOpen_inter_preimage hB isOpen_compl_singleton
  set V : Set ℂ := {z ∈ ball (0 : ℂ) r | K < ‖z‖} ∩
    (fun z => ‖P z‖ - ‖m‖ * ‖z‖) ⁻¹' Iio 0 with hVdef
  have hV₀ : IsOpen {z ∈ ball (0 : ℂ) r | K < ‖z‖} :=
    hB.inter (isOpen_lt continuous_const continuous_norm)
  have hV₀B : {z ∈ ball (0 : ℂ) r | K < ‖z‖} ⊆ ball 0 r := fun z hz => hz.1
  have hV : IsOpen V := ((hPB.continuousOn.norm.sub (by fun_prop)).mono
    hV₀B).isOpen_inter_preimage hV₀ isOpen_Iio
  have hρU : tsupport ρ ⊆ U := fun z hz => ⟨hsB (hs hz), fun h => by
    have h1 := hβδ z (hs hz)
    have h2 : β z = 0 := by simpa [hγ] using h
    rw [h2, norm_zero] at h1
    exact absurd h1 (not_le.2 hδ)⟩
  have hρV : tsupport (fderiv ℝ ρ) ⊆ V := fun z hz => by
    have h1 := hs (tsupport_fderiv_subset ℝ hz)
    have h2 := hP z h1 (hρK z hz)
    have h3 : 0 < ‖m‖ * ‖z‖ := mul_pos (norm_pos_iff.2 hm) (hK.trans (hρK z hz))
    refine ⟨⟨hsB h1, hρK z hz⟩, ?_⟩
    rw [mem_preimage, mem_Iio, hPn]
    linarith
  have hm' : conj m ≠ 0 := by simpa using hm
  have hV0 : ∀ z ∈ V, z ≠ 0 ∧ ‖P z / (conj m * z)‖ < 1 := fun z hz => by
    have h1 : z ≠ 0 := norm_pos_iff.1 (hK.trans hz.1.2)
    refine ⟨h1, ?_⟩
    rw [norm_div, norm_mul, RCLike.norm_conj, div_lt_one (by positivity)]
    exact sub_neg.1 hz.2
  set h : ℂ → ℂ := fun z => log (1 + P z / (conj m * z)) with hh
  have hhV : ContDiffOn ℝ ∞ h V := fun z hz => by
    have h1 := (hV0 z hz).1
    have h2 : ContDiffAt ℝ ∞ (fun z => 1 + P z / (conj m * z)) z := by
      simp only [div_eq_mul_inv]
      exact contDiffAt_const.add ((hPB.contDiffAt (hB.mem_nhds hz.1.1)).mul
        ((contDiffAt_const.mul contDiffAt_id).inv (mul_ne_zero hm' h1)))
    exact ((contDiffAt_log (mem_slitPlane_of_norm_lt_one (hV0 z hz).2)).restrict_scalars
      ℝ |>.comp z h2).contDiffWithinAt
  set l' : ℂ → ℂ := fun z => l z - h z with hl'
  have hl'V : ContDiffOn ℝ ∞ l' V := (hl.mono fun z hz => hz.1).sub hhV
  have hγl : ∀ z ∈ V, γ z = conj m * exp (-l' z) := fun z hz => by
    obtain ⟨h1, h2⟩ := hV0 z hz
    have h3 : exp (h z) = 1 + P z / (conj m * z) :=
      exp_log (slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one h2))
    have h4 : exp (h z) = exp (l z) * γ z / conj m := by
      rw [h3]
      simp only [hPdef, hαl z hz.1.1 hz.1.2]
      field_simp
      ring
    rw [hl', neg_sub, exp_sub, h4]
    field_simp
  have hγU : ContDiffOn ℝ ∞ γ U := hγB.mono inter_subset_left
  have hd {f : ℂ → ℂ} {W : Set ℂ} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) {z : ℂ} (hz : z ∈ W) :
      DifferentiableAt ℝ f z := (hf.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)
  have hi : ContDiffOn ℝ ∞ (fun z => (γ z)⁻¹) U := hγU.inv fun z hz => hz.2
  set f : ℂ → ℂ := fun z => wirtingerBar γ z * (γ z)⁻¹ with hf
  set g : ℂ → ℂ := fun z => wirtinger γ z * (γ z)⁻¹ with hg
  have hfU : ContDiffOn ℝ ∞ f U := (contDiffOn_wirtinger hU hγU).2.mul hi
  have hgU : ContDiffOn ℝ ∞ g U := (contDiffOn_wirtinger hU hγU).1.mul hi
  have c1 : ∀ z ∈ U, wirtinger f z - wirtingerBar g z = 0 := fun z hz => by
    have h1 := (wirtinger_mul (hd hU hfU hz) (hd hU hγU hz)).1
    have h2 := (wirtinger_mul (hd hU hgU hz) (hd hU hγU hz)).2
    have h3 : (fun w => f w * γ w) =ᶠ[𝓝 z] wirtingerBar γ := by
      filter_upwards [hU.mem_nhds hz] with w hw using inv_mul_cancel_right₀ hw.2 _
    have h4 : (fun w => g w * γ w) =ᶠ[𝓝 z] wirtinger γ := by
      filter_upwards [hU.mem_nhds hz] with w hw using inv_mul_cancel_right₀ hw.2 _
    rw [(wirtinger_congr h3).1] at h1
    rw [(wirtinger_congr h4).2] at h2
    have h5 := wirtinger_wirtingerBar_of_contDiffAt
      (contDiffAt_infty.1 (hγU.contDiffAt (hU.mem_nhds hz)) 2)
    have h6 : γ z ≠ 0 := hz.2
    refine (mul_eq_zero.1 (?_ : (wirtinger f z - wirtingerBar g z) * γ z = 0)).resolve_right h6
    have h7 : f z * wirtinger γ z = g z * wirtingerBar γ z := by
      simp only [hf, hg]
      ring
    linear_combination h5 - h1 + h2 - h7
  have c2 : ∀ z ∈ V, f z + wirtingerBar l' z = 0 ∧ g z + wirtinger l' z = 0 := fun z hz => by
    have h1 : DifferentiableAt ℝ l' z := hd hV hl'V hz
    have h2 : γ =ᶠ[𝓝 z] fun w => conj m * exp (-l' w) := by
      filter_upwards [hV.mem_nhds hz] with w hw using hγl w hw
    have h3 : wirtinger (fun w => -l' w) z = -wirtinger l' z ∧
        wirtingerBar (fun w => -l' w) z = -wirtingerBar l' z := by
      simp only [wirtinger, wirtingerBar, fderiv_fun_neg, neg_apply]
      constructor <;> ring
    have h4 := wirtinger_const_mul (f := fun w => exp (-l' w)) (conj m) h1.fun_neg.cexp
    have h5 := wirtinger_exp (u := fun w => -l' w) h1.fun_neg
    have h6 : conj m * exp (-l' z) ≠ 0 := mul_ne_zero hm' (exp_ne_zero _)
    simp only [hf, hg, (wirtinger_congr h2).1, (wirtinger_congr h2).2, h4.1, h4.2, h5.1, h5.2,
      h3.1, h3.2, hγl z hz]
    constructor <;> field_simp <;> ring
  have key := integral_moment hU hV hρ hc hρU hρV (hfU.of_le (by simp)) (hgU.of_le (by simp))
    (hl'V.of_le (by simp))
  have key' : ∫ z, z * (ρ z * f z - wirtingerBar ρ z * l' z) = 0 := by
    rw [key.2, neg_eq_zero]
    refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
    have h1 : ρ z * (wirtinger f z - wirtingerBar g z) = 0 := by
      by_cases hz : z ∈ tsupport ρ
      · rw [c1 z (hρU hz), mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
    have h2 : wirtinger ρ z * (f z + wirtingerBar l' z) = 0 ∧
        wirtingerBar ρ z * (g z + wirtinger l' z) = 0 := by
      by_cases hz : z ∈ tsupport (fderiv ℝ ρ)
      · rw [(c2 z (hρV hz)).1, (c2 z (hρV hz)).2, mul_zero, mul_zero]
        exact ⟨rfl, rfl⟩
      · rw [image_eq_zero_of_notMem_tsupport fun h => hz ((tsupport_wirtinger_subset ρ).1 h),
          image_eq_zero_of_notMem_tsupport fun h => hz ((tsupport_wirtinger_subset ρ).2 h),
          zero_mul, zero_mul]
        exact ⟨rfl, rfl⟩
    simp only [h1, h2.1, h2.2, Pi.zero_apply, sub_zero, add_zero, mul_zero]
  have kP := (integral_mul_wirtinger_add hB (hρ.of_le (by simp)) hc (hs.trans hsB)
    (hPB.of_le (by simp))).2
  set G : ℂ → ℂ := fun z => ρ z * (P z * conj (del q β z / β z)) +
    2 * wirtingerBar ρ z * (P z - conj m * z * h z) with hG
  have e1 (z : ℂ) : ρ z * (-dbar q α z * conj (β z) - I * conj m * z * q z) -
      2 * wirtingerBar ρ z * (conj m * z * l z) =
        G z + 2 * conj m * (z * (ρ z * f z - wirtingerBar ρ z * l' z)) -
          2 * (ρ z * wirtingerBar P z + wirtingerBar ρ z * P z) := by
    by_cases hz : z ∈ tsupport ρ
    · have hzB := hsB (hs hz)
      have h1 : γ z ≠ 0 := (hρU hz).2
      have h2 : wirtingerBar P z = wirtingerBar α z * γ z + α z * wirtingerBar γ z := by
        have k1 : DifferentiableAt ℝ (fun z : ℂ => z) z := differentiableAt_id
        have k2 := (wirtinger_of_differentiableAt (f := fun z : ℂ => z) (z := z)
          differentiableAt_id).2
        have k3 := (wirtinger_add ((hd hB hα hzB).mul (hd hB hγB hzB)) (k1.const_mul (-conj m))).2
        have k4 : P = fun w => (α * γ) w + -conj m * w := by
          funext w
          simp only [hPdef, Pi.mul_apply]
          ring
        rw [k4, k3, (wirtinger_const_mul _ k1).2, k2, mul_zero, add_zero]
        exact (wirtinger_mul (hd hB hα hzB) (hd hB hγB hzB)).2
      have h3 : wirtingerBar γ z = conj (wirtinger β z) := (wirtinger_conj (hd hB hβ hzB)).2
      have h4 : conj (del q β z / β z) = (2 * wirtingerBar γ z + I * q z * γ z) / γ z := by
        rw [h3, map_div₀, del]
        simp [hγ, Complex.conj_ofNat]
      simp only [hG, h4, h2, hf, hl', dbar]
      change _ * (_ * γ z - _) - _ = _
      simp only [hPdef]
      field_simp
      ring
    · simp [hG, image_eq_zero_of_notMem_tsupport hz, (wirtinger_of_notMem_tsupport hz).2]
  have hG0 : ∀ z ∉ closedBall (0 : ℂ) s, G z = 0 := fun z hz => by
    have h := fun h => hz (hs h)
    simp [hG, image_eq_zero_of_notMem_tsupport h, (wirtinger_of_notMem_tsupport h).2]
  have e2 : fibreFlux m ρ q α β l = ∫ z in closedBall (0 : ℂ) s, G z := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hG0]
    have j1 : Integrable fun z => ρ z * (-dbar q α z * conj (β z) - I * conj m * z * q z) :=
      integrable_mul_of_tsupport_subset hB hρ.continuous hc (hs.trans hsB)
        (((contDiffOn_dbar hB hq hα).1.continuousOn.neg.mul hγB.continuousOn).sub
          ((by fun_prop : Continuous fun z => I * conj m * z).continuousOn.mul hq.continuousOn))
    have j2 : Integrable fun z => 2 * wirtingerBar ρ z * (conj m * z * l z) :=
      integrable_mul_of_tsupport_subset hV
        (continuous_const.mul (contDiff_wirtinger hρ).2.continuous)
        (hasCompactSupport_wirtinger hc).2.mul_left
        (tsupport_mul_subset_right.trans ((tsupport_wirtinger_subset ρ).2.trans hρV))
        ((by fun_prop : Continuous fun z => conj m * z).continuousOn.mul
          (hl.continuousOn.mono inter_subset_left))
    have e3 (z : ℂ) : G z = (ρ z * (-dbar q α z * conj (β z) - I * conj m * z * q z) -
        2 * wirtingerBar ρ z * (conj m * z * l z)) -
          2 * conj m * (z * (ρ z * f z - wirtingerBar ρ z * l' z)) +
            2 * (ρ z * wirtingerBar P z + wirtingerBar ρ z * P z) := by
      rw [e1]
      ring
    simp only [e3]
    have j3 : Integrable fun z => ρ z * (-dbar q α z * conj (β z) - I * conj m * z * q z) -
        2 * wirtingerBar ρ z * (conj m * z * l z) := j1.sub j2
    have j4 : Integrable fun z => ρ z * (-dbar q α z * conj (β z) - I * conj m * z * q z) -
        2 * wirtingerBar ρ z * (conj m * z * l z) -
          2 * conj m * (z * (ρ z * f z - wirtingerBar ρ z * l' z)) := j3.sub (key.1.const_mul _)
    rw [integral_add j4 (kP.1.const_mul _), integral_sub j3 (key.1.const_mul _),
      integral_const_mul, integral_const_mul, key', kP.2, mul_zero, mul_zero, sub_zero, add_zero]
    rfl
  simp only [← hPn]
  rw [e2, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ?_ ((ae_restrict_iff' measurableSet_closedBall).2
    (ae_of_all _ fun z hz => ?_))
  · exact ContinuousOn.integrableOn_compact (isCompact_closedBall 0 s) (continuousOn_const.mul
      ((((contDiffOn_dbar hB hq hβ).2.continuousOn.mono hsB).norm.pow 2).add
        ((hPB.continuousOn.mono hsB).norm.pow 2)))
  · have hzB := hsB hz
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z).1
    have b1 : ‖ρ z * (P z * conj (del q β z / β z))‖ ≤ M / δ * (‖P z‖ * ‖del q β z‖) := by
      have h1 := hβδ z hz
      rw [norm_mul, norm_mul, RCLike.norm_conj, norm_div, div_mul_eq_mul_div, mul_div_assoc,
        mul_div_assoc]
      gcongr
      exact (hM z).1
    have b2 : ‖2 * wirtingerBar ρ z * (P z - conj m * z * h z)‖ ≤
        2 * M / (‖m‖ * K) * ‖P z‖ ^ 2 := by
      by_cases hzρ : z ∈ tsupport (fderiv ℝ ρ)
      · have hzK := hρK z hzρ
        have hz0 : 0 < ‖z‖ := hK.trans hzK
        have hm0 : 0 < ‖m‖ := norm_pos_iff.2 hm
        set v : ℂ := P z / (conj m * z) with hv
        have h1 : ‖v‖ = ‖P z‖ / (‖m‖ * ‖z‖) := by rw [hv, norm_div, norm_mul, RCLike.norm_conj]
        have h2 : ‖v‖ ≤ 1 / 4 := by
          rw [h1, div_le_iff₀ (by positivity), hPn]
          linarith [hP z hz hzK]
        have h3 := norm_log_one_add_sub_self_le (h2.trans_lt (by norm_num))
        have h4 : P z - conj m * z * h z = -(conj m * z * (log (1 + v) - v)) := by
          have h5 : conj m * z * v = P z := mul_div_cancel₀ _ (mul_ne_zero hm' (norm_pos_iff.1 hz0))
          simp only [hh, ← hv]
          linear_combination -h5
        have h6 : ‖log (1 + v) - v‖ ≤ ‖v‖ ^ 2 := by
          refine h3.trans ?_
          have h7 : (1 - ‖v‖)⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ (by linarith) two_pos]
            linarith
          nlinarith [sq_nonneg ‖v‖]
        rw [h4, norm_mul, norm_neg, norm_mul, norm_mul, norm_mul, RCLike.norm_conj,
          Complex.norm_ofNat]
        have h8 : ‖m‖ * ‖z‖ * ‖log (1 + v) - v‖ ≤ ‖P z‖ ^ 2 / (‖m‖ * K) :=
          calc ‖m‖ * ‖z‖ * ‖log (1 + v) - v‖ ≤ ‖m‖ * ‖z‖ * ‖v‖ ^ 2 := by gcongr
            _ = ‖P z‖ ^ 2 / (‖m‖ * ‖z‖) := by
              rw [h1]
              field_simp
            _ ≤ ‖P z‖ ^ 2 / (‖m‖ * K) := by gcongr
        calc _ ≤ 2 * M * (‖P z‖ ^ 2 / (‖m‖ * K)) := by
              gcongr
              exact (hM z).2.2
          _ = _ := by ring
      · rw [image_eq_zero_of_notMem_tsupport fun h => hzρ ((tsupport_wirtinger_subset ρ).2 h),
          mul_zero, zero_mul, norm_zero]
        positivity
    refine (norm_add_le _ _).trans ?_
    have h5 : ‖P z‖ * ‖del q β z‖ ≤ ‖del q β z‖ ^ 2 + ‖P z‖ ^ 2 := by
      nlinarith [sq_nonneg (‖P z‖ - ‖del q β z‖), sq_nonneg ‖P z‖, sq_nonneg ‖del q β z‖]
    have h6 : 2 * M / (‖m‖ * K) * ‖P z‖ ^ 2 ≤
        2 * M / (‖m‖ * K) * (‖del q β z‖ ^ 2 + ‖P z‖ ^ 2) := by
      gcongr
      exact le_add_of_nonneg_left (sq_nonneg _)
    rw [add_mul]
    exact add_le_add (b1.trans (mul_le_mul_of_nonneg_left h5 (by positivity))) (b2.trans h6)

end SeibergWitten.ZeroLine
