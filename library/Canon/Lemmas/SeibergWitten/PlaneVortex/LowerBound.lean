/-
The linearised vortex equation is bounded below off its kernel.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Mode

/-!
# The linearised vortex equation is bounded below off its kernel

A pair of test functions is bounded by its image under the linearised equation and by its scalar
products with the zero modes, with one constant for all vortices of bounded energy. A vortex of
degree one has, up to complex multiples, one zero mode, the variation under translations.

## Main results

* `SeibergWitten.PlaneVortex.exists_le_linearised`: the bound for all vortices of bounded energy.
* `SeibergWitten.PlaneVortex.IsVortex.exists_le_linearised`: the bound in degree one.
-/

open Complex MeasureTheory StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ} {q α : ℂ → ℂ} {x : ℂ → EuclideanSpace ℂ (Fin 2)}

/-- The linearised equation keeps compact support. -/
theorem hasCompactSupport_linearised (hx : HasCompactSupport x) :
    HasCompactSupport (linearised κ q α x) := by
  refine .intro hx.isCompact fun z hz => ?_
  have h1 (i : Fin 2) : z ∉ tsupport fun w => x w i := fun h =>
    hz (closure_mono (fun w (hw : x w i ≠ 0) (h0 : x w = 0) => hw (by simp [h0])) h)
  simp [linearised, (wirtinger_of_notMem_tsupport (h1 0)).1,
    (dbar_of_notMem_tsupport (q := q) (h1 1)).2.1, image_eq_zero_of_notMem_tsupport hz]

/-- One component of the linearised equation bounds a derivative. -/
private theorem norm_sq_le {a b c d : ℂ} (hκ : 0 ≤ κ) (ha : ‖a‖ ≤ 1)
    (h : d = c + I * √(2 * κ) * a * b) : ‖c‖ ^ 2 ≤ 2 * ‖d‖ ^ 2 + 4 * κ * ‖b‖ ^ 2 := by
  have h1 : ‖I * √(2 * κ) * a * b‖ ^ 2 ≤ 2 * κ * ‖b‖ ^ 2 := by
    simp only [norm_mul, norm_I, one_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (mul_nonneg two_pos.le hκ)]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 2) (norm_nonneg a) ha)
      (mul_nonneg hκ (sq_nonneg ‖b‖))]
  have h2 : ‖c‖ ≤ ‖d‖ + ‖I * √(2 * κ) * a * b‖ := by
    rw [eq_sub_of_add_eq h.symm]
    exact norm_sub_le _ _
  nlinarith [norm_nonneg c, sq_nonneg (‖d‖ - ‖I * √(2 * κ) * a * b‖)]

/-- **The derivatives** of a pair of test functions are bounded by its values and its image under
the linearised equation. -/
private theorem integral_graph_le (h : IsVortex κ q α) (hκ : 0 ≤ κ) (hx : ContDiff ℝ ∞ x)
    (hc : HasCompactSupport x) :
    ∫ z, (‖x z‖ ^ 2 + ‖wirtinger (fun w => x w 0) z‖ ^ 2 +
        ‖wirtingerBar (fun w => x w 0) z‖ ^ 2 + ‖del q (fun w => x w 1) z‖ ^ 2 +
        ‖dbar q (fun w => x w 1) z‖ ^ 2) ≤
      (1 + 8 * κ) * (∫ z, ‖x z‖ ^ 2) + 4 * ∫ z, ‖linearised κ q α x z‖ ^ 2 := by
  have hq := h.contDiff_connection
  have hx0 := contDiff_apply hx 0
  have hx1 := contDiff_apply hx 1
  have hw := contDiff_wirtinger hx0
  have hd := contDiff_dbar hq hx1
  have hD := contDiff_linearised (κ := κ) hq h.contDiff_section hx
  have hs (i : Fin 2) {z : ℂ} (hz : z ∉ tsupport x) : z ∉ tsupport fun w => x w i := fun h =>
    hz (closure_mono (fun w (hw : x w i ≠ 0) (h0 : x w = 0) => hw (by simp [h0])) h)
  have hi (f : ℂ → ℝ) (hf : Continuous f) (h0 : ∀ z ∉ tsupport x, f z = 0) : Integrable f :=
    hf.integrable_of_hasCompactSupport (.intro hc.isCompact h0)
  have iW := hi (fun z => ‖wirtinger (fun w => x w 0) z‖ ^ 2) (hw.1.continuous.norm.pow 2)
    fun z hz => by simp [wirtinger_of_notMem_tsupport (hs 0 hz)]
  have iV := hi (fun z => ‖wirtingerBar (fun w => x w 0) z‖ ^ 2) (hw.2.continuous.norm.pow 2)
    fun z hz => by simp [wirtinger_of_notMem_tsupport (hs 0 hz)]
  have iD := hi (fun z => ‖del q (fun w => x w 1) z‖ ^ 2) (hd.2.continuous.norm.pow 2)
    fun z hz => by simp [dbar_of_notMem_tsupport (q := q) (hs 1 hz)]
  have iE := hi (fun z => ‖dbar q (fun w => x w 1) z‖ ^ 2 + 4 * (wirtinger q z).im * ‖x z 1‖ ^ 2)
    ((hd.1.continuous.norm.pow 2).add ((continuous_const.mul (continuous_im.comp
      (contDiff_wirtinger hq).1.continuous)).mul (hx1.continuous.norm.pow 2)))
        fun z hz => by simp [dbar_of_notMem_tsupport (q := q) (hs 1 hz)]
  have iX := (hi (fun z => ‖x z‖ ^ 2) (hx.continuous.norm.pow 2) fun z hz => by
    simp [image_eq_zero_of_notMem_tsupport hz]).const_mul (1 + 8 * κ)
  have iL := (hi (fun z => ‖linearised κ q α x z‖ ^ 2) (hD.continuous.norm.pow 2) fun z hz => by
    simp [linearised, wirtinger_of_notMem_tsupport (hs 0 hz),
      dbar_of_notMem_tsupport (q := q) (hs 1 hz),
      image_eq_zero_of_notMem_tsupport hz]).const_mul 4
  have i1 : Integrable fun z => ‖wirtingerBar (fun w => x w 0) z‖ ^ 2 -
    ‖wirtinger (fun w => x w 0) z‖ ^ 2 := iV.sub iW
  have i2 : Integrable fun z => ‖del q (fun w => x w 1) z‖ ^ 2 - (‖dbar q (fun w => x w 1) z‖ ^ 2 +
    4 * (wirtinger q z).im * ‖x z 1‖ ^ 2) := iD.sub iE
  have e1 : ∫ z, ‖wirtinger (fun w => x w 0) z‖ ^ 2 =
      ∫ z, ‖wirtingerBar (fun w => x w 0) z‖ ^ 2 := by
    simpa [del, dbar, wirtinger, mul_pow, integral_const_mul] using
      integral_norm_sq_del (q := 0) contDiff_const hx0 (hasCompactSupport_apply hc 0)
  have e2 := integral_norm_sq_del hq hx1 (hasCompactSupport_apply hc 1)
  calc _ ≤ ∫ z, ((1 + 8 * κ) * ‖x z‖ ^ 2 + 4 * ‖linearised κ q α x z‖ ^ 2 +
        (‖wirtingerBar (fun w => x w 0) z‖ ^ 2 - ‖wirtinger (fun w => x w 0) z‖ ^ 2) +
        (‖del q (fun w => x w 1) z‖ ^ 2 - (‖dbar q (fun w => x w 1) z‖ ^ 2 +
          4 * (wirtinger q z).im * ‖x z 1‖ ^ 2))) := by
        refine integral_mono (integrable_graph hq hx hc)
          (((iX.add iL).add i1).add i2) fun z => ?_
        have h1 := norm_sq_le hκ (a := conj (α z)) (b := x z 1)
          (c := 2 * wirtinger (fun w => x w 0) z) (d := linearised κ q α x z 0)
          (by simpa using h.norm_le_one z) (by simp [linearised])
        have h2 := norm_sq_le hκ (a := -α z) (b := x z 0) (c := dbar q (fun w => x w 1) z)
          (d := linearised κ q α x z 1) (by simpa using h.norm_le_one z)
          (by simp [linearised, sub_eq_add_neg])
        have h3 := h.curvature_eq z
        have h4 := EuclideanSpace.norm_sq_eq (x z)
        have h5 := EuclideanSpace.norm_sq_eq (linearised κ q α x z)
        rw [Fin.sum_univ_two] at h4 h5
        rw [norm_mul, mul_pow, Complex.norm_ofNat] at h1
        dsimp only
        rw [h4, h5]
        nlinarith [mul_nonneg hκ (mul_nonneg (sq_nonneg ‖α z‖) (sq_nonneg ‖x z 1‖)),
          mul_nonneg hκ (sq_nonneg ‖x z 1‖), mul_nonneg hκ (sq_nonneg ‖x z 0‖)]
    _ = _ := by
        rw [integral_add ((iX.fun_add iL).fun_add i1) i2, integral_sub iD iE, e2, sub_self,
          integral_add (iX.fun_add iL) i1, integral_sub iV iW, e1, sub_self, integral_add iX iL,
          integral_const_mul, integral_const_mul, add_zero, add_zero]

/-- **The linearised vortex equation is bounded below** off the zero modes, uniformly for all
vortices of bounded energy. -/
theorem exists_le_linearised (hκ : 0 < κ) (A : ℝ) : ∃ c, 0 < c ∧ ∀ {q α : ℂ → ℂ},
    IsVortex κ q α → ∫ z, (1 - ‖α z‖ ^ 2) ≤ A → ∀ {x : ℂ → EuclideanSpace ℂ (Fin 2)} {K : ℝ},
      ContDiff ℝ ∞ x → HasCompactSupport x → 0 ≤ K →
        (∀ e ∈ zeroModes κ q α, ‖∫ z, inner ℂ (e z) (x z)‖ ^ 2 ≤ K * ∫ z, ‖e z‖ ^ 2) →
          c * ∫ z, (‖x z‖ ^ 2 + ‖wirtinger (fun w => x w 0) z‖ ^ 2 +
              ‖wirtingerBar (fun w => x w 0) z‖ ^ 2 + ‖del q (fun w => x w 1) z‖ ^ 2 +
              ‖dbar q (fun w => x w 1) z‖ ^ 2) ≤
            (∫ z, ‖linearised κ q α x z‖ ^ 2) + K := by
  obtain ⟨C, hC, hle⟩ := exists_norm_testMap_le hκ A
  refine ⟨((1 + 8 * κ) * (2 * (C ^ 2 + 1)) + 4)⁻¹, by positivity,
    fun {q α} h hA {x K} hx hc hK he => ?_⟩
  have hq := h.contDiff_connection
  have hα := h.contDiff_section
  have hx2 : MemLp x 2 := hx.continuous.memLp_of_hasCompactSupport hc
  have hf2 : MemLp (linearised κ q α x) 2 := (contDiff_linearised hq hα hx).continuous
    |>.memLp_of_hasCompactSupport (hasCompactSupport_linearised hc)
  obtain ⟨v, w, hvw, hv, hw1, hw2⟩ := LinearMap.exists_add_eq_of_norm_le hC.le (hle h hA)
    (x := hx2.toLp x) (f := hf2.toLp _) fun y =>
      (inner_toLp hx2 (memLp_adjointLinearised hq hα y)).trans ((integral_inner_linearised hq hα hx
        y.contDiff (.inl hc)).symm.trans (inner_toLp hf2 (memLp_test y)).symm)
  -- the part in the kernel
  have hw : ‖w‖ ^ 2 ≤ K := by
    obtain ⟨e, heZ, hwe⟩ := exists_mem_zeroModes hq hα (Lp.memLp w) fun y hy hy' => by
      have h1 := inner_toLp (Lp.memLp w) (memLp_adjointLinearised (κ := κ) hq hα
        ⟨y, hy, hy', Set.subset_univ _⟩)
      rw [Lp.toLp_coeFn] at h1
      exact h1.symm.trans (hw1 _)
    have h1 : ∫ z, inner ℂ (e z) (x z) = (‖w‖ : ℂ) ^ 2 := by
      have h2 : inner ℂ w (hx2.toLp x) = (‖w‖ : ℂ) ^ 2 := by
        rw [← hvw, inner_add_right, hw2 w hw1, zero_add, inner_self_eq_norm_sq_to_K]
        rfl
      rw [← h2, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hwe, hx2.coeFn_toLp] with z h3 h4
      rw [h3, h4]
    have h2 : ∫ z, ‖e z‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [← norm_toLp_sq heZ.2.1]
      congr 2
      exact Lp.ext (heZ.2.1.coeFn_toLp.trans hwe.symm)
    have h3 := he e heZ
    rw [h1, h2, norm_pow, norm_real, norm_norm, sq (‖w‖ ^ 2)] at h3
    rcases (sq_nonneg ‖w‖).eq_or_lt with h4 | h4
    · rwa [← h4]
    · exact le_of_mul_le_mul_right h3 h4
  have h2 : ‖hx2.toLp x‖ ^ 2 ≤ 2 * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
    rw [← hvw]
    nlinarith [norm_add_le v w, norm_nonneg (v + w), sq_nonneg (‖v‖ - ‖w‖)]
  have h3 := integral_graph_le h hκ.le hx hc
  have h4 := pow_le_pow_left₀ (norm_nonneg v) hv 2
  rw [← norm_toLp_sq hx2, ← norm_toLp_sq hf2] at h3
  rw [← norm_toLp_sq hf2, inv_mul_le_iff₀ (by positivity)]
  have h5 : ‖hx2.toLp x‖ ^ 2 ≤ 2 * (C ^ 2 + 1) * (‖hf2.toLp _‖ ^ 2 + K) := by
    nlinarith [mul_nonneg (sq_nonneg C) hK, sq_nonneg ‖hf2.toLp _‖]
  linarith [mul_le_mul_of_nonneg_left h5 (show 0 ≤ 1 + 8 * κ by positivity)]

/-- **The linearised vortex equation is bounded below** off the variation under translations, for a
vortex of degree one. -/
theorem IsVortex.exists_le_linearised (h : IsVortex κ q α) (hκ : 0 < κ)
    (hd : ∫ z, κ * (1 - ‖α z‖ ^ 2) = 2 * Real.pi) :
    ∃ c, 0 < c ∧ ∀ x : ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ x → HasCompactSupport x →
      c * ∫ z, (‖x z‖ ^ 2 + ‖wirtinger (fun w => x w 0) z‖ ^ 2 +
          ‖wirtingerBar (fun w => x w 0) z‖ ^ 2 + ‖del q (fun w => x w 1) z‖ ^ 2 +
          ‖dbar q (fun w => x w 1) z‖ ^ 2) ≤
        (∫ z, ‖linearised κ q α x z‖ ^ 2) +
          ‖∫ z, inner ℂ (translationMode κ q α z) (x z)‖ ^ 2 := by
  obtain ⟨c, hc, hle⟩ := PlaneVortex.exists_le_linearised hκ (∫ z, (1 - ‖α z‖ ^ 2))
  have hN := h.integral_norm_sq_translationMode_pos hκ hd
  set N := ∫ z, ‖translationMode κ q α z‖ ^ 2
  refine ⟨c / (1 + N⁻¹), by positivity, fun x hx hxc => ?_⟩
  set S := ‖∫ z, inner ℂ (translationMode κ q α z) (x z)‖ ^ 2
  have hS : 0 ≤ S := by positivity
  have h1 := hle h le_rfl (K := S / N) hx hxc (by positivity) fun e he => by
    obtain ⟨a, ha⟩ := h.ae_eq_smul_translationMode hκ hd he.2.1 fun y hy hyc => by
      rw [← integral_inner_linearised h.contDiff_connection h.contDiff_section he.1 hy (.inr hyc)]
      simp [he.2.2]
    have h2 : ∫ z, inner ℂ (e z) (x z) =
        conj a * ∫ z, inner ℂ (translationMode κ q α z) (x z) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ha] with z hz
      rw [hz, inner_smul_left]
    have h3 : ∫ z, ‖e z‖ ^ 2 = ‖a‖ ^ 2 * N := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ha] with z hz
      rw [hz, norm_smul, mul_pow]
    rw [h2, h3, norm_mul, norm_conj, mul_pow, mul_left_comm, div_mul_cancel₀ _ hN.ne']
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine h1.trans ?_
  have h2 : 0 ≤ ∫ z, ‖linearised κ q α x z‖ ^ 2 := integral_nonneg fun z => by positivity
  have h3 : 0 ≤ N⁻¹ := by positivity
  rw [div_eq_mul_inv]
  nlinarith [mul_nonneg h2 h3]

end SeibergWitten.PlaneVortex
