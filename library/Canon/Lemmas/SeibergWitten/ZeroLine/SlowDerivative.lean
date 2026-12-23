/-
The derivative of the slow part of a pair near a line of zeros.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.BaseTerms
import Canon.Lemmas.SeibergWitten.ZeroLine.SectionBounds
import Canon.Lemmas.SeibergWitten.ZeroLine.SharpEstimate

/-!
# The derivative of the slow part

Let `x`, `y` be pairs of functions with compact support on the plane, and `S (x, y)` the linearised
equations at a solution along a line of zeros. With a weight the derivative of `x` is bounded by
`S (x, y)`, by `y` in the size of `β`, and by `x` in the size of the weight and of the solution.

## Main result

* `SeibergWitten.ZeroLine.exists_integral_mul_norm_fderiv_sq_le`: the bound.
-/

open Complex MeasureTheory SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ : ℝ}

/-- Continuous functions that are zero off the supports of two functions are integrable. -/
theorem integrable_of_eq_zero {X V : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [Zero V] {u v : X → V}
    (hu : HasCompactSupport u) (hv : HasCompactSupport v) {f : X → ℝ} (hf : Continuous f)
    (h0 : ∀ p, p ∉ tsupport u → p ∉ tsupport v → f p = 0) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_support_subset_isCompact (IsCompact.union hu hv)
    fun p hp => by_contra fun h => hp (h0 p (fun hx => h (.inl hx)) fun hy => h (.inr hy)))

section Plane

variable {c : ℝ} {m : ℂ} {g : ℂ → ℝ} {x y : ℂ → EuclideanSpace ℂ (Fin 2)} {z : ℂ} {u : ℂ → ℂ}
  {d : ℂ → ℝ} {B : ℝ}

/-- The Wirtinger derivatives of a real function. -/
private theorem norm_wirtinger_ofReal_le (hd : DifferentiableAt ℝ d z) :
    ‖2 * wirtinger (fun w => (d w : ℂ)) z‖ ≤ 2 * ‖fderiv ℝ d z‖ ∧
      ‖2 * wirtingerBar (fun w => (d w : ℂ)) z‖ ≤ 2 * ‖fderiv ℝ d z‖ := by
  have h1 (v : ℂ) (hv : ‖v‖ = 1) : ‖fderiv ℝ (fun w => (d w : ℂ)) z v‖ ≤ ‖fderiv ℝ d z‖ := by
    have h2 : fderiv ℝ (fun w => (d w : ℂ)) z v = fderiv ℝ d z v :=
      DFunLike.congr_fun (ofRealCLM.hasFDerivAt.comp z hd.hasFDerivAt).fderiv v
    rw [h2, norm_real]
    exact ((fderiv ℝ d z).le_opNorm v).trans_eq (by rw [hv, mul_one])
  have h2 : ‖I * fderiv ℝ (fun w => (d w : ℂ)) z I‖ ≤ ‖fderiv ℝ d z‖ := by
    rw [norm_mul, norm_I, one_mul]
    exact h1 I norm_I
  rw [wirtinger, wirtingerBar, mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ two_ne_zero,
    two_mul]
  exact ⟨norm_sub_le_of_le (h1 1 norm_one) h2, norm_add_le_of_le (h1 1 norm_one) h2⟩

/-- The derivative of a function with a weight. -/
private theorem integral_mul_norm_fderiv_sq_le (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hd : ContDiff ℝ ∞ d) (hdB : ∀ z, ‖fderiv ℝ d z‖ ≤ B) :
    ∫ z, d z ^ 2 * ‖fderiv ℝ u z‖ ^ 2 ≤
        ∫ z, (4 * (d z ^ 2 * ‖2 * wirtinger u z‖ ^ 2) + 18 * (B ^ 2 * ‖u z‖ ^ 2)) ∧
      ∫ z, d z ^ 2 * ‖fderiv ℝ u z‖ ^ 2 ≤
        ∫ z, (4 * (d z ^ 2 * ‖2 * wirtingerBar u z‖ ^ 2) + 18 * (B ^ 2 * ‖u z‖ ^ 2)) := by
  have hf : ContDiff ℝ ∞ fun z => d z • u z := hd.smul hu
  have hfc : HasCompactSupport fun z => d z • u z := huc.smul_left (f := d)
  have hi1 := integrable_norm_sq (μ := volume) (hf.continuous_fderiv (by simp)) (hfc.fderiv ℝ)
  have hi2 := (integrable_norm_sq (μ := volume) hu.continuous huc).const_mul (B ^ 2)
  have hdz (z : ℂ) := hd.differentiable (by simp) z
  have huz (z : ℂ) := hu.differentiable (by simp) z
  have h1 (z : ℂ) : d z ^ 2 * ‖fderiv ℝ u z‖ ^ 2 ≤
      2 * ‖fderiv ℝ (fun z => d z • u z) z‖ ^ 2 + 2 * (B ^ 2 * ‖u z‖ ^ 2) := by
    have h2 := congrArg norm (eq_sub_of_add_eq (fderiv_fun_smul (hdz z) (huz z)).symm)
    have h3 := h2.trans_le (norm_sub_le _ _)
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply] at h3
    have h4 := h3.trans (add_le_add_right (mul_le_mul_of_nonneg_right (hdB z) (norm_nonneg _)) _)
    have h5 := (pow_le_pow_left₀ (by positivity) h4 2).trans add_sq_le
    rw [mul_pow, mul_pow, Real.norm_eq_abs, sq_abs] at h5
    linarith
  have h2 {v w : ℂ → ℂ} (hv : ∫ z, ‖fderiv ℝ (fun z => d z • u z) z‖ ^ 2 ≤ ∫ z, ‖2 * v z‖ ^ 2)
      (hvw : ∀ z, ∃ p, ‖2 * p‖ ≤ 2 * ‖fderiv ℝ d z‖ ∧ v z = p * u z + d z * w z)
      (hw : Continuous w) (hwc : HasCompactSupport w) :
      ∫ z, d z ^ 2 * ‖fderiv ℝ u z‖ ^ 2 ≤
        ∫ z, (4 * (d z ^ 2 * ‖2 * w z‖ ^ 2) + 18 * (B ^ 2 * ‖u z‖ ^ 2)) := by
    have hi3 : Integrable fun z => d z ^ 2 * ‖2 * w z‖ ^ 2 :=
      ((hd.continuous.pow 2).mul ((continuous_const.mul hw).norm.pow
        2)).integrable_of_hasCompactSupport (hwc.mono fun z hz hz' => hz (by simp [hz']))
    have h3 (z : ℂ) : ‖2 * v z‖ ^ 2 ≤ 2 * (d z ^ 2 * ‖2 * w z‖ ^ 2) + 8 * (B ^ 2 * ‖u z‖ ^ 2) := by
      obtain ⟨p, h4, h5⟩ := hvw z
      have h6 : ‖2 * v z‖ ≤ |d z| * ‖2 * w z‖ + 2 * (B * ‖u z‖) := by
        have h7 : 2 * v z = d z * (2 * w z) + 2 * p * u z := by
          rw [h5]
          ring
        rw [h7]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul _ (u z), norm_real, Real.norm_eq_abs, ← mul_assoc 2 B]
        gcongr
        exact h4.trans (mul_le_mul_of_nonneg_left (hdB z) zero_le_two)
      have h7 := (pow_le_pow_left₀ (norm_nonneg _) h6 2).trans add_sq_le
      rw [mul_pow, sq_abs] at h7
      linarith
    have h4 := integral_mono_of_nonneg (μ := volume) (.of_forall fun z => sq_nonneg ‖2 * v z‖)
      ((hi3.const_mul 2).fun_add (hi2.const_mul 8)) (.of_forall h3)
    have h5 := integral_mono_of_nonneg (μ := volume) (.of_forall fun z => by positivity)
      ((hi1.const_mul 2).fun_add (hi2.const_mul 2)) (.of_forall h1)
    rw [integral_add (hi3.const_mul 2) (hi2.const_mul 8), integral_const_mul,
      integral_const_mul] at h4
    rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul,
      integral_const_mul] at h5
    rw [integral_add (hi3.const_mul 4) (hi2.const_mul 18), integral_const_mul, integral_const_mul]
    linarith
  obtain ⟨h3, h4⟩ := contDiff_wirtinger hu
  obtain ⟨h5, h6⟩ := hasCompactSupport_wirtinger huc
  have h7 := integral_norm_fderiv_sq_le hf hfc
  have h8 (z : ℂ) := wirtinger_mul (ofRealCLM.differentiableAt.comp z (hdz z)) (huz z)
  have h9 (z : ℂ) := norm_wirtinger_ofReal_le (hdz z)
  exact ⟨h2 (h7.trans_eq (integral_norm_wirtinger_sq hf hfc).symm)
    (fun z => ⟨_, (h9 z).1, (h8 z).1⟩) h3.continuous h5,
      h2 h7 (fun z => ⟨_, (h9 z).2, (h8 z).2⟩) h4.continuous h6⟩

/-- The derivatives of the slow part in terms of the linearised equations. -/
theorem norm_wirtinger_sq_add_le (hκ : 0 ≤ κ) (hg : DifferentiableAt ℝ g z) {W : ℝ}
    (hα : ‖profileSection g z‖ ^ 2 ≤ W) (hgW : ‖fderiv ℝ g z‖ ^ 2 ≤ W) :
    ‖2 * wirtinger (fun w => x w 0) z‖ ^ 2 + ‖2 * wirtingerBar (fun w => x w 1) z‖ ^ 2 ≤
      (16 + 8 * κ) * (‖hessian κ m g x y z‖ ^ 2 + W * ‖x z‖ ^ 2 +
        ‖betaSection m g z‖ ^ 2 * ‖y z‖ ^ 2) := by
  obtain ⟨h1, h2, -, -⟩ := wirtinger_eq κ m g x y z
  set s := √(2 * κ) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 * κ := Real.sq_sqrt (by positivity)
  have hsI (a : ℂ) : ‖I * s * a‖ = s * ‖a‖ := by
    rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg hs0]
  have h3 : ‖2 * wirtinger (fun w => x w 0) z‖ ≤ ‖(hessian κ m g x y z).snd 0‖ +
      (s * (‖profileSection g z‖ * ‖x z 1‖) + s * (‖betaSection m g z‖ * ‖y z 1‖)) := by
    rw [h1, ← mul_add]
    refine (norm_sub_le _ _).trans ?_
    rw [hsI]
    gcongr
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_mul, norm_mul, norm_conj, norm_conj]
  have h4 : ‖2 * wirtingerBar (fun w => x w 1) z‖ ≤ ‖(hessian κ m g x y z).snd 1‖ +
      2 * ‖fderiv ℝ g z‖ * ‖x z 1‖ +
      (s * (‖profileSection g z‖ * ‖x z 0‖) + s * (‖betaSection m g z‖ * ‖y z 0‖)) := by
    rw [h2, ← mul_add]
    refine (norm_add₃_le).trans ?_
    rw [hsI, norm_mul _ (x z 1)]
    gcongr
    · exact (norm_wirtinger_ofReal_le hg).2
    · refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, norm_mul, norm_conj]
  have h5 (a b c : ℝ) : (a + (b + c)) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    linarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  have h6 (a b c d : ℝ) : (a + b + (c + d)) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
    linarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c), sq_nonneg (a - d),
      sq_nonneg (b - d), sq_nonneg (c - d)]
  have h7 := (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans (h5 _ _ _)
  have h8 := (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans (h6 _ _ _ _)
  simp only [mul_pow, hs2] at h7 h8
  have hW : 0 ≤ W := (sq_nonneg _).trans hα
  have h9 (i : Fin 2) := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hα (sq_nonneg ‖x z i‖)) hκ
  have h10 := mul_le_mul_of_nonneg_right hgW (sq_nonneg ‖x z 1‖)
  have h11 : 0 ≤ (13 + 8 * κ) * ‖(hessian κ m g x y z).snd 0‖ ^ 2 +
      (12 + 8 * κ) * ‖(hessian κ m g x y z).snd 1‖ ^ 2 +
      (16 + 8 * κ) * (‖(hessian κ m g x y z).fst 0‖ ^ 2 + ‖(hessian κ m g x y z).fst 1‖ ^ 2) +
      2 * κ * (W * ‖x z 1‖ ^ 2) + 16 * (W * ‖x z 0‖ ^ 2) +
      ‖betaSection m g z‖ ^ 2 * (16 * ‖y z 0‖ ^ 2 + (16 + 2 * κ) * ‖y z 1‖ ^ 2) := by
    positivity
  rw [norm_hessian_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two]
  linarith [h9 0, h9 1]

end Plane

/-- **The derivative of the slow part** with a weight. -/
theorem exists_integral_mul_norm_fderiv_sq_le (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧
    ∀ {c : ℝ} {m : ℂ} {g : ℂ → ℝ}, m ≠ 0 → IsPotential κ c m g →
      ∀ x y : ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ x → ContDiff ℝ ∞ y →
        HasCompactSupport x → HasCompactSupport y → ∀ (d : ℂ → ℝ) (B : ℝ), ContDiff ℝ ∞ d →
          (∀ z, ‖fderiv ℝ d z‖ ≤ B) → (∀ z, x z ≠ 0 ∨ y z ≠ 0 → |d z| ≤ B) →
            ∫ z, d z ^ 2 * ‖fderiv ℝ x z‖ ^ 2 ≤ C * ∫ z, (B ^ 2 * (‖hessian κ m g x y z‖ ^ 2 +
              ‖betaSection m g z‖ ^ 2 * ‖y z‖ ^ 2) +
                (B ^ 2 + d z ^ 2 * fieldSize c m z) * ‖x z‖ ^ 2) := by
  obtain ⟨K, hK, hb⟩ := exists_norm_sections_sq_le hκ
  refine ⟨4 * (16 + 8 * κ) * (1 + K) + 18, by positivity,
    fun {c m g} hm h x y hx hy hxc hyc d B hd hdB hB => ?_⟩
  have h1 := (integral_mul_norm_fderiv_sq_le (contDiff_apply hx 0) (hasCompactSupport_apply hxc 0)
    hd hdB).1
  have h2 := (integral_mul_norm_fderiv_sq_le (contDiff_apply hx 1) (hasCompactSupport_apply hxc 1)
    hd hdB).2
  have hi {f : ℂ → ℝ} := integrable_of_eq_zero (μ := volume) (f := f) hxc hyc
  have h0 {z : ℂ} (hz : z ∉ tsupport x) (i : Fin 2) : z ∉ tsupport fun w => x w i := fun h' =>
    hz (closure_mono (fun w (hw : x w i ≠ 0) (hw' : x w = 0) => hw (by rw [hw']; rfl)) h')
  have hx0 {z : ℂ} (hz : z ∉ tsupport x) : x z = 0 := image_eq_zero_of_notMem_tsupport hz
  have i1 (i : Fin 2) : Integrable fun z => d z ^ 2 * ‖fderiv ℝ (fun w => x w i) z‖ ^ 2 := by
    refine hi ((hd.continuous.pow 2).mul
      (((contDiff_apply hx i).continuous_fderiv (by simp)).norm.pow 2)) fun z hz _ => ?_
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) (h0 hz i)]
    simp
  have i2 : Integrable fun z => 4 * (d z ^ 2 * ‖2 * wirtinger (fun w => x w 0) z‖ ^ 2) +
      18 * (B ^ 2 * ‖x z 0‖ ^ 2) := by
    refine hi ((continuous_const.mul ((hd.continuous.pow 2).mul ((continuous_const.mul
      (contDiff_wirtinger (contDiff_apply hx 0)).1.continuous).norm.pow 2))).add
        (continuous_const.mul (continuous_const.mul ((contDiff_apply hx 0).continuous.norm.pow
          2)))) fun z hz _ => ?_
    rw [(wirtinger_of_notMem_tsupport (h0 hz 0)).1, hx0 hz]
    simp
  have i3 : Integrable fun z => 4 * (d z ^ 2 * ‖2 * wirtingerBar (fun w => x w 1) z‖ ^ 2) +
      18 * (B ^ 2 * ‖x z 1‖ ^ 2) := by
    refine hi ((continuous_const.mul ((hd.continuous.pow 2).mul ((continuous_const.mul
      (contDiff_wirtinger (contDiff_apply hx 1)).2.continuous).norm.pow 2))).add
        (continuous_const.mul (continuous_const.mul ((contDiff_apply hx 1).continuous.norm.pow
          2)))) fun z hz _ => ?_
    rw [(wirtinger_of_notMem_tsupport (h0 hz 1)).2, hx0 hz]
    simp
  have i4 : Integrable fun z => B ^ 2 * (‖hessian κ m g x y z‖ ^ 2 +
      ‖betaSection m g z‖ ^ 2 * ‖y z‖ ^ 2) + (B ^ 2 + d z ^ 2 * fieldSize c m z) * ‖x z‖ ^ 2 := by
    have hF : Continuous fun z => fieldSize c m z := by
      unfold fieldSize
      fun_prop
    refine hi ((continuous_const.mul (((contDiff_hessian h.contDiff hx hy).continuous.norm.pow
      2).add (((contDiff_sections h.contDiff).2.continuous.norm.pow 2).mul
        (hy.continuous.norm.pow 2)))).add ((continuous_const.add ((hd.continuous.pow 2).mul
          hF)).mul (hx.continuous.norm.pow 2))) fun z hz hz' => ?_
    rw [hessian_eq_zero hz hz', hx0 hz, image_eq_zero_of_notMem_tsupport hz']
    simp
  have h3 := integral_mono_of_nonneg (μ := volume) (f := fun z => d z ^ 2 * ‖fderiv ℝ x z‖ ^ 2)
    (.of_forall fun z => by positivity) ((i1 0).fun_add (i1 1)) (.of_forall fun z =>
      (mul_le_mul_of_nonneg_left (norm_fderiv_sq_le_add (hx.differentiable (by simp) z))
        (sq_nonneg (d z))).trans_eq (mul_add _ _ _))
  have h4 := integral_mono (i2.fun_add i3)
    (i4.const_mul (4 * (16 + 8 * κ) * (1 + K) + 18)) fun z => ?_
  · rw [integral_add i2 i3, integral_const_mul] at h4
    rw [integral_add (i1 0) (i1 1)] at h3
    exact h3.trans ((add_le_add h1 h2).trans h4)
  · obtain ⟨h5, -, h6⟩ := hb hm h z
    have h7 := mul_le_mul_of_nonneg_left (norm_wirtinger_sq_add_le (x := x) (y := y) (m := m) hκ.le
      (h.contDiff.differentiable (by simp) z) h5 h6) (sq_nonneg (d z))
    have hle {u : ℂ → EuclideanSpace ℂ (Fin 2)} (hu : ∀ w, u w ≠ 0 → |d w| ≤ B)
        (hz : z ∈ tsupport u) : d z ^ 2 ≤ B ^ 2 :=
      sq_le_sq.2 ((closure_minimal (t := {w | |d w| ≤ B}) hu
        (isClosed_le hd.continuous.abs continuous_const) hz).trans (le_abs_self B))
    have h8 : d z ^ 2 * (‖hessian κ m g x y z‖ ^ 2 + ‖betaSection m g z‖ ^ 2 * ‖y z‖ ^ 2) ≤
        B ^ 2 * (‖hessian κ m g x y z‖ ^ 2 + ‖betaSection m g z‖ ^ 2 * ‖y z‖ ^ 2) := by
      by_cases hz : z ∈ tsupport x ∨ z ∈ tsupport y
      · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact hz.elim (hle fun w hw => hB w (.inl hw)) (hle fun w hw => hB w (.inr hw))
      · rw [not_or] at hz
        rw [hessian_eq_zero hz.1 hz.2, image_eq_zero_of_notMem_tsupport hz.2]
        simp
    have hF : 0 ≤ fieldSize c m z := by
      unfold fieldSize
      positivity
    have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 4 * (16 + 8 * κ) by positivity)
    have h10 : 0 ≤ (4 * (16 + 8 * κ) * K + 18) * (B ^ 2 * (‖hessian κ m g x y z‖ ^ 2 +
        ‖betaSection m g z‖ ^ 2 * ‖y z‖ ^ 2)) + 4 * (16 + 8 * κ) * (1 + K) * (B ^ 2 * ‖x z‖ ^ 2) +
          (4 * (16 + 8 * κ) + 18) * (d z ^ 2 * fieldSize c m z * ‖x z‖ ^ 2) := by
      positivity
    have h11 : ‖x z‖ ^ 2 = ‖x z 0‖ ^ 2 + ‖x z 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h12 := congrArg (18 * B ^ 2 * ·) h11
    dsimp only at h12 ⊢
    linarith

end SeibergWitten.ZeroLine
