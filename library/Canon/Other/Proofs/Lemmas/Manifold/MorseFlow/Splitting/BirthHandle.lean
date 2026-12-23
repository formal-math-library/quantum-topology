import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthModel
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The two discs of a birth

For the signs `1`, `-1` of the coordinates `i`, `j` the zero level of the model with a birth
meets the planes of `u` and `i`, resp. `u` and `j`, in two ovals through the origin. Their
insides are discs on which the height is negative, resp. positive.

## Main definitions

* `BirthModel.ovalDisc σ i`: the disc of the sign `σ` in the plane of `u` and the coordinate `i`.

## Main results

* `BirthModel.height_ovalDisc`: the height on the disc;
* `BirthModel.fderiv_ovalDisc_injective`, `BirthModel.injOn_ovalDisc`: it is embedded.
-/

noncomputable section

open Real Set
open scoped ContDiff

namespace Canon.BirthModel

/-- The closed disc, unchanged, on a map of the plane with bounded image. -/
def squash (z : ℂ) : ℂ := smoothTransition (3 - ‖z‖ ^ 2) • z

/-- The width of the ovals over the first coordinate. -/
def ovalWidth (x : ℝ) : ℝ := √3 / 8 * (3 + x)

/-- The oval of the sign `σ` in the plane of `u` and the coordinate `i`, with its inside. -/
def ovalDisc (σ : ℝ) (i : Fin 3) (z : ℂ) : Space :=
  (σ * (√3 / 2) * (1 + (squash z).re)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
    ((squash z).im * √(ovalWidth (squash z).re)) • EuclideanSpace.single i (1 : ℝ)

variable {σ s s' : ℝ} {i j : Fin 3} {z : ℂ}

theorem contDiff_squash : ContDiff ℝ ∞ squash :=
  (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))).smul contDiff_id

theorem norm_squash_sq_le (z : ℂ) : ‖squash z‖ ^ 2 ≤ 3 := by
  rw [squash, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_nonneg (smoothTransition.nonneg _)]
  rcases le_or_gt 3 (‖z‖ ^ 2) with h | h
  · simp [smoothTransition.zero_of_nonpos (sub_nonpos.2 h)]
  · exact (mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (smoothTransition.nonneg _) (smoothTransition.le_one _))).trans h.le

theorem squash_eq_self (hz : ‖z‖ ^ 2 ≤ 2) : squash z = z := by
  rw [squash, smoothTransition.one_of_one_le (by linarith), one_smul]

theorem abs_re_squash_le (z : ℂ) : |(squash z).re| ≤ 2 :=
  (Complex.abs_re_le_norm _).trans (by nlinarith [norm_squash_sq_le z, norm_nonneg (squash z)])

theorem ovalWidth_pos {x : ℝ} (hx : |x| ≤ 2) : 0 < ovalWidth x :=
  mul_pos (by positivity) (by linarith [(abs_le.1 hx).1])

theorem ovalDisc_apply_zero (hi : i ≠ 0) :
    ovalDisc σ i z 0 = σ * (√3 / 2) * (1 + (squash z).re) := by
  simp [ovalDisc, hi.symm]

theorem ovalDisc_apply_self (hi : i ≠ 0) :
    ovalDisc σ i z i = (squash z).im * √(ovalWidth (squash z).re) := by
  simp [ovalDisc, hi]

theorem ovalDisc_apply_of_ne (hj : j ≠ 0) (hji : j ≠ i) : ovalDisc σ i z j = 0 := by
  simp [ovalDisc, hj, hji]

theorem contDiff_ovalDisc (σ : ℝ) (i : Fin 3) : ContDiff ℝ ∞ (ovalDisc σ i) := by
  have hre : ContDiff ℝ ∞ fun z => (squash z).re := Complex.reCLM.contDiff.comp contDiff_squash
  have him : ContDiff ℝ ∞ fun z => (squash z).im := Complex.imCLM.contDiff.comp contDiff_squash
  refine ((contDiff_const.mul (contDiff_const.add hre)).smul contDiff_const).add
    ((him.mul (ContDiff.sqrt ?_ fun z => (ovalWidth_pos (abs_re_squash_le z)).ne')).smul
      contDiff_const)
  exact contDiff_const.mul (contDiff_const.add hre)

theorem norm_ovalDisc_le (hσ : σ ^ 2 = 1) (i : Fin 3) (z : ℂ) : ‖ovalDisc σ i z‖ ≤ 8 := by
  refine (norm_add_le _ _).trans ?_
  have h3 : √3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hx := abs_le.1 (abs_re_squash_le z)
  have hy : |(squash z).im| ≤ 2 :=
    (Complex.abs_im_le_norm _).trans (by nlinarith [norm_squash_sq_le z, norm_nonneg (squash z)])
  have hw : √(ovalWidth (squash z).re) ≤ 2 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by unfold ovalWidth; nlinarith [Real.sqrt_nonneg 3]⟩
  have hs : |σ| = 1 := by rcases sq_eq_one_iff.1 hσ with h | h <;> simp [h]
  simp only [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_mul,
    abs_div, abs_two, hs, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : √3 / 2 * |1 + (squash z).re| ≤ 1 * 4 :=
    mul_le_mul (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) zero_le_one
  nlinarith [abs_nonneg (squash z).im, Real.sqrt_nonneg (ovalWidth (squash z).re)]

/-- The height of the model with a birth on the disc. -/
theorem height_ovalDisc (hσ : σ ^ 2 = 1) (h : i = 1 ∧ s = σ ∨ i = 2 ∧ s' = σ) (z : ℂ) :
    height s s' 0 (ovalDisc σ i z) =
      σ * ovalWidth (squash z).re * (‖squash z‖ ^ 2 - 1) := by
  have hc : coeff 0 (ovalDisc σ i z) = -1 := by
    rw [coeff, cutoff_eq_one (by nlinarith [norm_ovalDisc_le hσ i z, norm_nonneg (ovalDisc σ i z)])]
    ring
  have hw := Real.sq_sqrt (ovalWidth_pos (abs_re_squash_le z)).le
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hn : ‖squash z‖ ^ 2 = (squash z).re ^ 2 + (squash z).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [height, hc, hn, ne_eq, Fin.reduceEq, not_false_eq_true, ovalDisc_apply_zero,
      ovalDisc_apply_self, ovalDisc_apply_of_ne, zero_pow, mul_zero, mul_pow, hw,
      OfNat.ofNat_ne_zero]
    rcases sq_eq_one_iff.1 hσ with rfl | rfl <;> simp only [ovalWidth] <;>
      first
        | linear_combination ((1 + (squash z).re) ^ 3 / 24 * √3) * h3
        | linear_combination (-(1 + (squash z).re) ^ 3 / 24 * √3) * h3

/-- Near the closed disc the map has a smooth left inverse. -/
theorem exists_leftInverse_ovalDisc (hσ : σ ^ 2 = 1) (hi : i ≠ 0) (z : ℂ) :
    ∃ L : Space → ℂ, DifferentiableAt ℝ L (ovalDisc σ i z) ∧
      ∀ w : ℂ, ‖w‖ ^ 2 ≤ 2 → L (ovalDisc σ i w) = w := by
  refine ⟨fun p => ((2 * σ / √3 * p 0 - 1 : ℝ) : ℂ) +
    ((p i / √(ovalWidth (2 * σ / √3 * p 0 - 1)) : ℝ) : ℂ) * Complex.I, ?_, fun w hw => ?_⟩
  · have hx : 2 * σ / √3 * ovalDisc σ i z 0 - 1 = (squash z).re := by
      rw [ovalDisc_apply_zero hi]
      field_simp
      linear_combination (1 + (squash z).re) * hσ
    have hd : ∀ k, DifferentiableAt ℝ (fun p : Space => p k) (ovalDisc σ i z) := fun k =>
      (EuclideanSpace.proj k : Space →L[ℝ] ℝ).differentiableAt
    have hw : DifferentiableAt ℝ (fun p : Space => √(ovalWidth (2 * σ / √3 * p 0 - 1)))
        (ovalDisc σ i z) := by
      refine DifferentiableAt.sqrt ?_ (by rw [hx]; exact (ovalWidth_pos (abs_re_squash_le z)).ne')
      unfold ovalWidth; fun_prop
    have hq : DifferentiableAt ℝ (fun p : Space => p i / √(ovalWidth (2 * σ / √3 * p 0 - 1)))
        (ovalDisc σ i z) := by
      simp only [div_eq_mul_inv]
      refine (hd i).mul (hw.inv ?_)
      rw [hx]
      exact (Real.sqrt_pos.2 (ovalWidth_pos (abs_re_squash_le z))).ne'
    exact (Complex.ofRealCLM.differentiableAt.comp (ovalDisc σ i z)
      (((hd 0).const_mul _).sub_const 1)).add
      ((Complex.ofRealCLM.differentiableAt.comp (ovalDisc σ i z) hq).mul_const Complex.I)
  · have hx : 2 * σ / √3 * ovalDisc σ i w 0 - 1 = w.re := by
      rw [ovalDisc_apply_zero hi, squash_eq_self hw]
      field_simp
      linear_combination (1 + w.re) * hσ
    have hpos : 0 < √(ovalWidth w.re) := by
      refine Real.sqrt_pos.2 (ovalWidth_pos ?_)
      simpa [squash_eq_self hw] using abs_re_squash_le w
    simp only [hx]
    rw [ovalDisc_apply_self hi, squash_eq_self hw, mul_div_assoc, div_self hpos.ne', mul_one]
    exact Complex.re_add_im w

/-- The disc is immersed on the closed disc. -/
theorem fderiv_ovalDisc_injective (hσ : σ ^ 2 = 1) (hi : i ≠ 0) (hz : ‖z‖ ≤ 1) :
    Function.Injective (fderiv ℝ (ovalDisc σ i) z) := by
  obtain ⟨L, hL, hinv⟩ := exists_leftInverse_ovalDisc hσ hi z
  have hev : L ∘ ovalDisc σ i =ᶠ[nhds z] id :=
    (((continuous_norm.pow 2).tendsto z).eventually
      (eventually_le_nhds (show ‖z‖ ^ 2 < 2 by nlinarith [norm_nonneg z]))).mono hinv
  have h := fderiv_comp z hL ((contDiff_ovalDisc σ i).differentiable (by simp) z)
  rw [hev.fderiv_eq, fderiv_id] at h
  exact Function.LeftInverse.injective (g := fderiv ℝ L (ovalDisc σ i z)) fun v =>
    (DFunLike.congr_fun h v).symm

/-- The closed disc is mapped injectively. -/
theorem injOn_ovalDisc (hσ : σ ^ 2 = 1) (hi : i ≠ 0) :
    InjOn (ovalDisc σ i) (Metric.closedBall 0 1) := by
  intro a ha b hb hab
  rw [mem_closedBall_zero_iff] at ha hb
  obtain ⟨L, -, hinv⟩ := exists_leftInverse_ovalDisc hσ hi a
  rw [← hinv a (by nlinarith [norm_nonneg a]), hab, hinv b (by nlinarith [norm_nonneg b])]

end Canon.BirthModel
