/-
A square in space that is immersed inside but creased along two of its sides.
-/
import Canon.RibbonGraph.Boundary
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# A coupon creased along two sides

The square `(x, y) ↦ (1 / 2, 1 / 4 + σ x / 2, 1 / 3 + y / 3)`, with `σ x = 3 x² - 2 x³`, is smooth,
injective on the closed unit square, lies in the open cube and has injective derivative at the
interior points, while its derivative in `x` vanishes on the sides `x = 0` and `x = 1`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace RibbonGraphB

/-- The square that is creased along the sides `x = 0` and `x = 1`. -/
def creasedPlaque (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 4 + 1 / 2 * (3 * q.1 ^ 2 - 2 * q.1 ^ 3), 1 / 3 + 1 / 3 * q.2)

theorem contDiff_creasedPlaque : ContDiff ℝ ∞ creasedPlaque := by
  unfold creasedPlaque
  fun_prop

/-- The derivative of the creased square at `q`, applied to `v`. -/
theorem fderiv_creasedPlaque (q v : ℝ × ℝ) :
    fderiv ℝ creasedPlaque q v = (0, 3 * (q.1 * (1 - q.1)) * v.1, 1 / 3 * v.2) := by
  have hd : HasFDerivAt creasedPlaque (fderiv ℝ creasedPlaque q) (q + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (contDiff_creasedPlaque.differentiable (by simp) q).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => q + s • v) v 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
    simpa using h
  have h1 : HasDerivAt (fun s : ℝ => creasedPlaque (q + s • v))
      (fderiv ℝ creasedPlaque q v) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => q + s • v) (0 : ℝ) hd hline
  have hx : HasDerivAt (fun s : ℝ => (q + s • v).1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add q.1
  have hy : HasDerivAt (fun s : ℝ => (q + s • v).2) v.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add q.2
  refine h1.unique ((hasDerivAt_const _ _).prodMk (HasDerivAt.prodMk ?_ ?_))
  · refine ((((hx.pow 2).const_mul 3).sub ((hx.pow 3).const_mul 2)).const_mul
      (1 / 2 : ℝ)).const_add (1 / 4) |>.congr_deriv ?_
    simp
    ring
  · exact (hy.const_mul (1 / 3)).const_add (1 / 3)

theorem fderiv_creasedPlaque_injective {q : ℝ × ℝ} (hq : q.1 ∈ Ioo (0 : ℝ) 1) :
    Function.Injective (fderiv ℝ creasedPlaque q) := by
  refine (injective_iff_map_eq_zero (fderiv ℝ creasedPlaque q)).2 fun v hv => ?_
  rw [fderiv_creasedPlaque] at hv
  have h1 : 3 * (q.1 * (1 - q.1)) * v.1 = 0 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hv
  have h2 : (1 / 3 : ℝ) * v.2 = 0 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hv
  refine Prod.ext ((mul_eq_zero.1 h1).resolve_left ?_) (by simpa using h2)
  exact (mul_pos (by norm_num) (mul_pos hq.1 (sub_pos.2 hq.2))).ne'

/-- The derivative of the creased square vanishes on `(1, 0)` at the corner `(0, 0)`. -/
theorem fderiv_creasedPlaque_side : fderiv ℝ creasedPlaque (0, 0) (1, 0) = 0 := by
  simp [fderiv_creasedPlaque]

theorem creasedPlaque_injOn : InjOn creasedPlaque unitSquare := by
  rintro ⟨s, y⟩ ⟨hs, -⟩ ⟨s', y'⟩ ⟨hs', -⟩ h
  have h1 : (1 / 4 : ℝ) + 1 / 2 * (3 * s ^ 2 - 2 * s ^ 3) =
      1 / 4 + 1 / 2 * (3 * s' ^ 2 - 2 * s' ^ 3) := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) h
  have h2 : (1 / 3 : ℝ) + 1 / 3 * y = 1 / 3 + 1 / 3 * y' :=
    congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) h
  refine Prod.ext ?_ (by linarith : y = y')
  by_contra hne
  have h3 : 3 * (s + s') - 2 * (s ^ 2 + s * s' + s' ^ 2) = 0 := by
    refine (mul_eq_zero.1 (?_ : (s - s') * _ = 0)).resolve_left (sub_ne_zero.2 hne)
    linear_combination 2 * h1
  have hpos : 0 < (s - s') ^ 2 := pow_two_pos_of_ne_zero (sub_ne_zero.2 hne)
  nlinarith [mul_nonneg hs.1 (sub_nonneg.2 hs'.2), mul_nonneg hs'.1 (sub_nonneg.2 hs.2),
    mul_nonneg hs.1 (sub_nonneg.2 hs.2), mul_nonneg hs'.1 (sub_nonneg.2 hs'.2)]

theorem creasedPlaque_mem_openCube {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    creasedPlaque q ∈ openCube := by
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := hq
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [creasedPlaque]
  · norm_num
  all_goals
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h1),
      mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1),
      mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1)) h0]

end RibbonGraphB
