/-
A square in the cube which is continuously differentiable and immersed but not smooth.
-/
import Canon.Lemmas.Analysis.MulAbs
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# A rough square in the cube

* `RibbonGraphB.roughPlaque`: the flat square of the plane of first coordinate `1 / 2` with its
  first coordinate moved by a multiple of `t |t|`, `t = x - 1 / 2`; it is `C¹`, immersed, injective
  and not smooth.
-/

open Set
open scoped ContDiff

noncomputable section

namespace RibbonGraphB

/-- The square `(1/2 + t |t| / 4, 1/4 + x/2, 1/4 + y/2)`, `t = x - 1/2`. -/
def roughPlaque (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + 1 / 4 * ((q.1 - 1 / 2) * |q.1 - 1 / 2|), 1 / 4 + 1 / 2 * q.1, 1 / 4 + 1 / 2 * q.2)

theorem contDiff_one_roughPlaque : ContDiff ℝ 1 roughPlaque :=
  (contDiff_const.add (contDiff_const.mul
    (Real.contDiff_one_mul_abs.comp (contDiff_fst.sub contDiff_const)))).prodMk
      ((contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
        (contDiff_const.add (contDiff_const.mul contDiff_snd)))

theorem fderiv_roughPlaque_snd (q u : ℝ × ℝ) :
    (fderiv ℝ roughPlaque q u).2 = (1 / 2 * u.1, 1 / 2 * u.2) := by
  have h : HasFDerivAt (fun q => (roughPlaque q).2)
      ((((1 : ℝ) / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (((1 : ℝ) / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    ((hasFDerivAt_fst.const_mul (1 / 2 : ℝ)).const_add (1 / 4 : ℝ)).prodMk
      ((hasFDerivAt_snd.const_mul (1 / 2 : ℝ)).const_add (1 / 4 : ℝ))
  have h2 := (contDiff_one_roughPlaque.differentiable one_ne_zero q).hasFDerivAt.snd.unique h
  simpa using DFunLike.congr_fun h2 u

theorem fderiv_roughPlaque_injective (q : ℝ × ℝ) :
    Function.Injective (fderiv ℝ roughPlaque q) := fun u u' e => by
  have e' := congrArg Prod.snd e
  simp only [fderiv_roughPlaque_snd, Prod.mk.injEq] at e'
  exact Prod.ext (by linarith [e'.1]) (by linarith [e'.2])

theorem roughPlaque_injective : Function.Injective roughPlaque := fun q q' e => by
  have e' := congrArg Prod.snd e
  simp only [roughPlaque, Prod.mk.injEq] at e'
  exact Prod.ext (by linarith [e'.1]) (by linarith [e'.2])

theorem roughPlaque_bounds {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ((0 < (roughPlaque (x, y)).1 ∧ (roughPlaque (x, y)).1 < 1) ∧
      (0 < (roughPlaque (x, y)).2.1 ∧ (roughPlaque (x, y)).2.1 < 1)) ∧
        (0 < (roughPlaque (x, y)).2.2 ∧ (roughPlaque (x, y)).2.2 < 1) := by
  have h1 : |((x - 1 / 2) * |x - 1 / 2|)| ≤ 1 / 4 := by
    have h : |x - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [abs_mul, abs_abs]
    linarith [mul_le_mul h h (abs_nonneg _) (by norm_num)]
  have h2 := abs_le.1 h1
  simp only [roughPlaque]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem not_contDiff_roughPlaque : ¬ ContDiff ℝ ∞ roughPlaque := fun h => by
  refine Real.not_contDiff_two_mul_abs ?_
  have h1 : ContDiff ℝ ∞ fun x : ℝ => 4 * ((roughPlaque (x + 1 / 2, 0)).1 - 1 / 2) :=
    contDiff_const.mul
      (((contDiff_fst.comp h).comp ((contDiff_id.add contDiff_const).prodMk contDiff_const)).sub
        contDiff_const)
  have h2 : ContDiff ℝ 2 fun x : ℝ => 4 * ((roughPlaque (x + 1 / 2, 0)).1 - 1 / 2) :=
    h1.of_le (WithTop.coe_le_coe.2 le_top)
  convert h2 using 1
  funext x
  simp [roughPlaque]

end RibbonGraphB
