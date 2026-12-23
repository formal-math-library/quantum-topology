/-
The derivative on the line as a differential operator of the trivial bundle.
-/
import Canon.Lemmas.Manifold.DifferentialOperator.Basic
import Canon.Lemmas.Manifold.DifferentialOperator.Trivial
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The derivative on the line

* `Manifold.lineDeriv 𝕜`: the derivative, as an operator on the smooth functions `ℝ → 𝕜`, and
  `Manifold.lineDeriv_smulFun`, its Leibniz rule.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {𝕜 : Type*} [RCLike 𝕜]

variable (𝕜) in
/-- The smooth `𝕜`-valued functions on the line, as sections of the trivial line bundle. -/
abbrev LineFun : Type _ := contMDiffSections 𝓘(ℝ, ℝ) 𝕜 𝕜 (Bundle.Trivial ℝ 𝕜)

/-- A smooth section of the trivial line bundle over the line is a smooth function. -/
theorem contDiff_lineFun (s : LineFun 𝕜) : ContDiff ℝ ∞ (s.1 : ℝ → 𝕜) :=
  contMDiff_iff_contDiff.1 (mem_contMDiffSections_trivial_iff.1 s.2)

variable (𝕜) in
/-- The derivative on smooth functions of a real variable, as an operator on sections of the
trivial line bundle. -/
def lineDeriv : LineFun 𝕜 →ₗ[𝕜] LineFun 𝕜 where
  toFun s := ⟨deriv (s.1 : ℝ → 𝕜), mem_contMDiffSections_trivial_iff.2
    ((contDiff_infty_iff_deriv.1 (contDiff_lineFun s)).2.contMDiff)⟩
  map_add' s t := Subtype.ext (funext fun x => deriv_add
    ((contDiff_lineFun s).differentiable (by simp) x)
    ((contDiff_lineFun t).differentiable (by simp) x))
  map_smul' c s := Subtype.ext (funext fun x => deriv_const_smul c
    ((contDiff_lineFun s).differentiable (by simp) x))

/-- The value of the derivative operator. -/
@[simp]
theorem lineDeriv_apply (s : LineFun 𝕜) (x : ℝ) :
    (lineDeriv 𝕜 s).1 x = deriv (s.1 : ℝ → 𝕜) x :=
  rfl

/-- The Leibniz rule of the derivative operator. -/
theorem lineDeriv_smulFun (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (s : LineFun 𝕜) (x : ℝ) :
    (lineDeriv 𝕜 (contMDiffSections.smulFun f s)).1 x =
      ((deriv (f : ℝ → ℝ) x : ℝ) : 𝕜) * s.1 x + (f x : 𝕜) * deriv (s.1 : ℝ → 𝕜) x := by
  have hf : DifferentiableAt ℝ f x :=
    (contMDiff_iff_contDiff.1 f.contMDiff).differentiable (by simp) x
  have hs := (contDiff_lineFun s).differentiable (by simp) x
  have h := (RCLike.ofRealCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt
  exact (h.mul hs.hasDerivAt).deriv

/-- The derivative is a differential operator of order at most one. -/
theorem isDifferentialOperator_lineDeriv : IsDifferentialOperator 1 (lineDeriv 𝕜) := by
  intro f
  refine isDifferentialOperator_zero_iff.2 fun h s x => ?_
  have key : ∀ t : LineFun 𝕜, (commutatorFun (lineDeriv 𝕜) f t).1 x =
      ((deriv (f : ℝ → ℝ) x : ℝ) : 𝕜) * t.1 x := by
    intro t
    change (lineDeriv 𝕜 (contMDiffSections.smulFun f t)).1 x -
      (f x : 𝕜) * deriv (t.1 : ℝ → 𝕜) x = _
    rw [lineDeriv_smulFun]
    ring
  rw [key, key]
  simp only [contMDiffSections.smulFun_apply, smul_eq_mul]
  ring

end Manifold
