import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Data.Matrix.Basis

/-!
# A one-form with values in a Heisenberg algebra

Let `a`, `b` be elements of a Lie algebra whose bracket `c` commutes with `a`.  For the form
`Ω = a dx + (b + s x c) dy` on the plane, `dΩ = s c dx ∧ dy` and `½ [Ω ∧ Ω] = c dx ∧ dy`.

## Main results

* `StatementNotions.sum_fderiv_heisenbergForm`, `StatementNotions.lie_heisenbergForm`
-/

open scoped ContDiff

noncomputable section

namespace StatementNotions

variable {𝕜 L : Type*} [NontriviallyNormedField 𝕜]

/-- The forms `dx`, `dy` and `s x dy` on the plane. -/
def heisenbergForm (s : 𝕜) : Fin 3 → 𝕜 × 𝕜 → 𝕜 × 𝕜 →L[𝕜] 𝕜 :=
  ![fun _ => ContinuousLinearMap.fst 𝕜 𝕜 𝕜, fun _ => ContinuousLinearMap.snd 𝕜 𝕜 𝕜,
    (s • ContinuousLinearMap.fst 𝕜 𝕜 𝕜).smulRight (ContinuousLinearMap.snd 𝕜 𝕜 𝕜)]

/-- The forms `dx`, `dy` and `s x dy` are smooth. -/
theorem contDiff_heisenbergForm (s : 𝕜) (i : Fin 3) : ContDiff 𝕜 ∞ (heisenbergForm s i) := by
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact ContinuousLinearMap.contDiff _

section Module

variable [AddCommGroup L] [Module 𝕜 L]

/-- The form `a dx + (b + s x c) dy` in coordinates. -/
theorem sum_heisenbergForm (s : 𝕜) (a b c : L) (z u : 𝕜 × 𝕜) :
    ∑ i, heisenbergForm s i z u • ![a, b, c] i = u.1 • a + u.2 • (b + (s * z.1) • c) := by
  simp [heisenbergForm, Fin.sum_univ_three]
  module

/-- The derivative of the form `a dx + (b + s x c) dy`. -/
theorem sum_fderiv_heisenbergForm (s : 𝕜) (a b c : L) (z u v : 𝕜 × 𝕜) :
    ∑ i, (fderiv 𝕜 (heisenbergForm s i) z u v - fderiv 𝕜 (heisenbergForm s i) z v u) •
      ![a, b, c] i = (s * (u.1 * v.2 - v.1 * u.2)) • c := by
  have h : fderiv 𝕜 (heisenbergForm s 2) z =
      (s • ContinuousLinearMap.fst 𝕜 𝕜 𝕜).smulRight (ContinuousLinearMap.snd 𝕜 𝕜 𝕜) :=
    ContinuousLinearMap.fderiv _
  have h0 : fderiv 𝕜 (heisenbergForm s 0) z = 0 := fderiv_const_apply _
  have h1 : fderiv 𝕜 (heisenbergForm s 1) z = 0 := fderiv_const_apply _
  simp [Fin.sum_univ_three, h, h0, h1]
  module

end Module

variable [LieRing L] [LieAlgebra 𝕜 L]

/-- The bracket of the form `a dx + (b + s x c) dy`, for `[a, b] = c` and `[a, c] = 0`. -/
theorem lie_heisenbergForm {a b c : L} (hab : ⁅a, b⁆ = c) (hac : ⁅a, c⁆ = 0) (t : 𝕜)
    (u v : 𝕜 × 𝕜) :
    ⁅u.1 • a + u.2 • (b + t • c), v.1 • a + v.2 • (b + t • c)⁆ =
      (u.1 * v.2 - v.1 * u.2) • c := by
  obtain ⟨w, hw⟩ : ∃ w, w = b + t • c := ⟨_, rfl⟩
  have h : ⁅a, w⁆ = c := by simp [hw, hab, hac]
  have h' : ⁅w, a⁆ = -c := by rw [← lie_skew, h]
  simp only [← hw, add_lie, lie_add, smul_lie, lie_smul, lie_self, h, h']
  module

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The strictly upper triangular matrices with three rows have such elements `a`, `b`, `c`. -/
theorem exists_heisenberg (R : Type*) [Ring R] [Nontrivial R] :
    ∃ a b c : Matrix (Fin 3) (Fin 3) R, ⁅a, b⁆ = c ∧ ⁅a, c⁆ = 0 ∧ c ≠ 0 := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 2 1, Matrix.single 0 2 1, by simp [Ring.lie_def],
    by simp [Ring.lie_def], fun h => one_ne_zero (α := R) ?_⟩
  simpa using congrFun (congrFun h 0) 2

end StatementNotions

end
