/-
Rules of differentiation for partial derivatives in coordinates.
-/
import Canon.Lemmas.Riemannian.Coordinate.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Rules for `Riemannian.Coord.pd`

Sums, differences, products and compositions with a function of one variable, and a collapse of
sums against a Kronecker delta, for computations in index notation.
-/

open scoped ContDiff Topology

namespace Riemannian

namespace Coord

variable {n : ℕ} {y : Space n} {f h : Space n → ℝ}

/-- The partial derivative of a constant is zero. -/
theorem pd_const (i : Fin n) (c : ℝ) (y : Space n) : pd i (fun _ => c) y = 0 := by
  simp [pd]

/-- The partial derivative of a negation. -/
theorem pd_neg (i : Fin n) (f : Space n → ℝ) (y : Space n) :
    pd i (fun z => -f z) y = -pd i f y := by
  simp [pd, fderiv_fun_neg]

/-- The partial derivative of a sum of two functions. -/
theorem pd_add (hf : DifferentiableAt ℝ f y) (hh : DifferentiableAt ℝ h y) (i : Fin n) :
    pd i (fun z => f z + h z) y = pd i f y + pd i h y := by
  simp [pd, fderiv_fun_add hf hh]

/-- The partial derivative of a difference of two functions. -/
theorem pd_sub (hf : DifferentiableAt ℝ f y) (hh : DifferentiableAt ℝ h y) (i : Fin n) :
    pd i (fun z => f z - h z) y = pd i f y - pd i h y := by
  simp [pd, fderiv_fun_sub hf hh]

/-- The Leibniz rule for partial derivatives. -/
theorem pd_mul (hf : DifferentiableAt ℝ f y) (hh : DifferentiableAt ℝ h y) (i : Fin n) :
    pd i (fun z => f z * h z) y = pd i f y * h y + f y * pd i h y := by
  simp [pd, fderiv_fun_mul hf hh]
  ring

/-- The partial derivative of a constant multiple. -/
theorem pd_const_mul (hf : DifferentiableAt ℝ f y) (c : ℝ) (i : Fin n) :
    pd i (fun z => c * f z) y = c * pd i f y := by
  rw [pd_mul (differentiableAt_const c) hf, pd_const]
  ring

/-- The partial derivative of a finite sum. -/
theorem pd_sum {ι : Type*} (s : Finset ι) {F : ι → Space n → ℝ}
    (hF : ∀ a ∈ s, DifferentiableAt ℝ (F a) y) (i : Fin n) :
    pd i (fun z => ∑ a ∈ s, F a z) y = ∑ a ∈ s, pd i (F a) y := by
  simp [pd, fderiv_fun_sum hF]

/-- The chain rule for a function of one variable after a function on space. -/
theorem pd_comp {φ : ℝ → ℝ} (hf : DifferentiableAt ℝ f y) (hφ : DifferentiableAt ℝ φ (f y))
    (i : Fin n) : pd i (fun z => φ (f z)) y = deriv φ (f y) * pd i f y := by
  have := (hφ.hasDerivAt.comp_hasFDerivAt y hf.hasFDerivAt).fderiv
  show fderiv ℝ (φ ∘ f) y (vec i) = _
  rw [this]
  rfl

/-- A sum against the rows of a Kronecker delta picks one term. -/
theorem sum_mul_delta (a : Fin n) (F : Fin n → ℝ) :
    ∑ k, (if a = k then 1 else 0) * F k = F a := by
  simp

/-- A sum against the columns of a Kronecker delta picks one term. -/
theorem sum_delta_mul (a : Fin n) (F : Fin n → ℝ) :
    ∑ k, F k * (if k = a then 1 else 0) = F a := by
  simp

end Coord

end Riemannian
