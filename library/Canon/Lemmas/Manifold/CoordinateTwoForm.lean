import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Coordinate 2-forms on `𝕜ⁿ`

## Main definitions

* `Manifold.CoordinateForm.coordForm 𝕜 i j`: the 2-form `dxᵢ ∧ dxⱼ`.

## Main results

* `Manifold.CoordinateForm.plane_nondegenerate`, `plane_three_eq_zero`: facts on `𝕜²`.
* `Manifold.CoordinateForm.weighted_not_closed`: the form `(1 + x₂²) dx₀ ∧ dx₁ + dx₂ ∧ dx₃` is
  not closed.
-/

open scoped ContDiff

noncomputable section

namespace Manifold

namespace CoordinateForm

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {n : ℕ}

/-- The 2-form `dxᵢ ∧ dxⱼ` on `𝕜ⁿ`. -/
def coordForm (i j : Fin n) : (Fin n → 𝕜) [⋀^Fin 2]→L[𝕜] 𝕜 :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((ContinuousLinearMap.proj i).smulRight
      (ContinuousAlternatingMap.ofSubsingleton 𝕜 (Fin n → 𝕜) 𝕜 (0 : Fin 1)
        (ContinuousLinearMap.proj j)))

/-- The value of `dxᵢ ∧ dxⱼ` on two vectors. -/
theorem coordForm_apply (i j : Fin n) (v w : Fin n → 𝕜) :
    coordForm 𝕜 i j ![v, w] = v i * w j - w i * v j := by
  simp [coordForm, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
    Fin.removeNth_apply]
  ring

/-- On the plane a nonzero multiple of `dx₀ ∧ dx₁` pairs only `0` to zero with all vectors. -/
theorem plane_nondegenerate {c : 𝕜} (hc : c ≠ 0) (v : Fin 2 → 𝕜)
    (hv : ∀ w, (c • coordForm 𝕜 0 1) ![v, w] = 0) : v = 0 := by
  have h0 := hv ![0, 1]
  have h1 := hv ![1, 0]
  simp [coordForm_apply, hc] at h0 h1
  funext i; fin_cases i <;> simp [h0, h1]

/-- Three-forms on the plane vanish. -/
theorem plane_three_eq_zero (f : (Fin 2 → 𝕜) [⋀^Fin 3]→L[𝕜] 𝕜) : f = 0 := by
  ext v
  refine f.toAlternatingMap.map_linearDependent v fun h => ?_
  have := h.fintype_card_le_finrank
  simp at this

/-- The form `(1 + x₂²) dx₀ ∧ dx₁ + dx₂ ∧ dx₃` on `ℝ⁴`. -/
def weighted (x : Fin 4 → ℝ) : (Fin 4 → ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
  (1 + x 2 ^ 2) • coordForm ℝ 0 1 + coordForm ℝ 2 3

/-- The weighted form is smooth. -/
theorem weighted_contDiff : ContDiff ℝ ∞ weighted := by
  change ContDiff ℝ ∞ fun x : Fin 4 → ℝ => (1 + x 2 ^ 2) • coordForm ℝ 0 1 + coordForm ℝ 2 3
  exact ((contDiff_const.add ((contDiff_apply ℝ ℝ (2 : Fin 4)).pow 2)).smul contDiff_const).add
    contDiff_const

/-- The weighted form is nondegenerate at every point. -/
theorem weighted_nondegenerate (x v : Fin 4 → ℝ) (hv : ∀ w, weighted x ![v, w] = 0) : v = 0 := by
  have hx : (1 + x 2 ^ 2 : ℝ) ≠ 0 := by positivity
  have h0 := hv ![0, 1, 0, 0]
  have h1 := hv ![1, 0, 0, 0]
  have h2 := hv ![0, 0, 0, 1]
  have h3 := hv ![0, 0, 1, 0]
  simp [weighted, coordForm_apply, hx] at h0 h1 h2 h3
  funext i
  fin_cases i <;> simp [h0, h1, h2, h3]

/-- The exterior derivative of the weighted form does not vanish at `(0, 0, 1, 0)`. -/
theorem weighted_not_closed : extDeriv weighted ![0, 0, 1, 0] ≠ 0 := by
  intro h
  have h3 := congrArg (fun f : (Fin 4 → ℝ) [⋀^Fin 3]→L[ℝ] ℝ =>
    f ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0]]) h
  have hd : DifferentiableAt ℝ weighted ![0, 0, 1, 0] :=
    (weighted_contDiff.differentiable (by simp)).differentiableAt
  have key : ∀ a b u : Fin 4 → ℝ,
      fderiv ℝ (fun y => weighted y ![a, b]) ![0, 0, 1, 0] u =
        (a 0 * b 1 - b 0 * a 1) * (2 * u 2) := fun a b u => by
    have he : (fun y => weighted y ![a, b]) = fun y : Fin 4 → ℝ =>
        (1 + y 2 ^ 2) * (a 0 * b 1 - b 0 * a 1) + (a 2 * b 3 - b 2 * a 3) :=
      funext fun y => by simp [weighted, coordForm_apply]
    rw [he, (((((hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) ![0, 0, 1, 0]).pow 2).const_add
      1).mul_const (a 0 * b 1 - b 0 * a 1)).add_const _).fderiv]
    simp
  rw [extDeriv_apply hd, Fin.sum_univ_three] at h3
  have e0 : Fin.removeNth (0 : Fin 3) ![(![0, 0, 1, 0] : Fin 4 → ℝ), ![1, 0, 0, 0],
      ![0, 1, 0, 0]] = ![![1, 0, 0, 0], ![0, 1, 0, 0]] := by
    funext i; fin_cases i <;> rfl
  have e1 : Fin.removeNth (1 : Fin 3) ![(![0, 0, 1, 0] : Fin 4 → ℝ), ![1, 0, 0, 0],
      ![0, 1, 0, 0]] = ![![0, 0, 1, 0], ![0, 1, 0, 0]] := by
    funext i; fin_cases i <;> rfl
  have e2 : Fin.removeNth (2 : Fin 3) ![(![0, 0, 1, 0] : Fin 4 → ℝ), ![1, 0, 0, 0],
      ![0, 1, 0, 0]] = ![![0, 0, 1, 0], ![1, 0, 0, 0]] := by
    funext i; fin_cases i <;> rfl
  rw [e0, e1, e2, key, key, key] at h3
  simp at h3

end CoordinateForm

end Manifold

end
