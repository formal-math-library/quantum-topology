/-
Charts of the flat brane which open a cylinder to the whole space.
-/
import Canon.Lemmas.SkeinCount.FlatChart
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Charts of cylinders

A function `q` of the first two coordinates which is quadratic and not negative gives the cylinder
`q < 1`.  Scaling the first two coordinates by `(1 - q)^(-1/2)` is a chart of the flat brane which
identifies this cylinder with the model.

## Main definitions and results

* `SkeinsOnBranes.Flat.IsSquare`: such functions.
* `SkeinsOnBranes.Flat.IsSquare.isAdaptedChart`: the chart.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace SkeinsOnBranes.Flat

/-- The map scaling the first two coordinates by `c`. -/
def scaleTwo (c : ℝ) (x : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![c • x 0, c • x 1, x 2]

theorem scaleTwo_scaleTwo (a b : ℝ) (x : Fin 3 → ℂ) :
    scaleTwo a (scaleTwo b x) = scaleTwo (a * b) x := by
  funext k
  fin_cases k <;> simp [scaleTwo, mul_assoc]

theorem scaleTwo_one (x : Fin 3 → ℂ) : scaleTwo 1 x = x := by
  funext k
  fin_cases k <;> simp [scaleTwo]

theorem contDiffAt_scaleTwo {c : (Fin 3 → ℂ) → ℝ} {x : Fin 3 → ℂ} (hc : ContDiffAt ℝ ∞ c x) :
    ContDiffAt ℝ ∞ (fun y => scaleTwo (c y) y) x := by
  refine contDiffAt_pi.2 fun k => ?_
  fin_cases k
  · exact hc.smul (contDiff_apply ℝ ℂ (0 : Fin 3)).contDiffAt
  · exact hc.smul (contDiff_apply ℝ ℂ (1 : Fin 3)).contDiffAt
  · exact (contDiff_apply ℝ ℂ (2 : Fin 3)).contDiffAt

/-- The function `q` is smooth, not negative, quadratic in the first two coordinates and does not
depend on the third. -/
structure IsSquare (q : (Fin 3 → ℂ) → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ q
  nonneg : ∀ x, 0 ≤ q x
  scaleTwo : ∀ c x, q (scaleTwo c x) = c ^ 2 * q x
  add_single : ∀ x t, q (x + Pi.single 2 t) = q x

/-- The map which opens the cylinder. -/
def expand (q : (Fin 3 → ℂ) → ℝ) (x : Fin 3 → ℂ) : Fin 3 → ℂ :=
  scaleTwo (Real.sqrt (1 - q x))⁻¹ x

/-- The inverse map. -/
def contract (q : (Fin 3 → ℂ) → ℝ) (y : Fin 3 → ℂ) : Fin 3 → ℂ :=
  scaleTwo (Real.sqrt (1 + q y))⁻¹ y

namespace IsSquare

variable {q : (Fin 3 → ℂ) → ℝ} (hq : IsSquare q)

include hq

theorem contract_expand {x : Fin 3 → ℂ} (hx : q x < 1) : contract q (expand q x) = x := by
  have h : 0 < 1 - q x := sub_pos.2 hx
  rw [contract, expand, scaleTwo_scaleTwo, hq.scaleTwo, inv_pow, Real.sq_sqrt h.le,
    show 1 + (1 - q x)⁻¹ * q x = (1 - q x)⁻¹ by field_simp; ring,
    Real.sqrt_inv, inv_inv, mul_inv_cancel₀ (Real.sqrt_pos.2 h).ne', scaleTwo_one]

theorem contract_lt_one (y : Fin 3 → ℂ) : q (contract q y) < 1 := by
  have h : 0 < 1 + q y := by linarith [hq.nonneg y]
  rw [contract, hq.scaleTwo, inv_pow, Real.sq_sqrt h.le, inv_mul_eq_div, div_lt_iff₀ h]
  linarith

theorem expand_contract (y : Fin 3 → ℂ) : expand q (contract q y) = y := by
  have h : 0 < 1 + q y := by linarith [hq.nonneg y]
  rw [expand, contract, scaleTwo_scaleTwo, hq.scaleTwo, inv_pow, Real.sq_sqrt h.le,
    show 1 - (1 + q y)⁻¹ * q y = (1 + q y)⁻¹ by field_simp; ring,
    Real.sqrt_inv, inv_inv, mul_inv_cancel₀ (Real.sqrt_pos.2 h).ne', scaleTwo_one]

theorem apply_zero : q 0 = 0 := by
  have h : Flat.scaleTwo 0 (0 : Fin 3 → ℂ) = 0 := by
    funext k
    fin_cases k <;> simp [Flat.scaleTwo]
  simpa [h] using hq.scaleTwo 0 0

/-- At the origin the chart has the identity as derivative. -/
theorem hasFDerivAt_expand_zero :
    HasFDerivAt (expand q) (ContinuousLinearMap.id ℝ (Fin 3 → ℂ)) 0 := by
  have h0 := hq.apply_zero
  have h1 : HasFDerivAt q (0 : (Fin 3 → ℂ) →L[ℝ] ℝ) 0 := by
    have h := (hq.contDiff.differentiable (by simp) 0).hasFDerivAt
    rwa [IsLocalMin.fderiv_eq_zero (f := q) (a := 0)
      (Eventually.of_forall fun x => h0.le.trans (hq.nonneg x))] at h
  have h2 : HasFDerivAt (fun x : Fin 3 → ℂ => (Real.sqrt (1 - q x))⁻¹)
      (0 : (Fin 3 → ℂ) →L[ℝ] ℝ) 0 := by
    have hd : DifferentiableAt ℝ (fun r : ℝ => (Real.sqrt (1 - r))⁻¹) 0 :=
      (((differentiableAt_const _).sub differentiableAt_id).sqrt (by norm_num)).inv (by norm_num)
    exact ((h0.symm ▸ hd).hasDerivAt.comp_hasFDerivAt 0 h1).congr_fderiv (by simp)
  have h3 (k : Fin 3) : HasFDerivAt (fun x : Fin 3 → ℂ => (Real.sqrt (1 - q x))⁻¹ • x k)
      (ContinuousLinearMap.proj k) 0 :=
    (h2.smul (hasFDerivAt_apply k (0 : Fin 3 → ℂ))).congr_fderiv (by ext1 v; simp [h0])
  refine hasFDerivAt_pi'.2 fun k => ?_
  fin_cases k
  · exact (h3 0).congr_fderiv (by ext1 v; simp)
  · exact (h3 1).congr_fderiv (by ext1 v; simp)
  · exact (hasFDerivAt_apply (2 : Fin 3) (0 : Fin 3 → ℂ)).congr_fderiv (by ext1 v; simp)

/-- The scaling opens the cylinder to the whole space. -/
theorem isOpening : IsOpening {x | q x < 1} (expand q) (contract q) := by
  have hs {x : Fin 3 → ℂ} (hx : q x < 1) : Real.sqrt (1 - q x) ≠ 0 :=
    (Real.sqrt_pos.2 (sub_pos.2 hx)).ne'
  refine ⟨isOpen_lt hq.contDiff.continuous continuous_const, hq.apply_zero.trans_lt one_pos,
    fun x hx => contDiffAt_scaleTwo (((contDiffAt_const.sub hq.contDiff.contDiffAt).sqrt
      (sub_pos.2 hx).ne').inv (hs hx)),
    contDiff_iff_contDiffAt.2 fun y => ?_, hq.contract_lt_one, fun x hx => hq.contract_expand hx,
    hq.expand_contract, hq.hasFDerivAt_expand_zero, fun x hx => ?_, fun x hx => ?_,
    fun m _ => ⟨1, one_ne_zero, fun t => ?_⟩⟩
  · have h : 0 < 1 + q y := by linarith [hq.nonneg y]
    exact contDiffAt_scaleTwo (((contDiffAt_const.add hq.contDiff.contDiffAt).sqrt h.ne').inv
      (Real.sqrt_pos.2 h).ne')
  · simp [Fin.forall_fin_succ, expand, Flat.scaleTwo, hs hx]
  · simp [expand, Flat.scaleTwo, hs hx]
  · have h : q (real (m + t • field)) = q (real m) := by
      rw [← hq.add_single (real m) t]
      congr 1
      funext k
      fin_cases k <;> simp [real_apply, field]
    funext k
    rw [expand, h]
    fin_cases k <;> simp [expand, Flat.scaleTwo, real_apply, field, Complex.real_smul]

/-- The opening of the cylinder is an adapted chart of the flat brane. -/
theorem isAdaptedChart (s : ℝ) : brane.IsAdaptedChart s {x | q x < 1} (expand q) :=
  hq.isOpening.isAdaptedChart s

end IsSquare

end SkeinsOnBranes.Flat
