/-
The state integral of the figure-eight triangulation with its longitude.
-/
import Canon.KnotResurgence.NeumannZagier
import Canon.Lemmas.AndersenKashaev.ComplexDilogarithm
import Canon.Lemmas.KnotResurgence.FigureEightLongitude
import Canon.Lemmas.StatementNotions.StateIntegral.GoldenIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The state integral of the longitude of the figure-eight knot

The gluing matrices of the figure-eight triangulation with the longitude in place of the meridian
have `det B = -2`, and at `b = 1` their state integral is a product of two integrals in one
variable.

## Main results

* `StatementNotions.StateIntegral.exists_datum_longitude`: the datum.
* `StatementNotions.StateIntegral.integral_longitude_one`: the value of the integral.
-/

open Complex MeasureTheory

open scoped Real

noncomputable section

namespace StatementNotions.StateIntegral

/-- The matrices of the longitude have a datum. -/
theorem exists_datum_longitude : ∃ D : NeumannZagierDatum (Fin 2),
    D.A = !![2, 2; 2, -2] ∧ D.B = !![1, 1; 1, -1] ∧ D.ν = ![2, 0] := by
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ 2 = w - 1 := ⟨⟨1 / 2, √3 / 2⟩, by
    apply Complex.ext <;> simp [sq]
    · nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    · ring⟩
  have h0 : w ≠ 0 := by rintro rfl; norm_num at hw
  have h1 : 1 - 1 / w = w := by
    field_simp
    linear_combination -hw
  have h3 : w ^ 3 = -1 := by linear_combination (w + 1) * hw
  refine ⟨{
    A := !![2, 2; 2, -2]
    B := !![1, 1; 1, -1]
    ν := ![2, 0]
    z := fun _ => w
    f := ![0, 0]
    f'' := ![1, 1]
    attached := TuraevViro.GluedTetrahedra.FigureEightQuads.attached_longitude
    z_ne := fun _ => ⟨h0, fun h => by rw [h] at hw; norm_num at hw⟩
    equation := fun i => ?_
    flattening := ?_ }, rfl, rfl, rfl⟩
  · fin_cases i <;> simp only [Fin.prod_univ_two, h1] <;> simp [zpow_ofNat]
    · linear_combination (w ^ 3 - 1) * h3
    · field_simp
  · funext i
    fin_cases i <;> simp

variable {D : NeumannZagierDatum (Fin 2)}

/-- The integrand of the state integral at `b = 1` is a product. -/
theorem integrand_longitude (hA : D.A = !![2, 2; 2, -2]) (hB : D.B = !![1, 1; 1, -1])
    (hν : D.ν = ![2, 0]) (z : Fin 2 → ℂ) :
    (let c : ℂ := I * (1 + 1⁻¹) / 2
      let w : Fin 2 → ℂ := (D.B.map (Int.cast : ℤ → ℂ))⁻¹.mulVec fun i => (D.ν i : ℂ)
      (∏ i, faddeevPhiC 1 (c - z i)) * exp (-π * I *
        (c ^ 2 * ∑ i, D.f i * w i - 2 * c * z ⬝ᵥ w + z ⬝ᵥ D.quadraticMatrix.mulVec z)) *
          exp (2 * π * ∑ i, (1 * (0 : Fin 2 → ℤ) i + 1⁻¹ * (0 : Fin 2 → ℤ) i) * z i)) =
      exp (π * I * (D.f 0 + D.f 1)) * ∏ i, goldenIntegrand (z i) := by
  have hB' : (D.B.map (Int.cast : ℤ → ℂ))⁻¹ = !![1 / 2, 1 / 2; 1 / 2, -1 / 2] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hB]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hQ : D.quadraticMatrix = !![2, 0; 0, 2] := by
    rw [NeumannZagierDatum.quadraticMatrix, hB', hA]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hw : (D.B.map (Int.cast : ℤ → ℂ))⁻¹.mulVec (fun i => (D.ν i : ℂ)) = ![1, 1] := by
    rw [hB', hν]
    funext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hc : I * (1 + (1 : ℂ)⁻¹) / 2 = I := by
    rw [inv_one]
    ring
  have hΦ (z : ℂ) : faddeevPhiC 1 z = faddeevPhi 1 z := by
    rw [← ofReal_one, AndersenKashaev.faddeevPhiC_ofReal one_pos]
  simp only [hw, hQ, hc, hΦ]
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, dotProduct, Matrix.mulVec, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply,
    Int.cast_zero, mul_zero, zero_mul, add_zero, exp_zero, mul_one, zero_add, goldenIntegrand]
  have h : exp (-π * I * (I ^ 2 * (D.f 0 + D.f 1) - 2 * I * (z 0 + z 1) +
      (z 0 * (2 * z 0) + z 1 * (2 * z 1)))) = exp (π * I * (D.f 0 + D.f 1)) *
        exp (-(2 * π * I * z 0 ^ 2) - 2 * π * z 0) *
          exp (-(2 * π * I * z 1 ^ 2) - 2 * π * z 1) := by
    rw [← exp_add, ← exp_add]
    congr 1
    linear_combination (-π * I * (D.f 0 + D.f 1) + 2 * π * (z 0 + z 1)) * I_sq
  rw [h]
  ring

/-- The value of the integral at `b = 1`, for any function with the values of the integrand. -/
theorem integral_longitude_one {F : (Fin 2 → ℂ) → ℂ} {s : ℂ}
    (hF : ∀ z, F z = exp (π * I * s) * ∏ i, goldenIntegrand (z i)) {η : Fin 2 → ℝ}
    (hη : ∀ i, 0 < η i ∧ η i < 1 / 2) :
    ∫ t : Fin 2 → ℝ, F (fun i => t i + η i * I) =
      exp (π * I * (s + 1 / 2)) * ((5 - √5) / 10 : ℝ) := by
  simp only [hF]
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod
    (fun i (t : ℝ) => goldenIntegrand (t + η i * I)), Fin.prod_univ_two,
    integral_goldenIntegrand (hη 0).1 (hη 0).2, ← integral_goldenIntegrand (hη 1).1 (hη 1).2,
    ← sq, integral_goldenIntegrand_sq (hη 1).1 (hη 1).2, mul_add, exp_add,
    show π * I * (1 / 2) = π / 2 * I by ring, exp_pi_div_two_mul_I]
  push_cast
  ring

end StatementNotions.StateIntegral

end
