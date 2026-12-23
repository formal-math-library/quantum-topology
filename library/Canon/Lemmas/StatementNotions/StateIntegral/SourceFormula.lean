/-
The integrand of the state integral in logarithmic shapes.
-/
import Canon.StatementNotions.DescendantMatrix

/-!
# The integrand of the state integral in logarithmic shapes

At `ħ = 2πi b²` and at the logarithmic shapes `Z` the integrand of the state integral of gluing data
is a Gaussian factor times a quantum dilogarithm for each tetrahedron.

## Main results

* `NeumannZagierDatum.stateIntegrand_eq_exp_mul_prod`: the formula.
-/

noncomputable section

open Complex

open scoped Real

namespace NeumannZagierDatum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)

/-- **The integrand in logarithmic shapes.** For `ħ = 2πi b²` and `k = πi + ħ / 2` the quantum
dilogarithm of the shape `Z` is Faddeev's function at `(k - Z) / (2πb)`. -/
theorem stateIntegrand_eq_exp_mul_prod {b : ℂ} (hb : b ≠ 0) (u u' : ι → ℤ) (Z : ι → ℂ) {ħ k : ℂ}
    (hħ : ħ = 2 * π * I * b ^ 2) (hk : k = π * I + ħ / 2) {w : ι → ℂ}
    (hw : w = (D.B.map (Int.cast : ℤ → ℂ))⁻¹.mulVec fun i => (D.ν i : ℂ)) :
    D.stateIntegrand b u u' (fun i => Z i / (2 * π * b)) =
      exp (ħ⁻¹ * (k ^ 2 / 2 * (fun i => (D.f i : ℂ)) ⬝ᵥ w - k * Z ⬝ᵥ w +
        Z ⬝ᵥ D.quadraticMatrix.mulVec Z / 2)) *
      (∏ i, faddeevPhiC b ((k - Z i) / (2 * π * b))) *
        ∏ i, exp (Z i) ^ u i * exp (2 * π * I * Z i / ħ) ^ u' i := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hz : (fun i => Z i / (2 * π * b)) = (2 * π * b)⁻¹ • Z :=
    funext fun i => div_eq_inv_mul _ _
  have hc (i : ι) : I * (b + b⁻¹) / 2 - Z i / (2 * π * b) = (k - Z i) / (2 * π * b) := by
    rw [hk, hħ]
    field_simp
    ring
  have he : exp (2 * π * ∑ i, (b * u i + b⁻¹ * u' i) * (Z i / (2 * π * b))) =
      ∏ i, exp (Z i) ^ u i * exp (2 * π * I * Z i / ħ) ^ u' i := by
    rw [Finset.mul_sum, exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← exp_int_mul, ← exp_int_mul, ← exp_add, hħ]
    congr 1
    field_simp
  simp only [stateIntegrand, ← hw, hc, he]
  rw [mul_comm (∏ i, faddeevPhiC b _)]
  congr 3
  rw [hz, Matrix.mulVec_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  change _ * (_ * (fun i => (D.f i : ℂ)) ⬝ᵥ w - _ + _) = _
  generalize (fun i => (D.f i : ℂ)) ⬝ᵥ w = s₁
  generalize Z ⬝ᵥ w = s₂
  generalize Z ⬝ᵥ D.quadraticMatrix.mulVec Z = s₃
  rw [hk, hħ]
  field_simp
  rw [I_sq]
  ring

end NeumannZagierDatum
