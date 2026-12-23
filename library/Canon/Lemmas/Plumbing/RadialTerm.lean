import Canon.Lemmas.Plumbing.GaussianSum
import Canon.Lemmas.Plumbing.VertexExpansion
import Canon.Lemmas.Plumbing.ZhatLattice

/-!
# The terms of the series of a plumbing on a radius

At `τ = 1/k + iy` the term of a vector of the lattice sum is its value at `1/k` times a Gaussian.

## Main statements

* `Plumbing.Graph.latticeTerm_eq_mul_gaussian`: the term.
-/

open Complex Matrix

namespace Plumbing.Graph

variable {s : ℕ} {Γ : Graph s}

/-- The product of the vertex coefficients is that of the half-sums of the expansions. -/
theorem prod_vertexCoeff_eq_halfCoeffProd (Γ : Graph s) (n : Fin s → ℤ) :
    ∏ v, (vertexCoeff (Γ.degree v) (n v) : ℂ) = halfCoeffProd (fun v => 2 - (Γ.degree v : ℤ)) n :=
  Finset.prod_congr rfl fun v _ => by
    rw [vertexCoeff_eq_half_expansionCoeff]
    push_cast
    rfl

/-- **The term of a vector on a radius** is its value at the root of unity times a Gaussian. -/
theorem latticeTerm_eq_mul_gaussian (h : Γ.IsNegativeDefinite) (k : ℕ) {y : ℝ} (hy : 0 < y)
    (n : Fin s → ℤ) :
    Γ.latticeTerm (1 / (k : ℂ) + y * I) n =
      (Real.exp (-(2 * Real.pi * y * ((-3 * (s : ℝ) - ∑ v, (Γ.weight v : ℝ)) / 4))) : ℝ) *
        (cexp (2 * Real.pi * I * (Γ.zhatExponent n : ℂ) / k) *
          halfCoeffProd (fun v => 2 - (Γ.degree v : ℤ)) n *
            cexp (-(((Real.sqrt (y / (2 * Real.pi))) ^ 2 * (Real.pi ^ 2 *
              ((fun v => (n v : ℝ)) ⬝ᵥ (-(Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)))⁻¹ *ᵥ
                fun v => (n v : ℝ))) : ℝ) : ℂ))) := by
  set c := (-3 * (s : ℝ) - ∑ v, (Γ.weight v : ℝ)) / 4
  set Q := (fun v => (n v : ℝ)) ⬝ᵥ (-(Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)))⁻¹ *ᵥ
    fun v => (n v : ℝ)
  have he : (Γ.zhatExponent n : ℂ) = ((c + Q / 4 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ratCast, zhatExponent_cast_real h]
  have hexp : cexp (2 * Real.pi * I * (Γ.zhatExponent n : ℂ) * (1 / (k : ℂ) + y * I)) =
      cexp (((-(2 * Real.pi * y * c) : ℝ) : ℂ)) *
        (cexp (2 * Real.pi * I * (Γ.zhatExponent n : ℂ) / k) *
          cexp (-(((Real.sqrt (y / (2 * Real.pi))) ^ 2 * (Real.pi ^ 2 * Q) : ℝ) : ℂ))) := by
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [← Complex.exp_add, ← Complex.exp_add, Real.sq_sqrt (by positivity), he]
    congr 1
    push_cast
    field_simp
    linear_combination (16 * c + 4 * Q) * y * I_sq
  rw [latticeTerm, prod_vertexCoeff_eq_halfCoeffProd, hexp, Complex.ofReal_exp]
  ring

end Plumbing.Graph
