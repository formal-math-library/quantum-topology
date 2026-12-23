import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The quadratic equation of the saddle of the quantum Racah sum

With `Zᵢ = exp (2 π i aᵢ)` the equation `∏ sin π (κ - w) + ∏ sin π (w - τ) = 0` becomes quadratic
in `v = exp (2 π i w) / ∏ Z`; its discriminant is sixteen times the Gram determinant, and at a root
each ratio of sines over an edge is the point `exp (i θ)` of the exterior dihedral angle.
-/

namespace QuantumGroup.SixJAsymptotic

variable {K : Type*} [Field K]

/-- The leading coefficient of the quadratic. -/
def markSum (Z : Fin 6 → K) : K :=
  Z 0 * Z 1 * Z 3 * Z 4 + Z 0 * Z 2 * Z 3 * Z 5 + Z 1 * Z 2 * Z 4 * Z 5 + 1 -
    (Z 0 * Z 1 * Z 2 + Z 0 * Z 4 * Z 5 + Z 3 * Z 1 * Z 5 + Z 3 * Z 4 * Z 2)

/-- The middle coefficient of the quadratic. -/
def markPairs (Z : Fin 6 → K) : K :=
  (Z 0 - (Z 0)⁻¹) * (Z 3 - (Z 3)⁻¹) + (Z 1 - (Z 1)⁻¹) * (Z 4 - (Z 4)⁻¹) +
    (Z 2 - (Z 2)⁻¹) * (Z 5 - (Z 5)⁻¹)

/-- The quadratic. -/
def markQuad (Z : Fin 6 → K) (v : K) : K :=
  markSum Z * v ^ 2 - markPairs Z * v + markSum Z⁻¹

/-- The Gram determinant as a polynomial in the six inner products. -/
def gramPoly (c : Fin 6 → K) : K :=
  1 - (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 + c 4 ^ 2 + c 5 ^ 2) +
    (c 0 ^ 2 * c 3 ^ 2 + c 1 ^ 2 * c 4 ^ 2 + c 2 ^ 2 * c 5 ^ 2) +
    2 * (c 0 * c 1 * c 2 + c 0 * c 4 * c 5 + c 3 * c 1 * c 5 + c 3 * c 4 * c 2) -
    2 * (c 0 * c 3 * c 1 * c 4 + c 0 * c 3 * c 2 * c 5 + c 1 * c 4 * c 2 * c 5)

/-- The cofactor of the Gram matrix at the vertices opposite to the edge `0`. -/
def oppCofactor (c : Fin 6 → K) : K :=
  c 2 * c 4 + c 1 * c 5 - c 3 - c 0 * c 1 * c 4 - c 0 * c 2 * c 5 + c 0 ^ 2 * c 3

/-- The discriminant. -/
theorem markPairs_sq_sub [NeZero (2 : K)] {Z : Fin 6 → K} (hZ : ∀ i, Z i ≠ 0) :
    markPairs Z ^ 2 - 4 * markSum Z * markSum Z⁻¹ =
      16 * gramPoly fun i => (Z i + (Z i)⁻¹) / 2 := by
  have h0 := hZ 0; have h1 := hZ 1; have h2 := hZ 2
  have h3 := hZ 3; have h4 := hZ 4; have h5 := hZ 5
  have := NeZero.ne (2 : K)
  simp only [markPairs, markSum, gramPoly, Pi.inv_apply]
  field_simp
  ring

/-- The difference of the two products is a multiple of the quadratic. -/
theorem prod_sub_prod {Z : Fin 6 → K} (hZ : ∀ i, Z i ≠ 0) (v : K) :
    let u := Z 0 * Z 1 * Z 2 * Z 3 * Z 4 * Z 5 * v
    (1 - u * (Z 0 * Z 1 * Z 2)⁻¹) * (1 - u * (Z 0 * Z 4 * Z 5)⁻¹) *
          (1 - u * (Z 3 * Z 1 * Z 5)⁻¹) * (1 - u * (Z 3 * Z 4 * Z 2)⁻¹) -
        (1 - u * (Z 0 * Z 1 * Z 3 * Z 4)⁻¹) * (1 - u * (Z 0 * Z 2 * Z 3 * Z 5)⁻¹) *
          (1 - u * (Z 1 * Z 2 * Z 4 * Z 5)⁻¹) * (1 - u) =
      u * markQuad Z v := by
  have h0 := hZ 0; have h1 := hZ 1; have h2 := hZ 2
  have h3 := hZ 3; have h4 := hZ 4; have h5 := hZ 5
  simp only [markQuad, markPairs, markSum, Pi.inv_apply]
  field_simp
  ring

/-- At a root the ratio of sines over the edge `0` is given by the cofactors. -/
theorem edge_ratio [NeZero (2 : K)] {Z : Fin 6 → K} (hZ : ∀ i, Z i ≠ 0) {v : K}
    (hv : markQuad Z v = 0) :
    let u := Z 0 * Z 1 * Z 2 * Z 3 * Z 4 * Z 5 * v
    Z 0 ^ 2 / 4 * (1 - Z 5 / (Z 0 * Z 4)) * (1 - Z 2 / (Z 0 * Z 1)) * (1 - Z 1 / (Z 0 * Z 2)) *
        (1 - Z 4 / (Z 0 * Z 5)) / Z 3 *
        ((1 - u * (Z 0 * Z 1 * Z 2)⁻¹) * (1 - u * (Z 0 * Z 4 * Z 5)⁻¹)) =
      (oppCofactor (fun i => (Z i + (Z i)⁻¹) / 2) +
          (2 * markSum Z * v - markPairs Z) / 4 * ((Z 0 - (Z 0)⁻¹) / 2)) *
        ((1 - u * (Z 0 * Z 1 * Z 3 * Z 4)⁻¹) * (1 - u * (Z 0 * Z 2 * Z 3 * Z 5)⁻¹)) := by
  intro u
  have h0 := hZ 0; have h1 := hZ 1; have h2 := hZ 2
  have h3 := hZ 3; have h4 := hZ 4; have h5 := hZ 5
  have h22 := NeZero.ne (2 : K)
  have h4' : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero h22 h22
  suffices h : _ - _ = ((Z 0 * (Z 1 * Z 4 + Z 2 * Z 5) - Z 1 * Z 5 - Z 2 * Z 4) / 4 -
      (Z 0 - (Z 0)⁻¹) / 4 * (Z 1 * Z 2 * Z 4 * Z 5) * v) * markQuad Z v by
    rw [hv, mul_zero, sub_eq_zero] at h
    exact h
  simp only [u, markQuad, markPairs, markSum, oppCofactor, Pi.inv_apply]
  field_simp
  ring

end QuantumGroup.SixJAsymptotic
