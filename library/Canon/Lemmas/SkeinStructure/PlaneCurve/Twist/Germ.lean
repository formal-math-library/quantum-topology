/-
The series of a germ in `Q` and `A`, the twist on series and staircases.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Combinatorics.Young.ContentSum
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Series
import Canon.Lemmas.SkeinStructure.PlaneGerm.Weierstrass
import Canon.PlaneCurve.NestedHilbert

/-!
# Series of germs, the twist and staircases

The nested punctual Hilbert schemes of a germ give a series in `Q` with coefficients polynomials
in `A`.  The twist multiplies the Schur function of `μ`, of `m` cells, by the power
`m (m - 1) / 2 - c(μ)` of `Q`.  A staircase is a product of branches `x = y ^ N` tangent to the
axis, each deep against the degree of what precedes it.

## Main definitions

* `SkeinStructure.PlaneCurve.germSeries`, `SkeinStructure.PlaneCurve.xExpansion`.
* `SkeinStructure.PlaneCurve.twistSeries`.
* `SkeinStructure.PlaneCurve.IsStaircase`, `SkeinStructure.PlaneCurve.staircase`.
* `SkeinStructure.PlaneCurve.pairingSeries`.
-/

open Polynomial AlgebraicTopology
open SkeinStructure.PlaneGerm (xSeries)
open SymmetricFunction (schur)

noncomputable section

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve (convergentSeries nestedHilbertSpace)

/-- The Taylor series of an element of `ℂ{x}`. -/
def xExpansion : xSeries →+* PowerSeries ℂ where
  toFun a := PowerSeries.mk fun k => MvPowerSeries.coeff (Finsupp.single 0 k) a.1.1
  map_one' := PowerSeries.ext fun k => by
    classical
    simp [MvPowerSeries.coeff_one, PowerSeries.coeff_one, Finsupp.single_eq_zero]
  map_mul' a b := PowerSeries.ext fun k => by
    classical
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Subalgebra.coe_mul, Subalgebra.coe_mul,
      MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
    exact Finset.sum_congr rfl fun p _ => by simp
  map_zero' := PowerSeries.ext fun k => by simp
  map_add' a b := PowerSeries.ext fun k => by simp

/-- The series of a germ: the nested scheme of `l` and `l + m` points counts by `Q ^ l (-A) ^ m`. -/
def germSeries (f : convergentSeries) : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun l => ∑ᶠ m : ℕ,
    eulerCharacteristic (nestedHilbertSpace f l m) • (-Polynomial.X) ^ m

/-- The exponent of `Q` by which the twist multiplies the Schur function of `μ`. -/
def twistExponent (μ : YoungDiagram) : ℕ :=
  ((μ.cells.card.choose 2 : ℕ) - μ.contentSum).toNat

/-- The twist on series of symmetric functions. -/
def twistSeries (G : PowerSeries (MvPolynomial ℕ ℤ)) : PowerSeries (MvPolynomial ℕ ℤ) :=
  PowerSeries.mk fun l => ∑ᶠ μ : YoungDiagram,
    if twistExponent μ ≤ l then
      PowerSeries.coeff (l - twistExponent μ) (schurSeries μ G) • schur ℤ μ
    else 0

/-- The depths of a staircase beside a germ of degree `n` along the axis. -/
def IsStaircase : ℕ → List ℕ → Prop
  | _, [] => True
  | n, N :: t => 2 * n < N ∧ 1 < N ∧ IsStaircase (n + N) t

/-- The product of the branches `x = y ^ N`. -/
def staircase (Ns : List ℕ) : Polynomial (PowerSeries ℂ) :=
  (Ns.map fun N => Polynomial.X ^ N - Polynomial.C PowerSeries.X).prod

/-- The staircase over the other axis before one twist: the product of the branches
`y = x ^ (N - 1)`. -/
def crossedStaircase (Ns : List ℕ) : Polynomial (PowerSeries ℂ) :=
  (Ns.map fun N => Polynomial.X - Polynomial.C (PowerSeries.X ^ (N - 1))).prod

/-- The pairing of a Schur function with a staircase. -/
def pairingSeries (μ : YoungDiagram) (Ns : List ℕ) : PowerSeries (Polynomial ℤ) :=
  evalSeries (twistSeries (PowerSeries.C (schur ℤ μ) * symSeries (crossedStaircase Ns)))

end SkeinStructure.PlaneCurve

end
