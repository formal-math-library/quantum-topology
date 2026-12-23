/-
Linear differential operators of order one on functions on the plane.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Operators of order one on the plane

In coordinates the linearised equation of a holomorphic curve is an elliptic equation of order one
for functions on a part of the plane. Near the edges of the surface of a holomorphic disc it has
large coefficients, the walls. They force its solutions to be tangent to given directions at the
edges.

## Main definitions

* `SeibergWitten.DiscSurface.IsPlaneTest`: test functions.
* `SeibergWitten.DiscSurface.planeOperator`: operators of order one.
* `SeibergWitten.DiscSurface.planeAdjoint`: their adjoints.
* `SeibergWitten.DiscSurface.IsPlaneElliptic`: elliptic operators.
* `SeibergWitten.DiscSurface.IsWalled`: coefficients of walls.
-/

open Complex MeasureTheory Set
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.DiscSurface

section Operator

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- A smooth function on the plane with compact support in `U`. -/
structure IsPlaneTest (U : Set ℂ) (g : ℂ → E) : Prop where
  contDiff : ContDiff ℝ ∞ g
  hasCompactSupport : HasCompactSupport g
  tsupport_subset : tsupport g ⊆ U

/-- A linear differential operator of order one on functions on the plane. -/
def planeOperator (A B C : ℂ → E →L[ℝ] F) (g : ℂ → E) (z : ℂ) : F :=
  A z (fderiv ℝ g z 1) + B z (fderiv ℝ g z I) + C z (g z)

/-- The formal adjoint of `planeOperator`. -/
def planeAdjoint (A B C : ℂ → E →L[ℝ] F) (w : ℂ → F) (z : ℂ) : E :=
  (C z).adjoint (w z) - fderiv ℝ (fun x => (A x).adjoint (w x)) z 1 -
    fderiv ℝ (fun x => (B x).adjoint (w x)) z I

end Operator

/-- The operator of order one with the leading coefficients `A`, `B` is elliptic in `U`. -/
def IsPlaneElliptic (A B : ℂ → ℂ →L[ℝ] ℂ) (U : Set ℂ) : Prop :=
  ∀ z ∈ U, ∀ x y : ℝ, (x, y) ≠ 0 → Function.Injective (x • A z + y • B z)

/-- In the coordinate `z` on a part of a surface with the edges `re z = 0` and `re z = ℓ` the
operator `S` is bounded by `κ` between the edges, and has the coefficients `m`, `c` of walls behind
them. The directions `p` and `q` belong to the tangents of the edges. -/
structure IsWalled (K κ ℓ r : ℝ) (p q : ℂ) (U : Set ℂ) (B : Set ℝ) (m c : ℂ → ℝ)
    (S : ℂ → ℂ →L[ℝ] ℂ) : Prop where
  norm_left : ‖p‖ = 1
  norm_right : ‖q‖ = 1
  measurableSet : MeasurableSet B
  volume_le : volume B ≤ ENNReal.ofReal (K * r)
  contDiffOn_mass : ContDiffOn ℝ ∞ m U
  contDiffOn_shear : ContDiffOn ℝ ∞ c U
  continuousOn : ContinuousOn S U
  page (z : ℂ) (hz : z ∈ U) (h : z.re ∈ Icc 0 ℓ) : m z = 0 ∧ c z = 0 ∧ ‖S z‖ ≤ κ
  layer (z : ℂ) (hz : z ∈ U) (h : z.re ∈ B) : -(K / r) ≤ m z ∧ |c z| ≤ K / r ∧
    |fderiv ℝ m z I| ≤ κ * (K / r + |m z|) ∧ |fderiv ℝ c z I| ≤ κ * K / r
  mass (z : ℂ) (hz : z ∈ U) (h : z.re ∉ B) (h' : z.re ∉ Icc 0 ℓ) : r⁻¹ ≤ m z ∧ c z = 0 ∧
    |fderiv ℝ m z I| ≤ κ * m z ∧ fderiv ℝ c z I = 0
  left (z : ℂ) (hz : z ∈ U) (h : z.re < 0) (a : ℂ) :
    ‖S z a - (c z * (a - p * conj a) - m z * I * p * conj a)‖ ≤ K * ‖a‖
  right (z : ℂ) (hz : z ∈ U) (h : ℓ < z.re) (a : ℂ) :
    ‖S z a - (c z * (a - q * conj a) + m z * I * q * conj a)‖ ≤ K * ‖a‖

end SeibergWitten.DiscSurface
