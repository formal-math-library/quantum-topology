/-
The system of a model along a straight knot.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Kernel.Primitive
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The system of a model along a straight knot

The linearisation at a model knot solution is `∂_y + ∑ aⱼ ∂ⱼ + B` with constant skew symbols that
satisfy the Clifford relations and a symmetric term `B` of degree `-1` that does not depend on
`x⁰`.  Its angular operator `T`, defined by `R cᵀ L = ∂_R R + T` with the unit symbol `c` of the
radius, is symmetric.  At the edge `y = 0` off the knot a rotation makes `B` a pole `A / y` up to
`O(y ^ (ε - 1))`.

## Main definitions

* `KapustinWitten.KnotEstimate.System`: the data and what the estimates assume of them.
* `KapustinWitten.KnotEstimate.System.op`, `System.opAdj`: the system and its formal adjoint.
-/

open Set
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten.KnotEstimate

/-- The half space `y > 0` in the coordinates `(x¹, x², y)`. -/
def upperThree : Set (Fin 3 → ℝ) := {x | 0 < x 2}

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The symbols along the three directions and the term of order zero of the system of a model,
with the relations that the estimates use: the Clifford relations, the symmetries, the degree,
the bound by `y⁻¹`, the pole at the edge in a rotated frame, and the absence of homogeneous
solutions of degree in `[-3/2, -1/2]` that vanish at the edge. -/
structure System where
  /-- The symbols along `x⁰, x¹, x²`; that along `y` is the identity. -/
  symbol : Fin 3 → F →L[ℝ] F
  /-- The term of order zero, a function of `(x¹, x², y)`. -/
  zero : (Fin 3 → ℝ) → F →L[ℝ] F
  /-- The symbols are skew. -/
  skew : ∀ j p q, ⟪symbol j p, q⟫ = -⟪p, symbol j q⟫
  /-- The Clifford relations. -/
  clifford : ∀ i j p, symbol i (symbol j p) + symbol j (symbol i p) =
    if i = j then (-2 : ℝ) • p else 0
  /-- The term of order zero is smooth. -/
  contDiffOn_zero : ContDiffOn ℝ ∞ zero upperThree
  /-- It has degree `-1`. -/
  zero_smul : ∀ c : ℝ, 0 < c → ∀ x ∈ upperThree, zero (c • x) = c⁻¹ • zero x
  /-- It is symmetric. -/
  symm : ∀ x ∈ upperThree, ∀ p q, ⟪zero x p, q⟫ = ⟪p, zero x q⟫
  /-- It anticommutes with the symbol along the knot. -/
  anticomm : ∀ x ∈ upperThree, ∀ p, symbol 0 (zero x p) = -zero x (symbol 0 p)
  /-- Its product with the adjoint symbol of the radius is symmetric. -/
  radial : ∀ x ∈ upperThree, ∀ p q,
    ⟪x 2 • zero x p - x 0 • symbol 1 (zero x p) - x 1 • symbol 2 (zero x p), q⟫ =
      ⟪p, x 2 • zero x q - x 0 • symbol 1 (zero x q) - x 1 • symbol 2 (zero x q)⟫
  /-- It is bounded by a multiple of `y⁻¹`. -/
  bound : ∃ C, ∀ x ∈ upperThree, ‖zero x‖ ≤ C / x 2
  /-- Near a point of the edge a rotation that commutes with the symbols and does not depend on
  `y` makes it a pole up to a lower power, with its derivatives along the edge. -/
  edge : ∀ x₀ : Fin 3 → ℝ, x₀ 2 = 0 → 0 < x₀ 0 ^ 2 + x₀ 1 ^ 2 →
    ∃ (O : Set (Fin 3 → ℝ)) (A : F →L[ℝ] F) (Γ Δ : (Fin 3 → ℝ) → F →L[ℝ] F) (ε C : ℝ),
      IsOpen O ∧ x₀ ∈ O ∧ 0 < ε ∧
      (∀ p q, ⟪A p, q⟫ = ⟪p, A q⟫) ∧ (∀ p, ‖p‖ ≤ ‖A p‖) ∧
      (∀ j : Fin 2, ∀ p, A (symbol j.succ p) = -symbol j.succ (A p)) ∧
      ContDiffOn ℝ ∞ Γ O ∧ ContDiffOn ℝ ∞ Δ O ∧
      (∀ x ∈ O, (∀ p, Γ x (Δ x p) = p) ∧ (∀ p, Δ x (Γ x p) = p) ∧
        (∀ p q, ⟪Γ x p, q⟫ = ⟪p, Δ x q⟫) ∧
        (∀ j p, Γ x (symbol j p) = symbol j (Γ x p)) ∧ fderiv ℝ Γ x (Pi.single 2 1) = 0) ∧
      ∀ x ∈ O, 0 < x 2 → ‖Γ x ∘L zero x ∘L Δ x - (x 2)⁻¹ • A‖ ≤ C * x 2 ^ (ε - 1) ∧
        ∀ j : Fin 2, ‖fderiv ℝ (fun w => Γ w ∘L zero w ∘L Δ w - (w 2)⁻¹ • A) x
          (Pi.single j.castSucc 1)‖ ≤ C * x 2 ^ (ε - 1)
  /-- There are no homogeneous solutions of degree in `[-3/2, -1/2]` that vanish at the edge. -/
  noKernel : ∀ d ∈ Icc (-3 / 2 : ℝ) (-1 / 2), ∀ u : (Fin 3 → ℝ) → F,
    ContDiffOn ℝ ∞ u upperThree →
    (∀ c : ℝ, 0 < c → ∀ x ∈ upperThree, u (c • x) = c ^ d • u x) →
    (∀ x ∈ upperThree, fderiv ℝ u x (Pi.single 2 1) + symbol 1 (fderiv ℝ u x (Pi.single 0 1)) +
      symbol 2 (fderiv ℝ u x (Pi.single 1 1)) + zero x (u x) = 0) →
    (∃ δ > 0, ∃ C, ∀ x ∈ upperThree, x 0 ^ 2 + x 1 ^ 2 = 1 → x 2 < δ →
      ‖u x‖ ≤ C * Real.sqrt (x 2)) →
    ∀ x ∈ upperThree, u x = 0

variable {F}

/-- The system `∂_y + ∑ aⱼ ∂ⱼ + B` on functions of the four coordinates. -/
def System.op (S : System F) (u : Coord → F) (z : Coord) : F :=
  fderiv ℝ u z (Pi.single 3 1) + (∑ j : Fin 3, S.symbol j (fderiv ℝ u z (Pi.single j.castSucc 1))) +
    S.zero (Fin.tail z) (u z)

/-- The formal adjoint `-∂_y + ∑ aⱼ ∂ⱼ + B` of the system. -/
def System.opAdj (S : System F) (u : Coord → F) (z : Coord) : F :=
  -fderiv ℝ u z (Pi.single 3 1) +
    (∑ j : Fin 3, S.symbol j (fderiv ℝ u z (Pi.single j.castSucc 1))) +
    S.zero (Fin.tail z) (u z)

/-- The point over `(x¹, x², y)` lies in the half space where `y > 0`. -/
theorem tail_mem_upperThree {z : Coord} (hz : 0 < z 3) : Fin.tail z ∈ upperThree := hz

/-- The half space of three coordinates is open. -/
theorem isOpen_upperThree : IsOpen upperThree :=
  isOpen_lt continuous_const (continuous_apply 2)

end KapustinWitten.KnotEstimate

end
