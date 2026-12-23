/-
Bounds for the functions which begin the series across the node of a curve.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.NodalSeries
import Canon.TopologicalTheories.ConformalBlocks.MarkedCurve

/-!
# Bounded functions at a node

The series of functions across a node are built from functions with one principal part at a branch
and from nodal functions with one monomial at another point.  A curve has bounds for these when
they can be chosen with poles of bounded order elsewhere and values off discs of one radius which
grow geometrically in the order.  Curves with common bounds have common radii of convergence.

## Main definitions

* `FarTopology.ConformalBlocks.HasNodalBounds`: the bounds.
-/

noncomputable section

open BordismB
open scoped Manifold

namespace FarTopology.ConformalBlocks

/-- The curve has, outside discs of radius `ρ`, functions with one principal part at a branch and
nodal functions with one monomial at another point, with the bounds `n`, `M`, `R`. -/
structure HasNodalBounds {S : MarkedSurface} {m : ℕ} (c : PointedCurve S m) (p q : S.points)
    (ρ : ℝ) (n : ℕ) (M R : ℝ) : Prop where
  /-- The discs. -/
  radius : IsDiscRadius c.insertion ρ
  /-- One principal part at a branch. -/
  branch : ∀ (b : Bool) (k : ℕ), 1 ≤ k → ∃ f : markedFunctions c.insertion,
    (∀ b', ∀ j ≤ (0 : ℤ), (expansionHom c.insertion f (Sum.inl (cond b' q p))).coeff j =
      if b' = b ∧ j = -(k : ℤ) then 1 else 0) ∧
    (∀ i, i ≠ Sum.inl p → i ≠ Sum.inl q → ∀ j < -(n : ℤ),
      (expansionHom c.insertion f i).coeff j = 0) ∧
    ∀ y ∈ discExterior c.insertion ρ, ‖f.1 y‖ ≤ M * R ^ k
  /-- One monomial at another point. -/
  monomial : ∀ i, i ≠ Sum.inl p → i ≠ Sum.inl q → ∀ k : ℕ, n < k →
    ∃ f ∈ nodalFunctions c.insertion (Sum.inl p) (Sum.inl q),
      (∀ j < -(n : ℤ), (expansionHom c.insertion f i).coeff j = if j = -(k : ℤ) then 1 else 0) ∧
      (∀ i', i' ≠ i → i' ≠ Sum.inl p → i' ≠ Sum.inl q → ∀ j < -(n : ℤ),
        (expansionHom c.insertion f i').coeff j = 0) ∧
      ∀ y ∈ discExterior c.insertion ρ, ‖f.1 y‖ ≤ M * R ^ k

end FarTopology.ConformalBlocks

end
