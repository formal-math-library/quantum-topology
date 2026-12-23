/-
Ribbon diagrams whose cube can be pressed into every neighbourhood of them.
-/
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Compressible ribbon diagrams

The figure of a ribbon diagram with one coupon, or with two coupons joined by one ribbon, is
connected near its middle.  So the cube without a thin layer at its boundary can be pressed into
every neighbourhood of the figure, such that the straight ribbons in this layer go to the legs.

## Main definitions

* `RibbonDiagramB.IsCompressible`: the cube can be pressed into every neighbourhood of the figure.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A diffeomorphism, fixed outside a compact part of the open cube, presses the cube without a thin
layer into any given neighbourhood `V` of the figure of `E`, and carries the straight ribbons in the
layer onto the rest of the figure. -/
def IsCompressible {X Y : FreeMonoidalCategory (C × Bool)} (E : RibbonDiagramB C X Y) : Prop :=
  ∀ V : Set (ℝ × ℝ × ℝ), IsOpen V → (∀ z ∈ E.figure.1, z.1 ∈ V) →
    (∀ w ∈ E.figure.2, ∀ q, w.1 q ∈ V) → ∀ δ > (0 : ℝ), ∃ η ∈ Ioo 0 δ,
    ∃ k : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
      (∃ K, IsCompact K ∧ K ⊆ openCube ∧ ∀ x ∉ K, k x = x) ∧
      (∀ x, 0 < det3 (fderiv ℝ k x (1, 0, 0)) (fderiv ℝ k x (0, 1, 0)) (fderiv ℝ k x (0, 0, 1))) ∧
      (∀ p ∈ Icc η (1 - η) ×ˢ Icc η (1 - η) ×ˢ Icc η (1 - η), k p ∈ V) ∧
      (∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, z.1 ∈ Icc 0 1 →
        z.1 ∉ Ioo (2 * η) (1 - 2 * η) ×ˢ Ioo (2 * η) (1 - 2 * η) ×ˢ Ioo (2 * η) (1 - 2 * η) →
        ((k z.1, fderiv ℝ k z.1 z.2.1, fderiv ℝ k z.1 z.2.2.1, z.2.2.2) ∈ E.figure.1 ↔
          ∃ top, |z.1.2.2 - level top| ≤ 2 * η ∧
            z ∈ (boundary (if top then Y else X)).cylinder.1)) ∧
      ∀ w ∈ E.figure.2, ∀ q, w.1 q ∈
        k '' (Ioo (2 * η) (1 - 2 * η) ×ˢ Ioo (2 * η) (1 - 2 * η) ×ˢ Ioo (2 * η) (1 - 2 * η))

end RibbonDiagramB

end
