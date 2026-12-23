import Canon.Lemmas.RibbonDiagram.CouponProduct
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lyubashenko.RenormalizedInvariant

/-!
# Products over the coupons of a presented graph

A ribbon graph has as many coupons of each colour as an expression that presents it.

## Main results

* `RibbonGraphB.Diagram.finprod_patches_figure`: the product over the squares of a graph.
* `RibbonGraphB.Diagram.IsPresentedBy.finprod_patches`: **the product over the coupons.**
* `RibbonDiagramB.couponProduct_closure`: the coupons of a closure.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB

universe v u

noncomputable section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {N : Type*}
  [CommMonoid N] (m : Arrow C → N)

namespace RibbonGraphB.Diagram

variable {A B : Boundary C}

/-- The product over the squares of a graph is that over its coupons. -/
theorem finprod_patches_figure (D : Diagram A B) :
    ∏ᶠ s ∈ patches D.figure.2, m s.2 = ∏ c, m (Arrow.mk (D.colouring.coupon c)) := by
  have h0 : ((0, 0) : ℝ × ℝ) ∈ unitSquare := by simp [unitSquare]
  let f : Fin D.graph.coupons → Set (ℝ × ℝ × ℝ) × Arrow C := fun c =>
    (range (unitSquare.domRestrict (D.plaque c)), Arrow.mk (D.colouring.coupon c))
  have hf : Function.Injective f := fun c c' e => by
    obtain ⟨q, hq⟩ : D.plaque c (0, 0) ∈ (f c').1 := e ▸ ⟨⟨_, h0⟩, rfl⟩
    exact (D.plaque_injective _ _ _ _ q.2 h0 hq).1.symm
  have hrange : patches D.figure.2 = range f := (range_comp _ _).symm
  rw [hrange]
  exact (finprod_mem_range hf).trans (finprod_eq_prod_of_fintype _)

/-- Deformations keep the coupons. -/
theorem IsDeformableTo.finprod_patches {D D' : Diagram A B} (h : D.IsDeformableTo D') :
    ∏ᶠ s ∈ patches D.figure.2, m s.2 = ∏ᶠ s ∈ patches D'.figure.2, m s.2 := by
  induction h with
  | rel E E' h =>
    rcases h with h | h
    · rw [h]
    · obtain ⟨F, h₀, h₁⟩ := isDeformationStep_iff_exists_family.1 h
      rw [F.eq_diagram (left_mem_Icc.2 zero_le_one) h₀,
        F.eq_diagram (right_mem_Icc.2 zero_le_one) h₁, finprod_patches_figure,
        finprod_patches_figure]
      rfl
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **The product over the coupons** of a graph is that of an expression that presents it. -/
theorem IsPresentedBy.finprod_patches
    {D : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (h : D.IsPresentedBy E) :
    ∏ᶠ s ∈ patches D.figure.2, m s.2 = RibbonDiagramB.couponProduct m E := by
  obtain ⟨D', hD', h⟩ := h
  rw [← h.finprod_patches, hD', (RibbonDiagramB.finprod_patches_figure m E).2]

end RibbonGraphB.Diagram

namespace RibbonDiagramB

theorem couponProduct_nestedCup : ∀ X : FreeMonoidalCategory (C × Bool),
    couponProduct m (nestedCup X) = 1
  | .of (_, true) => rfl
  | .of (_, false) => by simp [nestedCup, couponProduct]
  | .unit => rfl
  | .tensor X Y => by
    simp [nestedCup, couponProduct, couponProduct_nestedCup X, couponProduct_nestedCup Y]

theorem couponProduct_nestedCap : ∀ X : FreeMonoidalCategory (C × Bool),
    couponProduct m (nestedCap X) = 1
  | .of (_, true) => rfl
  | .of (_, false) => by simp [nestedCap, couponProduct]
  | .unit => rfl
  | .tensor X Y => by
    simp [nestedCap, couponProduct, couponProduct_nestedCap X, couponProduct_nestedCap Y]

/-- A closure has no new coupons. -/
theorem couponProduct_closure {X : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X X) :
    couponProduct m T.closure = couponProduct m T := by
  simp [closure, couponProduct, couponProduct_nestedCup, couponProduct_nestedCap]

/-- The little arcs have no coupons. -/
theorem couponProduct_bottomArcs : ∀ (n : ℕ) (X : Fin n → C) (V : C),
    couponProduct m (Lyubashenko.bottomArcs n X V) = 1
  | 0, _, _ => rfl
  | n + 1, X, V => by
    simp [Lyubashenko.bottomArcs, couponProduct, couponProduct_nestedCup,
      couponProduct_bottomArcs n]

end RibbonDiagramB

end
