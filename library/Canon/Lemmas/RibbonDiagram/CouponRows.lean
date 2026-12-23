/-
Changes of drawings that keep the coupons with their edges.
-/
import Canon.CGP.RenormalizedGraph
import Canon.Lemmas.RibbonDiagram.DrawnParts

/-!
# The coupons of a changed drawing

Deformations keep the coupons of a ribbon diagram with the edges attached to them, and so do new
colours on annuli.  So the coupons of an expression that presents a diagram are those of the
diagram.

## Main results

* `RibbonGraphB.Diagram.IsDeformableTo.range_couponRow`: deformations.
* `RibbonGraphB.Diagram.IsRecolouring.exists_couponRow_eq`: new colours on annuli.
* `RibbonGraphB.Diagram.IsPresentedBy.exists_couponRow_eq`: expressions.
-/

open CategoryTheory MonoidalCategory Set Function

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D D' : Diagram A B}

/-- Diagrams with the same figure have the same coupons. -/
theorem range_couponRow_subset_of_figure_eq (h : D.figure = D'.figure) :
    range D.couponRow ⊆ range D'.couponRow := by
  rintro _ ⟨c, rfl⟩
  exact exists_couponRow_eq_of_map (T := ⊥) differentiable_id Function.injective_id
    (by rw [Figure.map_id, sup_bot_eq, h]) (fun _ h => (notMem_empty _ h).elim) c

/-- **A deformation keeps the coupons**, with the edges attached to them. -/
theorem IsDeformableTo.range_couponRow (h : D.IsDeformableTo D') :
    range D.couponRow = range D'.couponRow := by
  induction h with
  | rel E E' h =>
    obtain h | ⟨γ, ν, κ, -, -, -, -, -, h⟩ := h
    · exact (range_couponRow_subset_of_figure_eq h).antisymm
        (range_couponRow_subset_of_figure_eq h.symm)
    let R : (Σ Γ : RibbonGraphB, Γ.Colouring C × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
        (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ)) →
        Set (List (C × Bool) × List (C × Bool) × Arrow C) := fun p => range fun c =>
      ((p.1.legs c false).map fun b => (p.2.1.ribbon b.1, p.1.upward b true),
        (p.1.legs c true).map fun b => (p.2.1.ribbon b.1, p.1.upward b false),
        Arrow.mk (p.2.1.coupon c))
    exact (congrArg R h).symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **The coupons of an expression that presents a diagram** are those of the diagram. -/
theorem IsPresentedBy.exists_couponRow_eq
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (h : Λ.IsPresentedBy E) {x : List (C × Bool) × List (C × Bool) × Arrow C}
    (hx : x ∈ RibbonDiagramB.couponRows E) : ∃ c, Λ.couponRow c = x := by
  obtain ⟨D, hD, hdef⟩ := h
  exact hdef.range_couponRow.subset (RibbonDiagramB.exists_couponRow_eq_of_mem_couponRows E hD hx)

/-- **New colours on annuli** keep the coupons. -/
theorem IsRecolouring.exists_couponRow_eq {n : ℕ} {κ : Fin n → Fin D.graph.ribbons} {V : Fin n → C}
    (h : D.IsRecolouring κ V D') (hκ : ∀ i, D.graph.annular (κ i) = true)
    (c' : Fin D'.graph.coupons) : ∃ c, D.couponRow c = D'.couponRow c' := by
  obtain ⟨c, hc⟩ : (unitSquare.domRestrict (D'.plaque c'), Arrow.mk (D'.colouring.coupon c')) ∈
      D.figure.2 := h.1 ▸ ⟨c', rfl⟩
  let O : Set (ℝ × ℝ × ℝ) := {p | ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, p ≠ D.strand (κ i) s}
  have hO : ∀ q ∈ unitSquare, D.plaque c q ∈ O := fun q hq i s hs e => by
    obtain ⟨b, top, hb, -⟩ := D.strand_plaque (κ i) c s q hs hq e.symm
    exact D.graph.annular_not_leg _ _ _ _ (hκ i) hb
  have key := map_legs_eq_of_image_near (g := id) (h := id) (D := D) (D' := D') (c := c) (c' := c')
    differentiable_id (fun q hq => (congrFun (congrArg Prod.fst hc) ⟨q, hq⟩).symm) hO
    injective_id.injOn (by
      rw [image_id, h.2]
      ext z
      simp only [fderiv_id]
      constructor
      · rintro ⟨⟨_, hz, ⟨-, rfl⟩ | ⟨i, s, hs, e, -⟩⟩, hp⟩
        · exact ⟨z, ⟨hz, hp⟩, rfl⟩
        · exact (hp i s hs e).elim
      · rintro ⟨z, ⟨hz, hp⟩, rfl⟩
        exact ⟨⟨_, hz, .inl ⟨hp, rfl⟩⟩, hp⟩)
  exact ⟨c, Prod.ext (key false).symm (Prod.ext (key true).symm (congrArg Prod.snd hc :))⟩

end RibbonGraphB.Diagram

end
