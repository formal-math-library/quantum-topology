/-
The cut diagrams of two overlaid ribbon diagrams are overlaid.
-/
import Canon.Lemmas.RibbonGraph.Tail.CutFigure

/-!
# Overlaying cut diagrams

Let `H` be a ribbon diagram that is a diagram `P₁` up to the middle height and a diagram `P₂`
from there on, both vertical near the middle height. Let `H` be cut along tails whose spliced
curves are those of a system of tails of `P₁`, which stay below the middle height, and those of
a system of tails of `P₂`, which are vertical lines below the middle height. Then the cut
diagram of `H` is, up to the middle height, the cut diagram of `P₁` with the vertical ribbons
over the feet of `P₂` beside it, and from there on the cut diagram of `P₂`: the three diagrams
without coupons are in the position of `RibbonGraphB.Diagram.isotopicB_of_overlay`.

* `RibbonGraphB.Boundary.mem_cylinder_iff_of_pts_eq_union`: the vertical ribbons over a union
  of two boundaries.
* `RibbonGraphB.Diagram.TailSystem.overlay_cut_figure`: the three identities of the ribbons.
-/

open CategoryTheory MonoidalCategory Set

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]

/-- The vertical ribbons over a boundary whose points are those of two boundaries are the
vertical ribbons over the two boundaries. -/
theorem Boundary.mem_cylinder_iff_of_pts_eq_union {M B W : Boundary C}
    (hM : M.pts = B.pts ∪ W.pts) (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ M.cylinder.1 ↔ z ∈ B.cylinder.1 ∨ z ∈ W.cylinder.1 := by
  constructor
  · rintro ⟨a, ha, hrest⟩
    rw [hM] at ha
    rcases ha with ha | ha
    · exact Or.inl ⟨a, ha, hrest⟩
    · exact Or.inr ⟨a, ha, hrest⟩
  · rintro (⟨a, ha, hrest⟩ | ⟨a, ha, hrest⟩)
    · exact ⟨a, hM ▸ Or.inl ha, hrest⟩
    · exact ⟨a, hM ▸ Or.inr ha, hrest⟩

variable [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

namespace TailSystem

variable {A B E A₁ A' M W : Boundary C}

/-- **The cut diagrams of two overlaid diagrams are overlaid.** Let the ribbons of `H` be those
of `P₁` up to the height `1 / 2` and those of `P₂` from there on, where `P₁` is vertical over
its top `B` from the height `1 / 2 - ε` on and `P₂` is vertical over its bottom `B` up to the
height `1 / 2 + ε`. Let `τ₁`, `τ₂` and `τ` be systems of tails of `P₁`, `P₂` and `H` such that
every leg of `H` is a leg of `P₁` or of `P₂` with the same spliced curve, the spliced curves of
`τ₁` lie below the height `1 / 2 - ε`, and up to the height `1 / 2 + ε` the spliced curves of
`τ₂` are the vertical ribbons over a boundary `W`. Let `C₁`, `Q` and `R` be diagrams whose
ribbons are those of `P₁`, `P₂` and `H` with the spliced curves, and let the ribbons of `P` be
those of `C₁` and the vertical ribbons over `W`. Then `P` is vertical over the points of `B`
and `W` from the height `1 / 2 - ε` on, `Q` is vertical over them up to the height
`1 / 2 + ε`, and the ribbons of `R` are those of `P` up to the height `1 / 2` and those of `Q`
from there on. -/
theorem overlay_cut_figure {P₁ : Diagram A B} {P₂ : Diagram B E} {H : Diagram A E}
    {τ₁ : P₁.TailSystem} {τ₂ : P₂.TailSystem} {τ : H.TailSystem} {δ ε : ℝ} (hε : 0 ≤ ε)
    (hR : ∀ z, z ∈ H.figure.1 ↔
      z.1.2.2 ≤ 1 / 2 ∧ z ∈ P₁.figure.1 ∨ 1 / 2 ≤ z.1.2.2 ∧ z ∈ P₂.figure.1)
    (hP : ∀ z, 1 / 2 - ε ≤ z.1.2.2 → (z ∈ P₁.figure.1 ↔ z ∈ B.cylinder.1))
    (hQ : ∀ z, z.1.2.2 ≤ 1 / 2 + ε → (z ∈ P₂.figure.1 ↔ z ∈ B.cylinder.1))
    (κ₁ : P₁.graph.Leg → H.graph.Leg) (κ₂ : P₂.graph.Leg → H.graph.Leg)
    (hκ : ∀ ℓ, (∃ ℓ₁, κ₁ ℓ₁ = ℓ) ∨ ∃ ℓ₂, κ₂ ℓ₂ = ℓ)
    (h₁ : ∀ ℓ₁, τ.spliceFigure δ (κ₁ ℓ₁) = τ₁.spliceFigure δ ℓ₁)
    (h₂ : ∀ ℓ₂, τ.spliceFigure δ (κ₂ ℓ₂) = τ₂.spliceFigure δ ℓ₂)
    (hlow : ∀ ℓ₁, ∀ z ∈ τ₁.spliceFigure δ ℓ₁, z.1.2.2 < 1 / 2 - ε)
    (hup : ∀ z, z.1.2.2 ≤ 1 / 2 + ε →
      (z ∈ ⋃ ℓ₂, τ₂.spliceFigure δ ℓ₂ ↔ z ∈ W.cylinder.1))
    (hM : M.pts = B.pts ∪ W.pts)
    {C₁ : Diagram A₁ B} (hC₁ : C₁.figure.1 = P₁.figure.1 ∪ ⋃ ℓ, τ₁.spliceFigure δ ℓ)
    {Q : Diagram M E} (hQf : Q.figure.1 = P₂.figure.1 ∪ ⋃ ℓ, τ₂.spliceFigure δ ℓ)
    {R : Diagram A' E} (hRf : R.figure.1 = H.figure.1 ∪ ⋃ ℓ, τ.spliceFigure δ ℓ)
    {P : Diagram A' M} (hPf : P.figure.1 = C₁.figure.1 ∪ W.cylinder.1) :
    (∀ z, 1 / 2 - ε ≤ z.1.2.2 → (z ∈ P.figure.1 ↔ z ∈ M.cylinder.1)) ∧
      (∀ z, z.1.2.2 ≤ 1 / 2 + ε → (z ∈ Q.figure.1 ↔ z ∈ M.cylinder.1)) ∧
      ∀ z, z ∈ R.figure.1 ↔
        z.1.2.2 ≤ 1 / 2 ∧ z ∈ P.figure.1 ∨ 1 / 2 ≤ z.1.2.2 ∧ z ∈ Q.figure.1 := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z => ?_⟩
  · rw [hPf, hC₁, Boundary.mem_cylinder_iff_of_pts_eq_union hM]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl ((hP z hz).1 h)
      · obtain ⟨ℓ₁, hℓ₁⟩ := mem_iUnion.1 h
        exact absurd (hlow ℓ₁ z hℓ₁) (not_lt.2 hz)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (Or.inl ((hP z hz).2 h))
      · exact Or.inr h
  · rw [hQf, Boundary.mem_cylinder_iff_of_pts_eq_union hM]
    constructor
    · rintro (h | h)
      · exact Or.inl ((hQ z hz).1 h)
      · exact Or.inr ((hup z hz).1 h)
    · rintro (h | h)
      · exact Or.inl ((hQ z hz).2 h)
      · exact Or.inr ((hup z hz).2 h)
  · rw [hRf, hPf, hC₁, hQf]
    constructor
    · rintro (h | h)
      · rcases (hR z).1 h with ⟨hs, h'⟩ | ⟨hs, h'⟩
        · exact Or.inl ⟨hs, Or.inl (Or.inl h')⟩
        · exact Or.inr ⟨hs, Or.inl h'⟩
      · obtain ⟨ℓ, hℓ⟩ := mem_iUnion.1 h
        rcases hκ ℓ with ⟨ℓ₁, rfl⟩ | ⟨ℓ₂, rfl⟩
        · rw [h₁] at hℓ
          exact Or.inl ⟨by linarith [hlow ℓ₁ z hℓ], Or.inl (Or.inr (mem_iUnion.2 ⟨ℓ₁, hℓ⟩))⟩
        · rw [h₂] at hℓ
          have hmem : z ∈ ⋃ ℓ₂, τ₂.spliceFigure δ ℓ₂ := mem_iUnion.2 ⟨ℓ₂, hℓ⟩
          rcases le_total (1 / 2) z.1.2.2 with hs | hs
          · exact Or.inr ⟨hs, Or.inr hmem⟩
          · exact Or.inl ⟨hs, Or.inr ((hup z (by linarith)).1 hmem)⟩
    · rintro (⟨hs, (h | h) | h⟩ | ⟨hs, h | h⟩)
      · exact Or.inl ((hR z).2 (Or.inl ⟨hs, h⟩))
      · obtain ⟨ℓ₁, hℓ₁⟩ := mem_iUnion.1 h
        exact Or.inr (mem_iUnion.2 ⟨κ₁ ℓ₁, by rw [h₁]; exact hℓ₁⟩)
      · obtain ⟨ℓ₂, hℓ₂⟩ := mem_iUnion.1 ((hup z (by linarith)).2 h)
        exact Or.inr (mem_iUnion.2 ⟨κ₂ ℓ₂, by rw [h₂]; exact hℓ₂⟩)
      · exact Or.inl ((hR z).2 (Or.inr ⟨hs, h⟩))
      · obtain ⟨ℓ₂, hℓ₂⟩ := mem_iUnion.1 h
        exact Or.inr (mem_iUnion.2 ⟨κ₂ ℓ₂, by rw [h₂]; exact hℓ₂⟩)

end TailSystem

end Diagram

end RibbonGraphB

end
