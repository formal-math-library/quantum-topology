/-
A stack of two ribbon diagrams is the overlay of the two diagrams stacked with vertical ribbons.
-/
import Canon.Lemmas.RibbonGraph.StackLaws

/-!
# Stacks as overlays

Let `F` and `G` be ribbon diagrams that can be stacked, `F` below `G`, and let `V` be the
vertical ribbons over the top of `F`. A stack `F'` of `F` and `V` has `F` in the lower half of
the cube and vertical ribbons above it; a stack `G'` of `V` and `G` has `G` in the upper half of
the cube and vertical ribbons below it. A stack of `F` and `G` is `F'` up to the middle height
and `G'` from there on: the three diagrams are in the position of
`RibbonGraphB.Diagram.isotopicB_of_overlay`.

* `RibbonGraphB.Diagram.IsStack.overlay_of_isVertical`: the statement, with a margin `ε` around
  the middle height in which `F'` and `G'` are vertical.
-/

open CategoryTheory MonoidalCategory Set

universe v u

namespace RibbonGraphB

namespace Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B E : Boundary C}

/-- **A stack is an overlay of its two factors stacked with vertical ribbons.** Let `F'` be a
stack of `F` and of the vertical ribbons `V` over its top, `G'` a stack of `V` and `G`, and `H`
a stack of `F` and `G`. Then for some `ε` the ribbons of `F'` are vertical from the height
`1 / 2 - ε` on and its coupons lie below that height, the ribbons of `G'` are vertical up to the
height `1 / 2 + ε` and its coupons lie above that height, the ribbons of `H` are those of `F'`
up to the height `1 / 2` and those of `G'` from there on, and the coupons of `H` are those of
`F'` and of `G'`. -/
theorem IsStack.overlay_of_isVertical {F : Diagram A B} {G : Diagram B E} {V : Diagram B B}
    (hV : V.IsVertical) {F' : Diagram A B} {G' : Diagram B E} {H : Diagram A E}
    (hF' : F.IsStack V F') (hG' : V.IsStack G G') (hH : F.IsStack G H) :
    ∃ ε, 0 < ε ∧ ε < 1 / 2 ∧
      (∀ z, 1 / 2 - ε ≤ z.1.2.2 → (z ∈ F'.figure.1 ↔ z ∈ B.cylinder.1)) ∧
      (∀ w ∈ F'.figure.2, ∀ q, (w.1 q).2.2 < 1 / 2 - ε) ∧
      (∀ z, z.1.2.2 ≤ 1 / 2 + ε → (z ∈ G'.figure.1 ↔ z ∈ B.cylinder.1)) ∧
      (∀ w ∈ G'.figure.2, ∀ q, 1 / 2 + ε < (w.1 q).2.2) ∧
      (∀ z, z ∈ H.figure.1 ↔
        z.1.2.2 ≤ 1 / 2 ∧ z ∈ F'.figure.1 ∨ 1 / 2 ≤ z.1.2.2 ∧ z ∈ G'.figure.1) ∧
      H.figure.2 = F'.figure.2 ∪ G'.figure.2 := by
  have hV : V.figure = B.cylinder := hV
  have hV2 : V.figure.2 = ∅ := by rw [hV]; rfl
  obtain ⟨δF, hδF⟩ := F.exists_isCollar
  obtain ⟨δG, hδG⟩ := G.exists_isCollar
  have hFp := hδF.pos
  have hGp := hδG.pos
  have hFl := hδF.lt
  have hGl := hδG.lt
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min δF δG / 2 := ⟨_, rfl⟩
  have hεp : 0 < ε := by rw [hε]; exact half_pos (lt_min hFp hGp)
  have hεF : 2 * ε ≤ δF := by rw [hε]; linarith [min_le_left δF δG]
  have hεG : 2 * ε ≤ δG := by rw [hε]; linarith [min_le_right δF δG]
  -- the ribbons of the three stacks, height by height
  have key : ∀ (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) {X : Diagram A B}
      {Y : Diagram B E} {S : Diagram A E}, X.IsStack Y S →
      (z ∈ S.figure.1 ↔ relevel (2 * z.1.2.2) 2 z ∈ X.figure.1 ∨
        relevel (2 * z.1.2.2 - 1) 2 z ∈ Y.figure.1) := by
    intro z X Y S h
    have := h.relevel_mem_iff z.1.2.2 1 z
    rwa [relevel_self, mul_one] at this
  have keyF : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C,
      z ∈ F'.figure.1 ↔ relevel (2 * z.1.2.2) 2 z ∈ F.figure.1 ∨
        (2 * z.1.2.2 - 1 ∈ Icc (0 : ℝ) 1 ∧ z ∈ B.column) := by
    intro z
    have := hF'.relevel_mem_iff z.1.2.2 1 z
    rwa [relevel_self, mul_one, hV, B.relevel_mem_cylinder_iff two_pos] at this
  have keyG : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C,
      z ∈ G'.figure.1 ↔ (2 * z.1.2.2 ∈ Icc (0 : ℝ) 1 ∧ z ∈ B.column) ∨
        relevel (2 * z.1.2.2 - 1) 2 z ∈ G.figure.1 := by
    intro z
    have := hG'.relevel_mem_iff z.1.2.2 1 z
    rwa [relevel_self, mul_one, hV, B.relevel_mem_cylinder_iff two_pos] at this
  refine ⟨ε, hεp, by linarith, fun z hz => ?_, fun w hw q => ?_, fun z hz => ?_,
    fun w hw q => ?_, fun z => ?_, ?_⟩
  · rw [keyF, hδF.top z (by linarith) two_pos, B.mem_cylinder_iff]
    constructor
    · rintro (⟨h1, hc⟩ | ⟨⟨-, h1⟩, hc⟩)
      · exact ⟨⟨by linarith, by linarith⟩, hc⟩
      · exact ⟨⟨by linarith, by linarith⟩, hc⟩
    · rintro ⟨⟨-, h1⟩, hc⟩
      rcases le_total (2 * z.1.2.2) 1 with h | h
      · exact Or.inl ⟨h, hc⟩
      · exact Or.inr ⟨⟨by linarith, by linarith⟩, hc⟩
  · rw [hF'.coupons, hV2, image_empty, union_empty] at hw
    obtain ⟨w₀, hw₀, rfl⟩ := hw
    have := (hδF.coupon w₀ hw₀ q).2
    show (squeeze false (w₀.1 q)).2.2 < 1 / 2 - ε
    simp only [squeeze, level, Bool.false_eq_true, if_false]
    linarith
  · rw [keyG, hδG.bot z (by linarith) two_pos, B.mem_cylinder_iff]
    constructor
    · rintro (⟨⟨h0, -⟩, hc⟩ | ⟨h0, hc⟩)
      · exact ⟨⟨by linarith, by linarith⟩, hc⟩
      · exact ⟨⟨by linarith, by linarith⟩, hc⟩
    · rintro ⟨⟨h0, -⟩, hc⟩
      rcases le_total (2 * z.1.2.2) 1 with h | h
      · exact Or.inl ⟨⟨by linarith, h⟩, hc⟩
      · exact Or.inr ⟨by linarith, hc⟩
  · rw [hG'.coupons, hV2, image_empty, empty_union] at hw
    obtain ⟨w₀, hw₀, rfl⟩ := hw
    have := (hδG.coupon w₀ hw₀ q).1
    show 1 / 2 + ε < (squeeze true (w₀.1 q)).2.2
    simp only [squeeze, level, if_true]
    linarith
  · rw [key z hH, keyF, keyG]
    constructor
    · rintro (h | h)
      · exact Or.inl ⟨by have := (F.relevel_mem_figure_height h).2; linarith, Or.inl h⟩
      · exact Or.inr ⟨by have := (G.relevel_mem_figure_height h).1; linarith, Or.inr h⟩
    · rintro (⟨hs, h | ⟨⟨h0, -⟩, hc⟩⟩ | ⟨hs, ⟨⟨-, h1⟩, hc⟩ | h⟩)
      · exact Or.inl h
      · exact Or.inl ((hδF.top z (by linarith) two_pos).2 ⟨by linarith, hc⟩)
      · exact Or.inr ((hδG.bot z (by linarith) two_pos).2 ⟨by linarith, hc⟩)
      · exact Or.inr h
  · rw [hH.coupons, hF'.coupons, hG'.coupons, hV2, image_empty, image_empty, union_empty,
      empty_union]

end Diagram

end RibbonGraphB
