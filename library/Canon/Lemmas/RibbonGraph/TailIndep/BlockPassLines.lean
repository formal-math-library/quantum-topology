/-
The vertical lines and the cable at the bottom of a diagram cut along a passed system of tails.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.BlockPass
import Canon.Lemmas.RibbonGraph.EvalLaws.FootWord

/-!
# The lines and the cable of a pass

When the lower end of the tail of a coupon `c'` is passed in front of the feet of a coupon `c`
(`RibbonGraphB.Diagram.TailSystem.IsPass`), the bottom of the cut diagram consists, seen in the
box of tangles, of vertical lines over the points of the bottom of the diagram and over the
feet of the other coupons, and of the cable of the passed tail. This file names the data:

* `RibbonGraphB.passCurve`: the plane curve along which the feet of the passed tail move;
* `RibbonGraphB.Boundary.linePos`: the position of a point on the centre line, with its
  direction;
* `RibbonGraphB.Diagram.TailSystem.footLine`, `RibbonGraphB.Diagram.TailSystem.baseLine`: the
  positions and directions of the feet of a list of coupons, and of the points of the bottom.

It also places them: the lines are the points of the bottom and the feet of the coupons other
than `c'` (`RibbonGraphB.Diagram.TailSystem.IsPass.mem_lines`); at the bottom the cable stands
to the right of the lines before the feet of `c` and to the left of these feet
(`RibbonGraphB.Diagram.TailSystem.IsPass.left_lt`,
`RibbonGraphB.Diagram.TailSystem.IsPass.block_mem`), and above the pass it stands to the right
of the feet of `c` and to the left of the lines after the feet of `c'`
(`RibbonGraphB.Diagram.TailSystem.IsPass.lt_right`). The directions of the lines are those of
the words of the bottom and of the feet
(`RibbonGraphB.Diagram.TailSystem.map_snd_baseLine`,
`RibbonGraphB.Diagram.TailSystem.map_snd_footLine`).
-/

open CategoryTheory MonoidalCategory Set

universe v u

noncomputable section

namespace RibbonGraphB

/-- The plane curve along which the feet of a passing tail move, in the coordinates of the box
of tangles: at the height `z` the feet have moved by `Δ * slideWeight m z` to the left and
stand `passBump m z` in front of the plane of the diagram. -/
def passCurve (m Δ z : ℝ) : ℝ × ℝ :=
  (-(Δ * slideWeight m z), -passBump m z)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The position of a point of a boundary on the centre line, with its direction. -/
def Boundary.linePos (a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool) : ℝ × Bool :=
  (a.1.2, a.2.2.2)

namespace Diagram

variable {A B : Boundary V} {D : Diagram A B}

namespace TailSystem

/-- The positions and directions of the feet of a list of coupons, from left to right. -/
def footLine (τ : D.TailSystem) (σ : List (Fin D.graph.coupons)) : List (ℝ × Bool) :=
  (σ.flatMap τ.footList).map Boundary.linePos

/-- The positions and directions of the points of the bottom of the diagram, from left to
right. -/
def baseLine (A : Boundary V) : List (ℝ × Bool) :=
  A.pointList.map Boundary.linePos

variable {τ : D.TailSystem} {c c' : Fin D.graph.coupons} {m Δ : ℝ}

/-- The lines over the feet of a list of coupons are the lines over the feet of the legs of its
coupons. -/
theorem mem_footLine {σ : List (Fin D.graph.coupons)} {a : ℝ × Bool} :
    a ∈ τ.footLine σ ↔ ∃ ℓ : D.graph.Leg, ℓ.coupon ∈ σ ∧ a = Boundary.linePos (τ.foot ℓ) := by
  constructor
  · intro ha
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.1 ha
    obtain ⟨d, hd, hd'⟩ := List.mem_flatMap.1 ha₀
    obtain ⟨ℓ, rfl, rfl⟩ := τ.mem_footList.1 hd'
    exact ⟨ℓ, hd, rfl⟩
  · rintro ⟨ℓ, hℓ, rfl⟩
    exact List.mem_map.2 ⟨_, List.mem_flatMap.2 ⟨_, hℓ, τ.mem_footList.2 ⟨ℓ, rfl, rfl⟩⟩, rfl⟩

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- The lines over the points of the bottom of the diagram. -/
theorem mem_baseLine {a : ℝ × Bool} :
    a ∈ baseLine A ↔ ∃ a₀ ∈ A.pts, a = Boundary.linePos a₀ := by
  constructor
  · intro ha
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.1 ha
    exact ⟨a₀, A.mem_pointList.1 ha₀, rfl⟩
  · rintro ⟨a₀, ha₀, rfl⟩
    exact List.mem_map.2 ⟨a₀, A.mem_pointList.2 ha₀, rfl⟩

/-- The lines over the feet of a list of coupons whose feet follow each other stand from left
to right. -/
theorem pairwise_footLine {σ : List (Fin D.graph.coupons)}
    (hσ : σ.Pairwise fun d d' => τ.footRight d < τ.footLeft d') :
    (τ.footLine σ).Pairwise fun a b => a.1 < b.1 := by
  rw [footLine, List.pairwise_map, List.pairwise_flatMap]
  refine ⟨fun d _ => τ.pairwise_footList d, hσ.imp ?_⟩
  intro d d' hdd' a ha a' ha'
  obtain ⟨ℓ, rfl, rfl⟩ := τ.mem_footList.1 ha
  obtain ⟨ℓ', rfl, rfl⟩ := τ.mem_footList.1 ha'
  exact ((τ.foot_lt_footRight ℓ).trans hdd').trans (τ.footLeft_lt_foot ℓ')

/-- The directions of the lines over the feet of a list of coupons are the directions of the
word of the feet of the list. -/
theorem map_snd_footLine (τ : D.TailSystem) (σ : List (Fin D.graph.coupons)) :
    (τ.footLine σ).map Prod.snd = (D.footWords σ).map Prod.snd := by
  induction σ with
  | nil => rfl
  | cons d σ ih =>
    have h1 : τ.footLine (d :: σ) = (τ.footList d).map Boundary.linePos ++ τ.footLine σ := by
      simp [footLine]
    have h2 : D.footWords (d :: σ) = D.footWord d ++ D.footWords σ := rfl
    rw [h1, h2, List.map_append, List.map_append, ih, ← τ.map_footList d, List.map_map,
      List.map_map]
    rfl

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- The directions of the lines over the points of the bottom are the directions of the word of
the bottom. -/
theorem map_snd_baseLine (A : Boundary V) :
    (baseLine A).map Prod.snd = A.colWord.map Prod.snd := by
  rw [baseLine, Boundary.colWord, List.map_map, List.map_map]
  rfl

namespace IsPass

variable (h : τ.IsPass c c' m Δ) {l₁ l₂ : List (Fin D.graph.coupons)} {ζ : ℝ}

include h

/-- In a list of the coupons in the order of their feet in which `c'` comes directly after
`c`, the coupons before `c` differ from `c'` and their feet stand to the left of the translated
feet of `c'`, the coupon `c` differs from `c'`, and the coupons after `c'` differ from `c'` and
their feet stand to the right of the feet of `c'`. -/
theorem order_cases (hσ : τ.IsFootOrder (l₁ ++ c :: c' :: l₂)) :
    (∀ d ∈ l₁, d ≠ c' ∧ τ.footRight d < τ.footLeft c' - Δ) ∧ c ≠ c' ∧
      ∀ d ∈ l₂, d ≠ c' ∧ τ.footRight c' < τ.footLeft d := by
  have hp := hσ.2
  rw [List.pairwise_append, List.pairwise_cons, List.pairwise_cons] at hp
  obtain ⟨-, ⟨hc, hc', -⟩, hp₁₂⟩ := hp
  have hlt : ∀ d, τ.footLeft d < τ.footRight d := fun d => by
    unfold footLeft footRight
    linarith [(τ d).halfWidth_pos]
  refine ⟨fun d hd => ?_, ?_, fun d hd => ⟨?_, hc' d hd⟩⟩
  · have h1 := hp₁₂ d hd c' (by simp)
    have h2 := hp₁₂ d hd c (by simp)
    have hdc' : d ≠ c' := by
      rintro rfl
      linarith [hlt d]
    have hdc : d ≠ c := by
      rintro rfl
      linarith [hlt d]
    refine ⟨hdc', ?_⟩
    rcases h.others d hdc hdc' with ho | ho
    · exact ho
    · linarith [hlt d, hlt c']
  · rintro rfl
    linarith [hc c (by simp), hlt c]
  · rintro rfl
    linarith [hc' d hd, hlt d]

/-- **The lines of a pass**: the lines over the points of the bottom of the diagram and over
the feet of the coupons other than `c'`. -/
theorem mem_lines (hσ : τ.IsFootOrder (l₁ ++ c :: c' :: l₂)) {a : ℝ × Bool} :
    a ∈ (baseLine A ++ τ.footLine l₁) ++ τ.footLine [c] ++ τ.footLine l₂ ↔
      (∃ a₀ ∈ A.pts, a = Boundary.linePos a₀) ∨
        ∃ ℓ : D.graph.Leg, ℓ.coupon ≠ c' ∧ a = Boundary.linePos (τ.foot ℓ) := by
  obtain ⟨h1, h2, h3⟩ := h.order_cases hσ
  simp only [List.mem_append, mem_baseLine, mem_footLine, List.mem_singleton, or_assoc]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro (⟨ℓ, hℓ, rfl⟩ | ⟨ℓ, hℓ, rfl⟩ | ⟨ℓ, hℓ, rfl⟩)
    · exact ⟨ℓ, (h1 _ hℓ).1, rfl⟩
    · exact ⟨ℓ, hℓ ▸ h2, rfl⟩
    · exact ⟨ℓ, (h3 _ hℓ).1, rfl⟩
  · rintro ⟨ℓ, hℓ, rfl⟩
    have hmem := hσ.1 ℓ.coupon
    simp only [List.mem_append, List.mem_cons] at hmem
    rcases hmem with hm | hm | hm | hm
    · exact Or.inl ⟨ℓ, hm, rfl⟩
    · exact Or.inr (Or.inl ⟨ℓ, hm, rfl⟩)
    · exact absurd hm hℓ
    · exact Or.inr (Or.inr ⟨ℓ, hm, rfl⟩)

/-- Going up through the pass the cable moves to the right. -/
theorem passCurve_lt (hζ : 2 * m / 3 ≤ ζ) : (passCurve m Δ 0).1 < (passCurve m Δ ζ).1 := by
  have hm := h.pos
  change -(Δ * slideWeight m 0) < -(Δ * slideWeight m ζ)
  rw [slideWeight_of_le hm (by linarith), slideWeight_of_ge hm hζ]
  linarith [h.shift_pos]

/-- The lines over the points of the bottom and over the feet of the coupons before `c` stand
to the left of the cable at the bottom. -/
theorem left_lt (hσ : τ.IsFootOrder (l₁ ++ c :: c' :: l₂)) :
    ∀ a ∈ baseLine A ++ τ.footLine l₁, ∀ o ∈ τ.footLine [c'],
      a.1 < (passCurve m Δ 0).1 + o.1 := by
  have hm := h.pos
  obtain ⟨h1, -, -⟩ := h.order_cases hσ
  intro a ha o ho
  obtain ⟨ℓ, hℓ, rfl⟩ := mem_footLine.1 ho
  have hf := τ.footLeft_lt_foot ℓ
  rw [List.mem_singleton.1 hℓ] at hf
  change a.1 < -(Δ * slideWeight m 0) + (τ.foot ℓ).1.2
  rw [slideWeight_of_le hm (by linarith)]
  rcases List.mem_append.1 ha with ha | ha
  · obtain ⟨a₀, ha₀, rfl⟩ := mem_baseLine.1 ha
    have := h.right a₀ ha₀
    change a₀.1.2 < _
    linarith
  · obtain ⟨ℓ', hℓ', rfl⟩ := mem_footLine.1 ha
    have := (h1 _ hℓ').2
    have := τ.foot_lt_footRight ℓ'
    change (τ.foot ℓ').1.2 < _
    linarith

/-- The lines over the feet of `c` stand to the right of the cable at the bottom and to the
left of the cable above the pass. -/
theorem block_mem (hζ : 2 * m / 3 ≤ ζ) : ∀ a ∈ τ.footLine [c], ∀ o ∈ τ.footLine [c'],
    (passCurve m Δ 0).1 + o.1 < a.1 ∧ a.1 < (passCurve m Δ ζ).1 + o.1 := by
  have hm := h.pos
  intro a ha o ho
  obtain ⟨ℓ, hℓ, rfl⟩ := mem_footLine.1 ho
  obtain ⟨ℓ', hℓ', rfl⟩ := mem_footLine.1 ha
  have h1 := τ.footLeft_lt_foot ℓ
  have h2 := τ.foot_lt_footRight ℓ
  have h3 := τ.footLeft_lt_foot ℓ'
  have h4 := τ.foot_lt_footRight ℓ'
  rw [List.mem_singleton.1 hℓ] at h1 h2
  rw [List.mem_singleton.1 hℓ'] at h3 h4
  have := h.room
  have := h.order
  change -(Δ * slideWeight m 0) + (τ.foot ℓ).1.2 < (τ.foot ℓ').1.2 ∧
    (τ.foot ℓ').1.2 < -(Δ * slideWeight m ζ) + (τ.foot ℓ).1.2
  rw [slideWeight_of_le hm (by linarith), slideWeight_of_ge hm hζ]
  exact ⟨by linarith, by linarith⟩

/-- The lines over the feet of the coupons after `c'` stand to the right of the cable above
the pass. -/
theorem lt_right (hσ : τ.IsFootOrder (l₁ ++ c :: c' :: l₂)) (hζ : 2 * m / 3 ≤ ζ) :
    ∀ a ∈ τ.footLine l₂, ∀ o ∈ τ.footLine [c'], (passCurve m Δ ζ).1 + o.1 < a.1 := by
  have hm := h.pos
  obtain ⟨-, -, h3⟩ := h.order_cases hσ
  intro a ha o ho
  obtain ⟨ℓ, hℓ, rfl⟩ := mem_footLine.1 ho
  obtain ⟨ℓ', hℓ', rfl⟩ := mem_footLine.1 ha
  have h2 := τ.foot_lt_footRight ℓ
  rw [List.mem_singleton.1 hℓ] at h2
  have h4 := τ.footLeft_lt_foot ℓ'
  have := (h3 _ hℓ').2
  change -(Δ * slideWeight m ζ) + (τ.foot ℓ).1.2 < (τ.foot ℓ').1.2
  rw [slideWeight_of_ge hm hζ]
  linarith

end IsPass

end TailSystem

end Diagram

end RibbonGraphB

end
