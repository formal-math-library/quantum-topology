/-
Ribbon diagrams without ends and without coupons, and the points of a figure.
-/
import Canon.Lemmas.SurgeredRibbon.Adjoin
import Canon.Lemmas.RibbonGraph.TubeCalculus
import Canon.Lemmas.RibbonDiagram.Colours
import Canon.Lemmas.RibbonGraph.Diagrams

/-!
# Closed ribbons and the points of a figure

A ribbon diagram over the square without ends and without coupons consists of closed ribbons in
the open cube.  The points of a diagram, the colours of its ribbons and the number of its
ribbons are read off from its figure.

## Main results

* `RibbonGraphB.Diagram.annular_of_coupons_eq_zero`: without ends and coupons every ribbon is an
  annulus.
* `RibbonGraphB.Diagram.strand_mem_openCube_of_empty`: a diagram without ends lies in the open
  cube.
* `RibbonGraphB.Diagram.support_eq_image_figure`: the points of a diagram, from its figure.
* `RibbonGraphB.Diagram.support_eq_union_of_figure_eq_sup`: the points of a diagram whose figure
  is the union of two figures.
-/

open CategoryTheory MonoidalCategory Set

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- A diagram without ends has no free base of a ribbon. -/
theorem not_isFree_of_empty (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (b : Fin Λ.graph.ribbons × Bool) : ¬ Λ.graph.IsFree b := by
  intro hb
  obtain ⟨top, a, ha, -⟩ := Λ.free_end b hb
  cases top <;> exact ha

/-- In a diagram without ends and without coupons every ribbon is an annulus. -/
theorem annular_of_coupons_eq_zero (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (h : Λ.graph.coupons = 0) (r : Fin Λ.graph.ribbons) : Λ.graph.annular r = true := by
  by_contra hr
  refine Λ.not_isFree_of_empty (r, true) ⟨by simpa using hr, fun c => ?_⟩
  exact (Fin.cast h c).elim0

/-- Every point of a ribbon of a diagram without ends lies in the open cube. -/
theorem strand_mem_openCube_of_empty (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (r : Fin Λ.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : Λ.strand r s ∈ openCube :=
  Λ.strand_mem_openCube r s hs fun e he => absurd he (Λ.not_isFree_of_empty (r, e))

/-- The points of a diagram, read off from its figure: the positions of the points of its
ribbons and the points of the squares of its coupons. -/
theorem support_eq_image_figure (D : Diagram A B) :
    D.support = (fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C => w.1) '' D.figure.1 ∪
      ⋃ w ∈ D.figure.2, range w.1 := by
  ext p
  constructor
  · rintro (hp | hp)
    · obtain ⟨r, hp⟩ := mem_iUnion.1 hp
      obtain ⟨s, hs, rfl⟩ := hp
      exact Or.inl ⟨(D.strand r s, (1 * outward (D.graph.dir r)) • deriv (D.strand r) s,
        (1 : ℝ) • D.framing r s + (0 : ℝ) • deriv (D.strand r) s, D.colouring.ribbon r),
        ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
    · obtain ⟨c, hp⟩ := mem_iUnion.1 hp
      obtain ⟨q, hq, rfl⟩ := hp
      refine Or.inr (mem_iUnion₂.2 ⟨_, ⟨c, rfl⟩, ⟨⟨q, hq⟩, rfl⟩⟩)
  · rintro (⟨w, hw, rfl⟩ | hp)
    · exact D.fst_mem_support_of_mem_figure hw
    · obtain ⟨w, ⟨c, rfl⟩, ⟨q, rfl⟩⟩ := mem_iUnion₂.1 hp
      exact D.plaque_mem_support c q.2

/-- A diagram whose figure is the union of the figures of two diagrams has the points of the two
diagrams. -/
theorem support_eq_union_of_figure_eq_sup {A' B' A'' B'' : Boundary C} (E : Diagram A B)
    (F : Diagram A' B') (G : Diagram A'' B'') (h : E.figure = F.figure ⊔ G.figure) :
    E.support = F.support ∪ G.support := by
  rw [E.support_eq_image_figure, F.support_eq_image_figure, G.support_eq_image_figure, h]
  simp only [Prod.fst_sup, Prod.snd_sup, sup_eq_union, image_union, biUnion_union]
  ac_rfl

/-- The figure of a diagram has no point of a ribbon exactly when the diagram has no ribbon. -/
theorem figure_fst_eq_empty_iff (D : Diagram A B) : D.figure.1 = ∅ ↔ D.graph.ribbons = 0 := by
  constructor
  · intro h
    by_contra hn
    have r : Fin D.graph.ribbons := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hm : (D.strand r 0, (1 * outward (D.graph.dir r)) • deriv (D.strand r) 0,
        (1 : ℝ) • D.framing r 0 + (0 : ℝ) • deriv (D.strand r) 0, D.colouring.ribbon r) ∈
        D.figure.1 := ⟨r, 0, by simp, 1, one_pos, 1, one_pos, 0, rfl⟩
    rw [h] at hm
    exact hm
  · intro h
    ext w
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨r, -⟩
    exact (Fin.cast h r).elim0

/-- The colours of the ribbons of a diagram, read off from its figure. -/
theorem range_colouring_ribbon (D : Diagram A B) :
    range D.colouring.ribbon =
      (fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C => w.2.2.2) '' D.figure.1 := by
  ext X
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨(D.strand r 0, (1 * outward (D.graph.dir r)) • deriv (D.strand r) 0,
      (1 : ℝ) • D.framing r 0 + (0 : ℝ) • deriv (D.strand r) 0, D.colouring.ribbon r),
      ⟨r, 0, by simp, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨r, s, hs, a, -, b, -, c, rfl⟩, rfl⟩
    exact ⟨r, rfl⟩

/-- Isomorphic diagrams have the same colours of ribbons. -/
theorem Isomorphic.range_colouring_ribbon_eq {D D' : Diagram A B} (h : D.Isomorphic D') :
    range D.colouring.ribbon = range D'.colouring.ribbon := by
  rw [← D.colours_figure_eq_range, ← D'.colours_figure_eq_range, h.colours_eq]

end Diagram

end RibbonGraphB
