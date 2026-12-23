/-
How a ribbon diagram over the square meets the boundary of the cube.
-/
import Canon.RibbonGraph.Diagram
import Canon.Lemmas.RibbonGraph.Witness

/-!
# Ribbon diagrams at the boundary of the cube

A ribbon diagram over the square meets the boundary of the cube `[0, 1]³` only in its bottom and
top faces, at points over the open square, and there its ribbons are vertical. This is the first
condition of the relation that defines skein categories, which asks that the diagrams cross the
boundary of the embedded cube only through its bottom and top, transversally.

## Main statements

* `RibbonGraphB.IsVerticalEnd.deriv_eq`: a differentiable curve that ends vertically has a
  vertical velocity at its end.
* `RibbonGraphB.Diagram.mem_openSquare_and_mem_Icc_of_mem_support`: a diagram lies over the open
  square, at heights between `0` and `1`.
* `RibbonGraphB.Diagram.mem_openCube_or_vertical_of_mem_figure`: a point of a ribbon of a diagram lies in
  the open cube, or on the bottom or top face over the open square with a vertical tangent.
* `RibbonGraphB.Diagram.range_subset_openCube_of_mem_figure`: the coupons of a diagram lie in
  the open cube.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

namespace RibbonGraphB

/-- A differentiable curve that ends vertically has a vertical velocity at its end. -/
theorem IsVerticalEnd.deriv_eq {γ ν : ℝ → ℝ × ℝ × ℝ} {e top : Bool} {p v : ℝ × ℝ}
    (h : IsVerticalEnd γ ν e top p v) (hγ : Differentiable ℝ γ) :
    deriv γ (level e) = (0, 0, (deriv γ (level e)).2.2) := by
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) (level e) :=
    uniqueDiffOn_Icc_zero_one _ (level_mem_Icc e)
  have hd : HasDerivWithinAt γ (deriv γ (level e)) (Icc 0 1) (level e) :=
    (hγ (level e)).hasDerivAt.hasDerivWithinAt
  have h1 : HasDerivWithinAt (fun s => (γ s).1) (deriv γ (level e)).1 (Icc 0 1) (level e) :=
    hd.fst
  have h2 : HasDerivWithinAt (fun s => (γ s).2.1) (deriv γ (level e)).2.1 (Icc 0 1) (level e) :=
    hd.snd.fst
  have e1 : (fun s => (γ s).1) =ᶠ[𝓝[Icc 0 1] (level e)] fun _ => p.1 :=
    h.2.2.mono fun s hs => hs.1
  have e2 : (fun s => (γ s).2.1) =ᶠ[𝓝[Icc 0 1] (level e)] fun _ => p.2 :=
    h.2.2.mono fun s hs => hs.2.1
  have c1 : HasDerivWithinAt (fun s => (γ s).1) 0 (Icc 0 1) (level e) :=
    (hasDerivWithinAt_const (level e) (Icc (0 : ℝ) 1) p.1).congr_of_eventuallyEq e1
      (by rw [h.1])
  have c2 : HasDerivWithinAt (fun s => (γ s).2.1) 0 (Icc 0 1) (level e) :=
    (hasDerivWithinAt_const (level e) (Icc (0 : ℝ) 1) p.2).congr_of_eventuallyEq e2
      (by rw [h.1])
  exact Prod.ext (hu.eq_deriv _ h1 c1) (Prod.ext (hu.eq_deriv _ h2 c2) rfl)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- Every point of a diagram lies over the open square at a height between `0` and `1`. -/
theorem mem_openSquare_and_mem_Icc_of_mem_support (D : Diagram A B) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ D.support) : (p.1, p.2.1) ∈ openSquare ∧ p.2.2 ∈ Icc (0 : ℝ) 1 := by
  rcases hp with hp | hp
  · obtain ⟨r, hr⟩ := mem_iUnion.1 hp
    obtain ⟨s, hs, rfl⟩ := hr
    by_cases h : ∀ e, D.graph.IsFree (r, e) → s ≠ level e
    · have := D.strand_mem_openCube r s hs h
      exact ⟨this.1, this.2.1.le, this.2.2.le⟩
    · push Not at h
      obtain ⟨e, he, rfl⟩ := h
      obtain ⟨top, a, ha, -, -, hv⟩ := D.free_end (r, e) he
      rw [hv.1]
      refine ⟨?_, ?_⟩
      · cases top
        · exact A.mem_openSquare a ha
        · exact B.mem_openSquare a ha
      · cases top <;> simp [level]
  · obtain ⟨c, hc⟩ := mem_iUnion.1 hp
    obtain ⟨q, hq, rfl⟩ := hc
    have := D.plaque_mem_openCube c q hq
    exact ⟨this.1, this.2.1.le, this.2.2.le⟩

/-- The set of points of a diagram is compact. -/
theorem isCompact_support (D : Diagram A B) : IsCompact D.support := by
  refine IsCompact.union ?_ ?_
  · exact isCompact_iUnion fun r =>
      isCompact_Icc.image (D.strand_contDiff r).continuous
  · refine isCompact_iUnion fun c => ?_
    exact (isCompact_Icc.prod isCompact_Icc).image (D.plaque_contDiff c).continuous

/-- The point of every element of the figure of a diagram is a point of the diagram. -/
theorem fst_mem_support_of_mem_figure (D : Diagram A B)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ D.figure.1) :
    z.1 ∈ D.support := by
  obtain ⟨r, s, hs, a, -, b, -, c, rfl⟩ := hz
  exact Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs⟩)

/-- Every point of a square of the figure of a diagram is a point of the diagram. -/
theorem apply_mem_support_of_mem_figure (D : Diagram A B)
    {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} (hw : w ∈ D.figure.2) (q : unitSquare) :
    w.1 q ∈ D.support := by
  obtain ⟨c, rfl⟩ := hw
  exact Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ q.2⟩)

/-- A point of a ribbon of a diagram over the square lies in the open cube, or it lies on the
bottom or the top face of the cube, over the open square, and the tangent vector of the ribbon
there is vertical. -/
theorem mem_openCube_or_vertical_of_mem_figure (E : Diagram A B)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ E.figure.1) :
    z.1 ∈ openCube ∨ ((z.1.1, z.1.2.1) ∈ openSquare ∧ (z.1.2.2 = 0 ∨ z.1.2.2 = 1) ∧
      ∃ t : ℝ, t ≠ 0 ∧ z.2.1 = (0, 0, t)) := by
  obtain ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ := hz
  by_cases hfree : ∀ e, E.graph.IsFree (r, e) → s ≠ level e
  · exact Or.inl (E.strand_mem_openCube r s hs hfree)
  · push Not at hfree
    obtain ⟨e, he, rfl⟩ := hfree
    obtain ⟨top, pt, hpt, -, -, hv⟩ := E.free_end (r, e) he
    have hd := hv.deriv_eq ((E.strand_contDiff r).differentiable (by simp))
    have hne : deriv (E.strand r) (level e) ≠ 0 :=
      (E.framing_independent r (level e) hs).ne_zero 0
    have hne' : (deriv (E.strand r) (level e)).2.2 ≠ 0 := by
      intro h0
      rw [h0] at hd
      exact hne hd
    refine Or.inr ⟨?_, ?_, a * outward (E.graph.dir r) * (deriv (E.strand r) (level e)).2.2,
      mul_ne_zero (mul_ne_zero ha.ne' ?_) hne', ?_⟩
    · change ((E.strand r (level e)).1, (E.strand r (level e)).2.1) ∈ openSquare
      rw [hv.1]
      exact (if top then B else A).mem_openSquare pt hpt
    · change (E.strand r (level e)).2.2 = 0 ∨ (E.strand r (level e)).2.2 = 1
      rw [hv.1]
      cases top <;> simp [level]
    · cases E.graph.dir r <;> simp [outward]
    · change (a * outward (E.graph.dir r)) • deriv (E.strand r) (level e) = _
      rw [hd]
      simp

/-- The coupons of a diagram over the square lie in the open cube. -/
theorem range_subset_openCube_of_mem_figure (E : Diagram A B)
    {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} (hw : w ∈ E.figure.2) :
    range w.1 ⊆ openCube := by
  obtain ⟨c, rfl⟩ := hw
  rintro _ ⟨q, rfl⟩
  exact E.plaque_mem_openCube c q.1 q.2

end Diagram

/-- The open cube lies in the closed cube. -/
theorem openCube_subset_Icc : openCube ⊆ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  rintro ⟨x, y, t⟩ ⟨⟨hx, hy⟩, ht⟩
  exact ⟨⟨hx.1.le, hy.1.le, ht.1.le⟩, ⟨hx.2.le, hy.2.le, ht.2.le⟩⟩

/-- A point of the bottom or of the top face over the open square lies in the closed cube. -/
theorem mem_Icc_of_mem_openSquare {x : ℝ × ℝ × ℝ} (h : (x.1, x.2.1) ∈ openSquare)
    (ht : x.2.2 = 0 ∨ x.2.2 = 1) : x ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  obtain ⟨x, y, t⟩ := x
  obtain ⟨hx, hy⟩ := h
  rcases ht with rfl | rfl
  · exact ⟨⟨hx.1.le, hy.1.le, le_rfl⟩, ⟨hx.2.le, hy.2.le, zero_le_one⟩⟩
  · exact ⟨⟨hx.1.le, hy.1.le, zero_le_one⟩, ⟨hx.2.le, hy.2.le, le_rfl⟩⟩

end RibbonGraphB
