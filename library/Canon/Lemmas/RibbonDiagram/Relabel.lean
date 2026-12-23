/-
Figures of ribbon diagrams with their colours changed.
-/
import Canon.Lemmas.RibbonDiagram.ClosureFigure
import Canon.Lemmas.RibbonGraph.LoopSystem

/-!
# Changing the colours of a figure

A relation of colours changes the colours of the figure of an expression in elementary graphs, and
keeps its points with their tangent and framing directions.  If the points of one colour in a
closed diagram without coupons have at most two horizontal tangents, they lie on one ribbon.

## Main definitions and results

* `RibbonDiagramB.relabel R T`: the figure `T` with its colours changed by the relation `R`.
* `RibbonDiagramB.relabel_closure`: the colours of a closure.
* `RibbonDiagramB.ribbon_eq_of_colour`: the ribbon of a colour.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

noncomputable section

universe v u

namespace RibbonDiagramB

section Figures

variable {C : Type u} [Category.{v} C]

/-- The figure `T` with its colours changed by the relation `R`: every point of its ribbons, with
its tangent and framing directions, gets the colours related to its own. -/
def relabel (R : C → C → Prop) (T : Figure C) : Figure C :=
  ({z | ∃ X : C, (z.1, z.2.1, z.2.2.1, X) ∈ T.1 ∧ R X z.2.2.2}, T.2)

theorem relabel_sup (R : C → C → Prop) (T U : Figure C) :
    relabel R (T ⊔ U) = relabel R T ⊔ relabel R U := by
  refine Prod.ext ?_ rfl
  ext z
  simp only [relabel, Prod.fst_sup, sup_eq_union, mem_union, mem_ofPred_eq, or_and_right,
    exists_or]

theorem relabel_map (R : C → C → Prop) (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T : Figure C) :
    relabel R (T.map h) = (relabel R T).map h := by
  refine Prod.ext ?_ rfl
  ext z
  constructor
  · rintro ⟨X, ⟨w, hw, e⟩, hR⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3, rfl⟩ := e
    exact ⟨(w.1, w.2.1, w.2.2.1, z.2.2.2), ⟨_, hw, hR⟩, Prod.ext e1 (Prod.ext e2 (Prod.ext e3 rfl))⟩
  · rintro ⟨w, ⟨X, hw, hR⟩, rfl⟩
    exact ⟨X, ⟨_, hw, rfl⟩, hR⟩

theorem horizontal_relabel_subset (R : C → C → Prop) (T : Figure C) :
    (relabel R T).horizontal ⊆ T.horizontal := by
  rintro _ ⟨z, ⟨X, hX, -⟩, rfl, h0⟩
  exact ⟨_, hX, rfl, h0⟩

theorem horizontal_relabel_cylinder (R : C → C → Prop) (A : Boundary C) :
    (relabel R A.cylinder).horizontal = ∅ :=
  subset_empty_iff.1 ((horizontal_relabel_subset R _).trans A.horizontal_cylinder.subset)

theorem horizontal_relabel_tubeFigure (R : C → C → Prop) (A : Boundary C) {P : ℝ → Block}
    (hP : ContDiff ℝ ∞ P) : (relabel R (A.tubeFigure P)).horizontal = ∅ :=
  subset_empty_iff.1 ((horizontal_relabel_subset R _).trans (A.horizontal_tubeFigure hP).subset)

/-- An arc has at most one point with a horizontal tangent, also after a map of space. -/
theorem image_horizontal_relabel_arcFigure_subset (R : C → C → Prop)
    (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (top : Bool) (X : C) :
    f '' (relabel R (arcFigure top 0 (1 / 2, 1 / 2) (1, 0) (-outward true) X)).horizontal ⊆
      {f (arc top 0 (1 / 2, 1 / 2) (1 / 2))} :=
  (image_mono ((horizontal_relabel_subset R _).trans
    (horizontal_arcFigure _ _ _ _ (by simp [outward]) _))).trans image_singleton.subset

variable {R : C → C → Prop} {X W : C}

/-- An arc loses its points when no colour is related to its own. -/
theorem horizontal_relabel_arcFigure (hX : ∀ W, ¬ R X W) (top : Bool) (c : ℝ) (p v : ℝ × ℝ)
    (σ : ℝ) : (relabel R (arcFigure top c p v σ X)).horizontal = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨z, ⟨Y, ⟨s, -, a, -, b, -, e, h⟩, hR⟩, -⟩
  simp only [Prod.mk.injEq] at h
  exact hX _ (h.2.2.2 ▸ hR)

/-- Vertical ribbons over a point, with the colour changed. -/
theorem relabel_cylinder_point (h : ∀ V, R X V ↔ V = W) (d : Bool) :
    relabel R (point (X, d)).cylinder = (point (W, d)).cylinder := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨Y, ⟨_, rfl, t, ht, x, hx, y, hy, w, e⟩, hR⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3, rfl⟩ := e
    exact ⟨_, rfl, t, ht, x, hx, y, hy, w, Prod.ext e1 (Prod.ext e2 (Prod.ext e3 ((h _).1 hR)))⟩
  · rintro ⟨_, rfl, t, ht, x, hx, y, hy, w, rfl⟩
    exact ⟨X, ⟨_, rfl, t, ht, x, hx, y, hy, w, rfl⟩, (h _).2 rfl⟩

/-- The tube of a point along a path of blocks, with the colour changed. -/
theorem relabel_tubeFigure_point (h : ∀ V, R X V ↔ V = W) (d : Bool) (P : ℝ → Block) :
    relabel R ((point (X, d)).tubeFigure P) = (point (W, d)).tubeFigure P := by
  rw [Boundary.tubeFigure, Boundary.tubeFigure, relabel_map, relabel_cylinder_point h]

/-- An arc, with the colour changed. -/
theorem relabel_arcFigure (h : ∀ V, R X V ↔ V = W) (top : Bool) (c : ℝ) (p v : ℝ × ℝ) (σ : ℝ) :
    relabel R (arcFigure top c p v σ X) = arcFigure top c p v σ W := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨Y, ⟨s, hs, a, ha, b, hb, e, h'⟩, hR⟩
    simp only [Prod.mk.injEq] at h'
    obtain ⟨e1, e2, e3, rfl⟩ := h'
    exact ⟨s, hs, a, ha, b, hb, e, Prod.ext e1 (Prod.ext e2 (Prod.ext e3 ((h _).1 hR)))⟩
  · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
    exact ⟨X, ⟨s, hs, a, ha, b, hb, e, rfl⟩, (h _).2 rfl⟩

end Figures

section Diagrams

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) (h2 : D.figure.2 = ∅) {Y : C}
  {P Q : ℝ × ℝ × ℝ} (hh : (relabel (fun X W => X = Y ∧ W = Y) D.figure).horizontal ⊆ {P, Q})

include h2 hh

/-- A closed diagram without coupons whose points of colour `Y` with a horizontal tangent are at
most two has at most one ribbon of colour `Y`. -/
theorem ribbon_eq_of_colour {r r' : Fin D.graph.ribbons} (hr : D.colouring.ribbon r = Y)
    (hr' : D.colouring.ribbon r' = Y) : r = r' := by
  by_contra hne
  have hann := D.annular_of_closed h2
  obtain ⟨ι, hι, hcol⟩ : ∃ ι : Fin 2 → Fin D.graph.ribbons, Function.Injective ι ∧
      ∀ i, D.colouring.ribbon (ι i) = Y := by
    refine ⟨![r, r'], fun i j => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [hne, Ne.symm hne]
    · fin_cases i
      exacts [hr, hr']
  have hL : IsLoopSystem (fun i => D.strand (ι i)) fun i => D.framing (ι i) :=
    ⟨fun i => D.strand_contDiff _, fun i => D.framing_contDiff _,
      fun i => D.annular_periodic _ (hann _), fun i => D.framing_independent _,
      fun i j s hs s' hs' h => (D.strand_injective _ _ s s' hs hs' h).imp (@hι i j)
        (Or.imp_right And.right),
      fun i s hs => D.strand_mem_openCube _ s hs fun e he => by
        simp [RibbonGraphB.IsFree, hann] at he⟩
  refine zero_ne_one (α := Fin 2) (((Diagram.ofLoops hL fun _ =>
    Y).subsingleton_ribbons_of_horizontal (by rw [Diagram.figure_ofLoops]) P Q
      (Subset.trans ?_ hh)).elim _ _)
  rintro _ ⟨_, ⟨i, s, hs, a, ha, b, hb, c, rfl⟩, rfl, h0⟩
  have h1 : (deriv (D.strand (ι i)) s).2.2 = 0 := by
    simpa [Diagram.ofLoops, loopsGraph, outward, ha.ne'] using h0
  exact ⟨(D.strand (ι i) s, (1 * outward (D.graph.dir (ι i))) • deriv (D.strand (ι i)) s,
    (1 : ℝ) • D.framing (ι i) s + (0 : ℝ) • deriv (D.strand (ι i)) s, Y),
    ⟨Y, ⟨ι i, s, hs, 1, one_pos, 1, one_pos, 0,
      Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (hcol i).symm))⟩, rfl, rfl⟩, rfl, by simp [h1]⟩

end Diagrams

section Closures

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R : C → C → Prop} {V : C}

/-- Changing the colours of a closure. -/
theorem relabel_closure {V' : C} (hV : ∀ W, R V W ↔ W = V')
    {T : RibbonDiagramB C (.of (V, true)) (.of (V, true))}
    {T' : RibbonDiagramB C (.of (V', true)) (.of (V', true))}
    (hT : relabel R T.figure = T'.figure) : relabel R T.closure.figure = T'.closure.figure := by
  simp only [figure_closure, relabel_sup, relabel_map, relabel_cylinder_point hV, hT,
    Boundary.braidFigure, relabel_arcFigure hV, relabel_tubeFigure_point hV]

/-- The points with a horizontal tangent in a closure, when the colour of the strand that is closed
is dropped. -/
theorem horizontal_relabel_closure (hV : ∀ W, ¬ R V W)
    (T : RibbonDiagramB C (.of (V, true)) (.of (V, true))) :
    (relabel R T.closure.figure).horizontal =
      (fun p => squeeze true (squeeze false
        (Block.tube (fun _ => Block.lHalf) (squeeze false p)))) ''
          (relabel R T.figure).horizontal := by
  simp only [figure_closure, relabel_sup, relabel_map, Figure.horizontal_sup,
    Figure.horizontal_map_squeeze, Figure.horizontal_map_tube_const, Boundary.braidFigure,
    horizontal_relabel_arcFigure hV, horizontal_relabel_cylinder,
    horizontal_relabel_tubeFigure R _ Block.contDiff_fullTurn,
    horizontal_relabel_tubeFigure R _ (contDiff_cross _ _ _), image_empty, union_empty,
    empty_union, image_image]

end Closures

end RibbonDiagramB

end
