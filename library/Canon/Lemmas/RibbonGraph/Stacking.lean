/-
Diagrams of vertical ribbons exist, and stacking of ribbon diagrams is well defined on
isomorphism classes.
-/
import Canon.Lemmas.RibbonGraph.StackIsotopy

/-!
# Vertical ribbons, and stacking and isomorphism of ribbon diagrams

Over every boundary there is a diagram of vertical ribbons, and any two of them are isomorphic.
Two stacks of the same two diagrams are isomorphic, and stacks of isomorphic diagrams are
isomorphic. Hence stacking is an operation on isomorphism classes of diagrams.

## Main results

* `RibbonGraphB.Boundary.cylinderDiagram`, `RibbonGraphB.Boundary.exists_isVertical`: the diagram
  of vertical ribbons over a boundary.
* `RibbonGraphB.Diagram.IsVertical.isomorphic`: two diagrams of vertical ribbons over the same
  boundary are isomorphic.
* `RibbonGraphB.Diagram.IsStack.isomorphic`: two stacks of the same diagrams are isomorphic.
* `RibbonGraphB.Diagram.Isomorphic.stack_left`, `RibbonGraphB.Diagram.Isomorphic.stack_right`:
  stacking respects isomorphism in each of the two diagrams.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Topology ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-! ### The diagram of vertical ribbons over a boundary -/

namespace Boundary

variable (A : Boundary C)

/-- The points of a boundary, numbered. -/
def nthPoint (r : Fin (Nat.card A.pts)) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
  haveI := A.finite.to_subtype
  ((Finite.equivFin A.pts).symm r : A.pts)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem nthPoint_mem (r : Fin (Nat.card A.pts)) : A.nthPoint r ∈ A.pts :=
  Subtype.property _

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem nthPoint_injective : Function.Injective A.nthPoint := by
  intro r r' h
  have := A.finite.to_subtype
  exact (Finite.equivFin A.pts).symm.injective (Subtype.ext h)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem exists_nthPoint {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ A.pts) :
    ∃ r, A.nthPoint r = a := by
  have := A.finite.to_subtype
  refine ⟨Finite.equivFin A.pts ⟨a, ha⟩, ?_⟩
  unfold nthPoint
  rw [Equiv.symm_apply_apply]

/-- The diagram of vertical ribbons over the points of a boundary: over each point the vertical
segment through the cube, with the colour, the framing and the direction of the point. -/
def cylinderDiagram : Diagram A A where
  graph :=
    { ribbons := Nat.card A.pts
      coupons := 0
      dir := fun r => (A.nthPoint r).2.2.2
      annular := fun _ => false
      legs := fun c => c.elim0
      legs_nodup := fun c => c.elim0
      legs_disjoint := fun c => c.elim0
      annular_not_leg := fun _ _ c => c.elim0 }
  colouring := ⟨fun r => (A.nthPoint r).2.2.1, fun c => c.elim0⟩
  strand := fun r => vsegment (A.nthPoint r).1 0 1
  framing := fun r _ => ((A.nthPoint r).2.1.1, (A.nthPoint r).2.1.2, 0)
  plaque := fun c => c.elim0
  boundary_covered := by
    intro top a ha
    have ha' : a ∈ A.pts := by cases top <;> exact ha
    obtain ⟨r, rfl⟩ := A.exists_nthPoint ha'
    refine ⟨(r, top), ⟨rfl, fun c => c.elim0⟩, ?_⟩
    show vsegment (A.nthPoint r).1 0 1 (level top) = _
    rw [vsegment_level]
    cases top <;> rfl
  plaque_upward := fun c => c.elim0
  strand_contDiff := fun r => contDiff_vsegment (A.nthPoint r).1 0 1
  framing_contDiff := fun _ => contDiff_const
  plaque_contDiff := fun c => c.elim0
  framing_independent := by
    intro r s _
    rw [deriv_vsegment]
    exact linearIndependent_vertical (A.framing_ne_zero _ (A.nthPoint_mem r)) (by norm_num)
  plaque_immersion := fun c => c.elim0
  annular_periodic := by
    intro r hr
    exact absurd hr (by simp)
  strand_injective := by
    intro r r' s s' _ _ h
    have h1 : (A.nthPoint r).1 = (A.nthPoint r').1 := by
      have e1 := congrArg Prod.fst h
      have e2 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) h
      exact Prod.ext e1 e2
    have h2 : r = r' := A.nthPoint_injective
      (A.position_injective _ (A.nthPoint_mem r) _ (A.nthPoint_mem r') h1)
    subst h2
    exact ⟨rfl, Or.inl (vsegment_injective _ (by norm_num) h)⟩
  plaque_injective := fun c => c.elim0
  strand_plaque := fun _ c => c.elim0
  legs_attached := fun c => c.elim0
  strand_mem_openCube := by
    intro r s hs h
    have h0 : s ≠ 0 := h false ⟨rfl, fun c => c.elim0⟩
    have h1 : s ≠ 1 := h true ⟨rfl, fun c => c.elim0⟩
    exact vsegment_mem_openCube (A.mem_openSquare _ (A.nthPoint_mem r)) (by simp) (by simp)
      (by norm_num) ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 h1⟩
  plaque_mem_openCube := fun c => c.elim0
  free_end := by
    rintro ⟨r, e⟩ -
    refine ⟨e, A.nthPoint r, by cases e <;> exact A.nthPoint_mem r, rfl, ?_, ?_⟩
    · show (A.nthPoint r).2.2.2 = ((e == (A.nthPoint r).2.2.2) == e)
      cases e <;> cases (A.nthPoint r).2.2.2 <;> rfl
    · exact isVerticalEnd_vsegment _ _ 0 1 e e (by cases e <;> rfl)

/-- The figure of the diagram of vertical ribbons is the figure of vertical ribbons. -/
theorem figure_cylinderDiagram : A.cylinderDiagram.figure = A.cylinder := by
  refine Prod.ext ?_ ?_
  · ext z
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨A.nthPoint r, A.nthPoint_mem r, s, hs, a, ha, b, hb, c, ?_⟩
      show (vsegment (A.nthPoint r).1 0 1 s,
        (a * outward (A.nthPoint r).2.2.2) • deriv (vsegment (A.nthPoint r).1 0 1) s,
        b • (((A.nthPoint r).2.1.1, (A.nthPoint r).2.1.2, (0 : ℝ)) : ℝ × ℝ × ℝ) +
          c • deriv (vsegment (A.nthPoint r).1 0 1) s, (A.nthPoint r).2.2.1) = _
      rw [deriv_vsegment]
      simp [vsegment]
    · rintro ⟨a', ha', t, ht, x, hx, y, hy, w, rfl⟩
      obtain ⟨r, rfl⟩ := A.exists_nthPoint ha'
      refine ⟨r, t, ht, x, hx, y, hy, w, ?_⟩
      show _ = (vsegment (A.nthPoint r).1 0 1 t,
        (x * outward (A.nthPoint r).2.2.2) • deriv (vsegment (A.nthPoint r).1 0 1) t,
        y • (((A.nthPoint r).2.1.1, (A.nthPoint r).2.1.2, (0 : ℝ)) : ℝ × ℝ × ℝ) +
          w • deriv (vsegment (A.nthPoint r).1 0 1) t, (A.nthPoint r).2.2.1)
      rw [deriv_vsegment]
      simp [vsegment]
  · ext z
    simp only [Diagram.figure, Diagram.couponFigure, mem_range, Boundary.cylinder,
      mem_empty_iff_false, iff_false]
    rintro ⟨c, -⟩
    exact c.elim0

/-- The diagram of vertical ribbons over a boundary consists of vertical ribbons. -/
theorem isVertical_cylinderDiagram : A.cylinderDiagram.IsVertical :=
  A.figure_cylinderDiagram

/-- Over every boundary there is a diagram of vertical ribbons. -/
theorem exists_isVertical : ∃ E : Diagram A A, E.IsVertical :=
  ⟨A.cylinderDiagram, A.isVertical_cylinderDiagram⟩

end Boundary

/-- Two diagrams of vertical ribbons over the same boundary are isomorphic: they have the same
figure. -/
theorem Diagram.IsVertical.isomorphic {A : Boundary C} {E E' : Diagram A A} (h : E.IsVertical)
    (h' : E'.IsVertical) : E.Isomorphic E' :=
  Relation.EqvGen.rel _ _ (Diagram.isotopic_of_figure_eq (h'.trans h.symm))

/-! ### Stacking of isomorphism classes -/

namespace Diagram

variable {A B D : Boundary C}

/-- Two stacks of the same two diagrams are isomorphic: they have the same figure. -/
theorem IsStack.isomorphic {F : Diagram A B} {G : Diagram B D} {S S' : Diagram A D}
    (h : F.IsStack G S) (h' : F.IsStack G S') : S.Isomorphic S' :=
  Relation.EqvGen.rel _ _
    (isotopic_of_figure_eq (Prod.ext (h'.1.trans h.1.symm) (h'.2.trans h.2.symm)))

/-- Stacking respects isomorphism of the lower diagram. -/
theorem Isomorphic.stack_left {F F' : Diagram A B} {G : Diagram B D} (h : F.Isomorphic F') :
    ∀ {S S' : Diagram A D}, F.IsStack G S → F'.IsStack G S' → S.Isomorphic S' := by
  have h' : Relation.EqvGen IsotopicB F F' := h
  clear h
  induction h' with
  | rel F F' h =>
    intro S S' hS hS'
    exact Relation.EqvGen.rel _ _ (h.stack_left hS hS')
  | refl F =>
    intro S S' hS hS'
    exact hS.isomorphic hS'
  | symm F F' _ ih =>
    intro S S' hS hS'
    exact Relation.EqvGen.symm _ _ (ih hS' hS)
  | trans F F₁ F₂ _ _ ih₁ ih₂ =>
    intro S S' hS hS'
    obtain ⟨S₁, hS₁⟩ := F₁.exists_isStack G
    exact Relation.EqvGen.trans _ _ _ (ih₁ hS hS₁) (ih₂ hS₁ hS')

/-- Stacking respects isomorphism of the upper diagram. -/
theorem Isomorphic.stack_right {F : Diagram A B} {G G' : Diagram B D} (h : G.Isomorphic G') :
    ∀ {S S' : Diagram A D}, F.IsStack G S → F.IsStack G' S' → S.Isomorphic S' := by
  have h' : Relation.EqvGen IsotopicB G G' := h
  clear h
  induction h' with
  | rel G G' h =>
    intro S S' hS hS'
    exact Relation.EqvGen.rel _ _ (h.stack_right hS hS')
  | refl G =>
    intro S S' hS hS'
    exact hS.isomorphic hS'
  | symm G G' _ ih =>
    intro S S' hS hS'
    exact Relation.EqvGen.symm _ _ (ih hS' hS)
  | trans G G₁ G₂ _ _ ih₁ ih₂ =>
    intro S S' hS hS'
    obtain ⟨S₁, hS₁⟩ := F.exists_isStack G₁
    exact Relation.EqvGen.trans _ _ _ (ih₁ hS hS₁) (ih₂ hS₁ hS')

end Diagram

end RibbonGraphB

end
