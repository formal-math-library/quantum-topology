/-
A diagram without some of its ribbons.
-/
import Canon.RibbonGraph.Meridian

/-!
# Erasing ribbons of a diagram

A choice of some of the ribbons of a ribbon diagram, with the legs that they leave on the coupons
and new colours of the coupons, gives a diagram: its curves and squares are those of the given
one, and its boundaries consist of the points where the kept ribbons end.

## Main definitions and results

* `RibbonGraphB.Diagram.Restriction D`: a choice of ribbons of `D` with legs and colours of the
  coupons.
* `RibbonGraphB.Diagram.Restriction.diagram`: the diagram of the kept ribbons.
* `RibbonGraphB.Diagram.Restriction.support_subset`,
  `RibbonGraphB.Diagram.Restriction.isMeridianDisc`: its points are points of `D`, and the
  meridian discs of a kept ribbon in `D` stay meridian discs.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A part of a list related element by element to a second list is related to a part of it. -/
theorem exists_sublist_forall₂ {α β : Type*} {R : α → β → Prop} {l' l : List α}
    (h : List.Sublist l' l) : ∀ {xs : List β}, List.Forall₂ R l xs →
      ∃ xs', List.Sublist xs' xs ∧ List.Forall₂ R l' xs' := by
  induction h with
  | slnil => intro xs hxs; exact ⟨[], List.nil_sublist _, List.Forall₂.nil⟩
  | cons a _ ih =>
    intro xs hxs
    cases hxs with
    | cons _ hxs =>
      obtain ⟨xs', h1, h2⟩ := ih hxs
      exact ⟨xs', h1.cons _, h2⟩
  | cons_cons a _ ih =>
    intro xs hxs
    cases hxs with
    | cons ha hxs =>
      obtain ⟨xs', h1, h2⟩ := ih hxs
      exact ⟨_, h1.cons_cons _, List.Forall₂.cons ha h2⟩

namespace Diagram

variable {A B : Boundary C}

/-- A choice of ribbons of the diagram `D`: an injection `ι` into its ribbons, for each base of a
coupon the legs that come from kept ribbons, in their order, and colours of the coupons for
these legs. -/
structure Restriction (D : Diagram A B) where
  /-- The number of kept ribbons. -/
  num : ℕ
  /-- The kept ribbons. -/
  ι : Fin num → Fin D.graph.ribbons
  ι_injective : Function.Injective ι
  /-- The kept legs of the coupons. -/
  legs (c : Fin D.graph.coupons) (top : Bool) : List (Fin num × Bool)
  legs_sublist (c : Fin D.graph.coupons) (top : Bool) :
    List.Sublist ((legs c top).map (Prod.map ι id)) (D.graph.legs c top)
  mem_legs {c : Fin D.graph.coupons} {top : Bool} {b : Fin num × Bool}
    (hb : (ι b.1, b.2) ∈ D.graph.legs c top) : b ∈ legs c top

namespace Restriction

variable {D : Diagram A B} (K : D.Restriction)

/-- A kept leg is a leg. -/
theorem mem_legs_iff {c : Fin D.graph.coupons} {top : Bool} {b : Fin K.num × Bool} :
    b ∈ K.legs c top ↔ (K.ι b.1, b.2) ∈ D.graph.legs c top :=
  ⟨fun h => (K.legs_sublist c top).subset (List.mem_map.2 ⟨b, h, rfl⟩), K.mem_legs⟩

/-- The ribbon graph of the kept ribbons. -/
def graph : RibbonGraphB where
  ribbons := K.num
  coupons := D.graph.coupons
  dir := D.graph.dir ∘ K.ι
  annular := D.graph.annular ∘ K.ι
  legs := K.legs
  legs_nodup c top := ((K.legs_sublist c top).nodup (D.graph.legs_nodup c top)).of_map _
  legs_disjoint c top c' top' h _ hb hb' :=
    D.graph.legs_disjoint c top c' top' h (K.mem_legs_iff.1 hb) (K.mem_legs_iff.1 hb')
  annular_not_leg ρ e c top h hb :=
    D.graph.annular_not_leg (K.ι ρ) e c top h (K.mem_legs_iff.1 hb)

/-- A base of a kept ribbon is free exactly when it is free in the diagram. -/
theorem isFree_iff (b : Fin K.num × Bool) :
    K.graph.IsFree b ↔ D.graph.IsFree (K.ι b.1, b.2) :=
  and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    not_congr K.mem_legs_iff

/-- The points of a face where kept ribbons end. -/
def face (top : Bool) : Boundary C where
  pts := {a ∈ (if top then B else A).pts | ∃ (i : Fin K.num) (e : Bool),
    D.strand (K.ι i) (level e) = (a.1.1, a.1.2, level top)}
  finite := (if top then B else A).finite.subset fun _ ha => ha.1
  mem_openSquare a ha := (if top then B else A).mem_openSquare a ha.1
  framing_ne_zero a ha := (if top then B else A).framing_ne_zero a ha.1
  position_injective a ha b hb h := (if top then B else A).position_injective a ha.1 b hb.1 h

/-- A point of a face where kept ribbons end is a point of the face of `D`. -/
theorem mem_of_mem_face {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ (K.face top).pts) : a ∈ (if top then B else A).pts :=
  ha.1

variable (f : ∀ c, K.graph.baseColour (fun i => D.colouring.ribbon (K.ι i)) c false ⟶
  K.graph.baseColour (fun i => D.colouring.ribbon (K.ι i)) c true)

/-- **The diagram of the kept ribbons**, with the colours `f` of the coupons. -/
def diagram : Diagram (K.face false) (K.face true) where
  graph := K.graph
  colouring := ⟨fun i => D.colouring.ribbon (K.ι i), f⟩
  strand i := D.strand (K.ι i)
  framing i := D.framing (K.ι i)
  plaque := D.plaque
  boundary_covered top a ha := by
    have ha' : a ∈ (K.face top).pts := by cases top <;> exact ha
    obtain ⟨hmem, i, e, he⟩ := ha'
    obtain ⟨⟨ρ, e'⟩, hfree, he'⟩ := D.boundary_covered top a hmem
    have hI : ∀ b : Bool, level b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [level]
    obtain ⟨rfl, h⟩ := D.strand_injective ρ (K.ι i) _ _ (hI e') (hI e) (he'.trans he.symm)
    have hee : e' = e := by
      rcases h with h | ⟨h, -⟩
      · cases e <;> cases e' <;> simp [level] at h ⊢
      · exact absurd (hfree.1.symm.trans h) Bool.false_ne_true
    exact ⟨(i, e), (K.isFree_iff (i, e)).2 (hee ▸ hfree), he⟩
  plaque_upward := D.plaque_upward
  strand_contDiff i := D.strand_contDiff (K.ι i)
  framing_contDiff i := D.framing_contDiff (K.ι i)
  plaque_contDiff := D.plaque_contDiff
  framing_independent i := D.framing_independent (K.ι i)
  plaque_immersion := D.plaque_immersion
  annular_periodic i := D.annular_periodic (K.ι i)
  strand_injective i i' s s' hs hs' h := by
    obtain ⟨h1, h2⟩ := D.strand_injective _ _ s s' hs hs' h
    exact ⟨K.ι_injective h1, h2⟩
  plaque_injective := D.plaque_injective
  strand_plaque i c s q hs hq h := by
    obtain ⟨e, top, h1, h2⟩ := D.strand_plaque (K.ι i) c s q hs hq h
    exact ⟨e, top, K.mem_legs (b := (i, e)) h1, h2⟩
  legs_attached c top := by
    obtain ⟨xs, hsort, hxs, h⟩ := D.legs_attached c top
    obtain ⟨xs', hsub, h'⟩ := exists_sublist_forall₂ (K.legs_sublist c top) h
    exact ⟨xs', (List.sortedLT_iff_pairwise.1 hsort |>.sublist hsub).sortedLT,
      fun x hx => hxs x (hsub.subset hx), List.forall₂_map_left_iff.1 h'⟩
  strand_mem_openCube i s hs h := D.strand_mem_openCube (K.ι i) s hs fun e he =>
    h e ((K.isFree_iff (i, e)).2 he)
  plaque_mem_openCube := D.plaque_mem_openCube
  free_end b hb := by
    obtain ⟨top, a, ha, h1, h2, h3⟩ := D.free_end _ ((K.isFree_iff b).1 hb)
    refine ⟨top, a, ?_, h1, h2, h3⟩
    have ha' : a ∈ (K.face top).pts := ⟨ha, b.1, b.2, h3.1⟩
    cases top <;> exact ha'

/-- The points of the kept ribbons and of the coupons are points of the diagram. -/
theorem support_subset : (K.diagram f).support ⊆ D.support :=
  union_subset_union_left _ (iUnion_subset fun i => subset_iUnion_of_subset (K.ι i) subset_rfl)

/-- A meridian disc of a kept ribbon in `D` is one in the diagram of the kept ribbons. -/
theorem isMeridianDisc {i : Fin K.num} {p u v : ℝ × ℝ × ℝ}
    (h : D.IsMeridianDisc (K.ι i) p u v) : (K.diagram f).IsMeridianDisc i p u v := by
  obtain ⟨s, hs, hp, hmeet, hdet⟩ := h
  exact ⟨s, hs, hp, fun x y hxy hm => hmeet x y hxy (K.support_subset f hm), hdet⟩

end Restriction

end Diagram

end RibbonGraphB
