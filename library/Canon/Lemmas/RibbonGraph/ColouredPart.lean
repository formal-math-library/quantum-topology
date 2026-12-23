/-
Some ribbons of a diagram with colours of their own.
-/
import Canon.Lemmas.RibbonGraph.EraseRibbons

/-!
# Some ribbons of a diagram with colours of their own

Some ribbons of a ribbon diagram, with all coupons and the legs that they leave there, form a
diagram for every colouring in any category.

## Main definitions

* `RibbonGraphB.Diagram.Restriction.colouredFace`: the points where kept ribbons end.
* `RibbonGraphB.Diagram.Restriction.colouredDiagram`: the diagram of the kept ribbons.
* `RibbonGraphB.Diagram.Restriction.whole`: all ribbons.
-/

open CategoryTheory MonoidalCategory Set

universe v u v' u'

noncomputable section

namespace RibbonGraphB.Diagram.Restriction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V]
  {A B : Boundary C} {D : Diagram A B} (K : D.Restriction) (X : Fin K.num → V)

variable (D) in
/-- All ribbons of a diagram. -/
@[simps]
def whole : D.Restriction where
  num := D.graph.ribbons
  ι := id
  ι_injective := Function.injective_id
  legs := D.graph.legs
  legs_sublist c top := by simp
  mem_legs := id

/-- The points of a face where kept ribbons end, with the colours `X` of these ribbons. -/
def colouredFace (top : Bool) : Boundary V where
  pts := {a | ∃ a₀ ∈ (if top then B else A).pts, ∃ i e,
    D.strand (K.ι i) (level e) = (a₀.1.1, a₀.1.2, level top) ∧ a = (a₀.1, a₀.2.1, X i, a₀.2.2.2)}
  finite := by
    refine (((if top then B else A).finite.prod (finite_univ (α := Fin K.num))).image
      fun z => (z.1.1, z.1.2.1, X z.2, z.1.2.2.2)).subset ?_
    rintro _ ⟨a₀, h₀, i, -, -, rfl⟩
    exact ⟨(a₀, i), ⟨h₀, mem_univ _⟩, rfl⟩
  mem_openSquare := by
    rintro _ ⟨a₀, h₀, -, -, -, rfl⟩
    exact (if top then B else A).mem_openSquare a₀ h₀
  framing_ne_zero := by
    rintro _ ⟨a₀, h₀, -, -, -, rfl⟩
    exact (if top then B else A).framing_ne_zero a₀ h₀
  position_injective := by
    rintro _ ⟨a₀, h₀, i, e, hi, rfl⟩ _ ⟨a₁, h₁, i', e', hi', rfl⟩ h
    obtain rfl := (if top then B else A).position_injective _ h₀ _ h₁ h
    obtain rfl := K.ι_injective (D.strand_injective _ _ _ _ (level_mem_Icc e) (level_mem_Icc e')
      (hi.trans hi'.symm)).1
    rfl

/-- **The diagram of the kept ribbons**, with the colours `X` of the ribbons and `f` of the
coupons. -/
def colouredDiagram (f : ∀ c, K.graph.baseColour X c false ⟶ K.graph.baseColour X c true) :
    Diagram (K.colouredFace X false) (K.colouredFace X true) where
  graph := K.graph
  colouring := ⟨X, f⟩
  strand i := D.strand (K.ι i)
  framing i := D.framing (K.ι i)
  plaque := D.plaque
  boundary_covered top a ha := by
    have ha' : a ∈ (K.colouredFace X top).pts := by cases top <;> exact ha
    obtain ⟨a₀, h₀, i, e, hi, rfl⟩ := ha'
    obtain ⟨⟨ρ, e'⟩, hb, hρ⟩ := D.boundary_covered top a₀ h₀
    obtain ⟨rfl, h | ⟨h, -⟩⟩ := D.strand_injective ρ (K.ι i) _ _ (level_mem_Icc e')
      (level_mem_Icc e) (hρ.trans hi.symm)
    · obtain rfl : e' = e := level_injective h
      exact ⟨(i, e'), (K.isFree_iff (i, e')).2 hb, hi⟩
    · exact absurd (hb.1.symm.trans h) Bool.false_ne_true
  plaque_upward := D.plaque_upward
  strand_contDiff i := D.strand_contDiff (K.ι i)
  framing_contDiff i := D.framing_contDiff (K.ι i)
  plaque_contDiff := D.plaque_contDiff
  framing_independent i := D.framing_independent (K.ι i)
  plaque_immersion := D.plaque_immersion
  annular_periodic i := D.annular_periodic (K.ι i)
  strand_injective i i' s s' hs hs' h :=
    (D.strand_injective _ _ s s' hs hs' h).imp_left fun h => K.ι_injective h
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
    obtain ⟨top, a, ha, -, h2, h3⟩ := D.free_end _ ((K.isFree_iff b).1 hb)
    refine ⟨top, (a.1, a.2.1, X b.1, a.2.2.2), ?_, rfl, h2, h3⟩
    have : (a.1, a.2.1, X b.1, a.2.2.2) ∈ (K.colouredFace X top).pts :=
      ⟨a, ha, b.1, b.2, h3.1, rfl⟩
    cases top <;> exact this

/-- The points of the kept ribbons and of the coupons are points of the diagram. -/
theorem support_colouredDiagram_subset
    (f : ∀ c, K.graph.baseColour X c false ⟶ K.graph.baseColour X c true) :
    (K.colouredDiagram X f).support ⊆ D.support :=
  union_subset_union_left _ (iUnion_subset fun i => subset_iUnion_of_subset (K.ι i) subset_rfl)

end RibbonGraphB.Diagram.Restriction

end
