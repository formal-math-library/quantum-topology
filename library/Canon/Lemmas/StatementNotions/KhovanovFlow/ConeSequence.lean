/-
Cofibre sequences of mapping cones.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.ConeSpace
import Canon.Lemmas.Topology.SuspensionHomotopy

/-!
# Cofibre sequences of mapping cones

For a pointed map `f : X → Y` of compact Hausdorff spaces, the space `Y`, the reduced mapping
cone of `f` and the reduced suspension of `X` form a cofibre sequence.  A map of cofibre sequences
induces a cofibre sequence of mapping cones.

## Main definitions

* `StatementNotions.KhovanovFlow.cone f`: the reduced mapping cone of a pointed map.
* `StatementNotions.KhovanovFlow.coneMap`: the map of mapping cones given by a commutative square.

## Main results

* `StatementNotions.KhovanovFlow.isCofibreSequence_coneIncl`: the cofibre sequence of a map.
* `StatementNotions.KhovanovFlow.isCofibreSequence_coneMap`: the cofibre sequence of mapping cones.
-/

universe u

open Set Topology unitInterval CategoryTheory

namespace StatementNotions.KhovanovFlow

open Topology.MappingCone

variable {X Y Z W : PointedTopCat.{u}}

/-- The reduced mapping cone of a pointed map, as a pointed space. -/
def cone (f : X ⟶ Y) : PointedTopCat.{u} :=
  PointedTopCat.of (MappingCone f.right.hom X.pt Y.pt) (MappingCone.base _ _ _)

/-- The mapping cone of a map between compact spaces is compact. -/
instance compactSpace_cone (f : X ⟶ Y) [CompactSpace X.right] [CompactSpace Y.right] :
    CompactSpace (cone f).right :=
  compactSpace_mappingCone

/-- The mapping cone of a map between compact Hausdorff spaces is a Hausdorff space. -/
instance t2Space_cone (f : X ⟶ Y) [CompactSpace X.right] [CompactSpace Y.right] [T2Space X.right]
    [T2Space Y.right] : T2Space (cone f).right :=
  t2Space_mappingCone f.right.hom.continuous (PointedTopCat.hom_pt f)

/-- The inclusion of the target in the mapping cone. -/
def coneIncl (f : X ⟶ Y) : Y ⟶ cone f :=
  Under.homMk (TopCat.ofHom (inclMap _ _ _)) (by ext ⟨⟩; rfl)

/-- The map of mapping cones given by a commutative square of pointed maps. -/
def coneMap (f : X ⟶ Y) (g : Z ⟶ W) (a : X ⟶ Z) (b : Y ⟶ W) (h : a ≫ g = f ≫ b) :
    cone f ⟶ cone g :=
  Under.homMk (TopCat.ofHom ⟨MappingCone.lift
      (fun p => cell g.right.hom Z.pt W.pt (a.right.hom p.1, p.2))
      (fun y => incl g.right.hom Z.pt W.pt (b.right.hom y))
      (fun x => (cell_zero _).trans
        (congrArg (incl g.right.hom Z.pt W.pt) (ConcreteCategory.congr_hom
          (congrArg (fun k : X ⟶ W => k.right) h) x)))
      (fun x => (cell_one _).trans
        (congrArg (incl g.right.hom Z.pt W.pt) (PointedTopCat.hom_pt b).symm))
      (fun t => by
        rw [PointedTopCat.hom_pt, PointedTopCat.hom_pt]
        exact cell_pt t),
    continuous_lift (continuous_cell.comp
      ((a.right.hom.continuous.comp continuous_fst).prodMk continuous_snd))
      (continuous_incl.comp b.right.hom.continuous) _ _ _⟩)
    (by
      ext ⟨⟩
      exact congrArg (incl g.right.hom Z.pt W.pt) (PointedTopCat.hom_pt b))

/-- The projection of the mapping cone of a map onto the reduced suspension of its source. -/
def coneProj (f : X ⟶ Y) : cone f ⟶ PointedTopCat.suspension.obj X :=
  Under.homMk (TopCat.ofHom ⟨MappingCone.lift
      (fun p => (Quot.mk _ p : (PointedTopCat.suspension.obj X).right))
      (fun _ => (PointedTopCat.suspension.obj X).pt)
      (fun x => (PointedTopCat.suspension_mk_eq_pt_iff X _).2 (Or.inr (Or.inl rfl)))
      (fun x => (PointedTopCat.suspension_mk_eq_pt_iff X _).2 (Or.inr (Or.inr rfl)))
      (fun t => (PointedTopCat.suspension_mk_eq_pt_iff X _).2 (Or.inl rfl)),
    continuous_lift continuous_quot_mk continuous_const _ _ _⟩)
    (by ext ⟨⟩; rfl)

/-- The points of the cylinder over `X` that lie in the target of the mapping cone form a cofibred
subset, if the base point of `X` is cofibred. -/
theorem cofibred_boundary {X : Type u} [TopologicalSpace X] {x₀ : X} (h : Cofibred ({x₀} : Set X)) :
    Cofibred (boundary x₀) := by
  have e : boundary x₀ = (univ : Set X) ×ˢ ({0, 1} : Set I) ∪ {x₀} ×ˢ (univ : Set I) := by
    ext ⟨x, t⟩
    simp only [boundary, mem_ofPred_eq, mem_union, mem_prod, mem_univ, true_and, and_true,
      mem_insert_iff, mem_singleton_iff, or_assoc]
  rw [e]
  exact h.prod cofibred_endpoints

/-- A point of the cylinder that is collapsed in the suspension lies in the target of the mapping
cone. -/
theorem mem_range_incl_of_collapsed (f : X ⟶ Y) {p : X.right × I}
    (hp : PointedTopCat.SuspensionCollapsed X.pt p) :
    cell f.right.hom X.pt Y.pt p ∈ range (coneIncl f).right.hom := by
  obtain ⟨y, hy⟩ := exists_cell_eq_incl (g := f.right.hom) (y₀ := Y.pt)
    (show p ∈ boundary X.pt from hp.elim (fun h => Or.inr (Or.inr h))
      fun h => h.elim Or.inl fun h => Or.inr (Or.inl h))
  exact ⟨y, hy.symm⟩

/-- **The cofibre sequence of a map.**  For a pointed map `f : X → Y` of compact Hausdorff spaces
such that the base point of `X` is cofibred, the inclusion of `Y` in the mapping cone of `f` and
the projection of the mapping cone onto the suspension of `X` form a cofibre sequence. -/
theorem isCofibreSequence_coneIncl (f : X ⟶ Y) [CompactSpace X.right] [CompactSpace Y.right]
    [T2Space X.right] [T2Space Y.right] (hX : Cofibred ({X.pt} : Set X.right)) :
    IsCofibreSequence (coneIncl f).right.hom (coneProj f).right.hom where
  isEmbedding := (isClosedEmbedding_incl (PointedTopCat.hom_pt f) f.right.hom.continuous
    isClosed_singleton).isEmbedding
  map_pt := rfl
  cofibred := by
    have : CompactSpace (range (coneIncl f).right.hom) :=
      isCompact_iff_compactSpace.1 (isCompact_range (coneIncl f).right.hom.continuous)
    refine (cofibred_boundary hX).of_attach (cellMap f.right.hom X.pt Y.pt) ?_ ?_ ?_
    · refine IsQuotientMap.of_surjective_continuous ?_
        (continuous_subtype_val.sumElim (cellMap f.right.hom X.pt Y.pt).continuous)
      intro z
      induction z using MappingCone.ind with
      | hcell p => exact ⟨Sum.inr p, rfl⟩
      | hincl y => exact ⟨Sum.inl ⟨_, y, rfl⟩, rfl⟩
    · intro p
      exact Set.ext_iff.1 (preimage_cell_range_incl (PointedTopCat.hom_pt f)) p
    · intro p q h
      exact eq_or_mem_boundary_of_cell_eq_cell h
  isCollapse := by
    refine ⟨IsQuotientMap.of_comp (f := cell f.right.hom X.pt Y.pt) continuous_cell
      (coneProj f).right.hom.continuous isQuotientMap_quot_mk, fun z z' => ⟨fun h => ?_, ?_⟩⟩
    · induction z using MappingCone.ind with
      | hcell p =>
        induction z' using MappingCone.ind with
        | hcell q =>
          rcases (PointedTopCat.suspension_mk_eq_mk_iff X p q).1 h with rfl | ⟨hp, hq⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨mem_range_incl_of_collapsed f hp, mem_range_incl_of_collapsed f hq⟩
        | hincl y =>
          exact Or.inr ⟨mem_range_incl_of_collapsed f
            ((PointedTopCat.suspension_mk_eq_pt_iff X p).1 h), ⟨y, rfl⟩⟩
      | hincl y =>
        induction z' using MappingCone.ind with
        | hcell q =>
          exact Or.inr ⟨⟨y, rfl⟩, mem_range_incl_of_collapsed f
            ((PointedTopCat.suspension_mk_eq_pt_iff X q).1 h.symm)⟩
        | hincl y' => exact Or.inr ⟨⟨y, rfl⟩, ⟨y', rfl⟩⟩
    · rintro (rfl | ⟨⟨y, rfl⟩, ⟨y', rfl⟩⟩)
      · rfl
      · rfl
  collapse_pt := rfl
  isClosed_pt := isClosed_singleton

section Sequence

variable {P Q R P' Q' R' : PointedTopCat.{u}} {i : P ⟶ Q} {c : Q ⟶ R} {i' : P' ⟶ Q'} {c' : Q' ⟶ R'}

/-- A point of the first mapping cone that is mapped to a point of the target of the second comes
from a point of the target of the first. -/
theorem exists_eq_incl_of_coneMap_eq (f : P ⟶ P') (g : Q ⟶ Q') (h : i ≫ g = f ≫ i')
    (hi : Function.Injective i.right.hom) {z : (cone f).right} {y : Q'.right}
    (hz : (coneMap f g i i' h).right.hom z = incl g.right.hom Q.pt Q'.pt y) :
    ∃ y', z = incl f.right.hom P.pt P'.pt y' ∧ i'.right.hom y' = y := by
  have hsq : ∀ x, g.right.hom (i.right.hom x) = i'.right.hom (f.right.hom x) := fun x =>
    ConcreteCategory.congr_hom (congrArg (fun k : P ⟶ Q' => k.right) h) x
  induction z using MappingCone.ind with
  | hcell p =>
    obtain ⟨x, t⟩ := p
    rcases (cell_eq_incl_iff (PointedTopCat.hom_pt g) _ y).1 hz with ⟨ht, hx⟩ | ⟨ht | hx, hy⟩
    · have ht' : t = 0 := ht
      subst ht'
      exact ⟨f.right.hom x, cell_zero x, (hsq x).symm.trans hx⟩
    · have ht' : t = 1 := ht
      subst ht'
      exact ⟨P'.pt, cell_one x, (PointedTopCat.hom_pt i').trans hy.symm⟩
    · have hx' : x = P.pt := hi ((show i.right.hom x = Q.pt from hx).trans
        (PointedTopCat.hom_pt i).symm)
      subst hx'
      exact ⟨P'.pt, cell_pt t, (PointedTopCat.hom_pt i').trans hy.symm⟩
  | hincl y' => exact ⟨y', rfl, incl_injective (PointedTopCat.hom_pt g) hz⟩

/-- The map of mapping cones of two injective maps is injective. -/
theorem injective_coneMap (f : P ⟶ P') (g : Q ⟶ Q') (h : i ≫ g = f ≫ i')
    (hi : Function.Injective i.right.hom) (hi' : Function.Injective i'.right.hom) :
    Function.Injective (coneMap f g i i' h).right.hom := by
  have key : ∀ {z z' : (cone f).right} {y : Q'.right},
      (coneMap f g i i' h).right.hom z = incl g.right.hom Q.pt Q'.pt y →
      (coneMap f g i i' h).right.hom z' = incl g.right.hom Q.pt Q'.pt y → z = z' := by
    intro z z' y hz hz'
    obtain ⟨y₁, rfl, hy₁⟩ := exists_eq_incl_of_coneMap_eq f g h hi hz
    obtain ⟨y₂, rfl, hy₂⟩ := exists_eq_incl_of_coneMap_eq f g h hi hz'
    rw [hi' (hy₁.trans hy₂.symm)]
  intro z z' hzz
  induction z using MappingCone.ind with
  | hincl y => exact key (z := incl f.right.hom P.pt P'.pt y) rfl hzz.symm
  | hcell p =>
    induction z' using MappingCone.ind with
    | hincl y => exact key (z' := incl f.right.hom P.pt P'.pt y) hzz rfl
    | hcell q =>
      rcases eq_or_mem_boundary_of_cell_eq_cell hzz with e | ⟨hp, -⟩
      · rw [Prod.ext (hi (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2]
      · obtain ⟨y, hy⟩ := exists_cell_eq_incl (g := g.right.hom) (y₀ := Q'.pt) hp
        exact key (y := y) hy (hzz.symm.trans hy)

/-- A point of the middle mapping cone that is mapped to a point of the target of the third comes
from a point of its target, or it lies in the image of the first mapping cone and is mapped to the
base point. -/
theorem exists_eq_incl_or_mem_range (hc : IsCofibreSequence i.right.hom c.right.hom)
    (f : P ⟶ P') (g : Q ⟶ Q') (k : R ⟶ R') (h : i ≫ g = f ≫ i') (h' : c ≫ k = g ≫ c')
    {z : (cone g).right} {r : R'.right}
    (hz : (coneMap g k c c' h').right.hom z = incl k.right.hom R.pt R'.pt r) :
    (∃ y, z = incl g.right.hom Q.pt Q'.pt y ∧ c'.right.hom y = r) ∨
      (z ∈ range (coneMap f g i i' h).right.hom ∧ r = R'.pt) := by
  have hsq : ∀ x, k.right.hom (c.right.hom x) = c'.right.hom (g.right.hom x) := fun x =>
    ConcreteCategory.congr_hom (congrArg (fun m : Q ⟶ R' => m.right) h') x
  induction z using MappingCone.ind with
  | hcell p =>
    obtain ⟨x, t⟩ := p
    rcases (cell_eq_incl_iff (PointedTopCat.hom_pt k) _ r).1 hz with ⟨ht, hx⟩ | ⟨ht | hx, hr⟩
    · have ht' : t = 0 := ht
      subst ht'
      exact Or.inl ⟨g.right.hom x, cell_zero x, (hsq x).symm.trans hx⟩
    · have ht' : t = 1 := ht
      subst ht'
      exact Or.inl ⟨Q'.pt, cell_one x, (PointedTopCat.hom_pt c').trans hr.symm⟩
    · obtain ⟨x', rfl⟩ := hc.isCollapse.mem_of_eq ⟨P.pt, PointedTopCat.hom_pt i⟩
        ((show c.right.hom x = R.pt from hx).trans (PointedTopCat.hom_pt c).symm)
      exact Or.inr ⟨⟨cell f.right.hom P.pt P'.pt (x', t), rfl⟩, hr⟩
  | hincl y => exact Or.inl ⟨y, rfl, incl_injective (PointedTopCat.hom_pt k) hz⟩

/-- The image of the first mapping cone is mapped to the base point of the third. -/
theorem coneMap_coneMap (hc : IsCofibreSequence i.right.hom c.right.hom)
    (hc' : IsCofibreSequence i'.right.hom c'.right.hom)
    (f : P ⟶ P') (g : Q ⟶ Q') (k : R ⟶ R') (h : i ≫ g = f ≫ i') (h' : c ≫ k = g ≫ c')
    (z : (cone f).right) :
    (coneMap g k c c' h').right.hom ((coneMap f g i i' h).right.hom z) = (cone k).pt := by
  induction z using MappingCone.ind with
  | hcell p =>
    obtain ⟨x, t⟩ := p
    have e : c.right.hom (i.right.hom x) = R.pt :=
      (hc.isCollapse.eq_of_mem ⟨x, rfl⟩ ⟨P.pt, rfl⟩).trans
        ((congrArg c.right.hom (PointedTopCat.hom_pt i)).trans (PointedTopCat.hom_pt c))
    exact (congrArg (fun y => cell k.right.hom R.pt R'.pt (y, t)) e).trans (cell_pt t)
  | hincl y =>
    have e : c'.right.hom (i'.right.hom y) = R'.pt :=
      (hc'.isCollapse.eq_of_mem ⟨y, rfl⟩ ⟨P'.pt, rfl⟩).trans
        ((congrArg c'.right.hom (PointedTopCat.hom_pt i')).trans (PointedTopCat.hom_pt c'))
    exact congrArg (incl k.right.hom R.pt R'.pt) e

/-- The third mapping cone is the quotient of the second by the image of the first: the fibres. -/
theorem coneMap_eq_iff (hc : IsCofibreSequence i.right.hom c.right.hom)
    (hc' : IsCofibreSequence i'.right.hom c'.right.hom)
    (f : P ⟶ P') (g : Q ⟶ Q') (k : R ⟶ R') (h : i ≫ g = f ≫ i') (h' : c ≫ k = g ≫ c')
    (z z' : (cone g).right) :
    (coneMap g k c c' h').right.hom z = (coneMap g k c c' h').right.hom z' ↔
      z = z' ∨ (z ∈ range (coneMap f g i i' h).right.hom ∧
        z' ∈ range (coneMap f g i i' h).right.hom) := by
  have hincl : ∀ y ∈ range i'.right.hom, incl g.right.hom Q.pt Q'.pt y ∈
      range (coneMap f g i i' h).right.hom := by
    rintro _ ⟨y, rfl⟩
    exact ⟨incl f.right.hom P.pt P'.pt y, rfl⟩
  have hpt : ∀ y, c'.right.hom y = R'.pt → y ∈ range i'.right.hom := fun y hy =>
    hc'.isCollapse.mem_of_eq ⟨P'.pt, PointedTopCat.hom_pt i'⟩
      (hy.trans (PointedTopCat.hom_pt c').symm)
  have key : ∀ {z z' : (cone g).right} {r : R'.right},
      (coneMap g k c c' h').right.hom z = incl k.right.hom R.pt R'.pt r →
      (coneMap g k c c' h').right.hom z' = incl k.right.hom R.pt R'.pt r →
      z = z' ∨ (z ∈ range (coneMap f g i i' h).right.hom ∧
        z' ∈ range (coneMap f g i i' h).right.hom) := by
    intro z z' r hz hz'
    rcases exists_eq_incl_or_mem_range hc f g k h h' hz with ⟨y₁, rfl, hy₁⟩ | ⟨hz₁, hr⟩
    · rcases exists_eq_incl_or_mem_range hc f g k h h' hz' with ⟨y₂, rfl, hy₂⟩ | ⟨hz₂, hr⟩
      · rcases (hc'.isCollapse.2 y₁ y₂).1 (hy₁.trans hy₂.symm) with rfl | ⟨h₁, h₂⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hincl _ h₁, hincl _ h₂⟩
      · exact Or.inr ⟨hincl _ (hpt _ (hy₁.trans hr)), hz₂⟩
    · rcases exists_eq_incl_or_mem_range hc f g k h h' hz' with ⟨y₂, rfl, hy₂⟩ | ⟨hz₂, -⟩
      · exact Or.inr ⟨hz₁, hincl _ (hpt _ (hy₂.trans hr))⟩
      · exact Or.inr ⟨hz₁, hz₂⟩
  constructor
  · intro hzz
    induction z using MappingCone.ind with
    | hincl y => exact key (z := incl g.right.hom Q.pt Q'.pt y) rfl hzz.symm
    | hcell p =>
      induction z' using MappingCone.ind with
      | hincl y => exact key (z' := incl g.right.hom Q.pt Q'.pt y) hzz rfl
      | hcell q =>
        rcases eq_or_mem_boundary_of_cell_eq_cell hzz with e | ⟨hp, -⟩
        · obtain ⟨x, t⟩ := p
          obtain ⟨x', t'⟩ := q
          have ht : t = t' := (Prod.ext_iff.1 e).2
          subst ht
          rcases (hc.isCollapse.2 x x').1 (Prod.ext_iff.1 e).1 with rfl | ⟨⟨a, rfl⟩, ⟨a', rfl⟩⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨cell f.right.hom P.pt P'.pt (a, t), rfl⟩,
              ⟨cell f.right.hom P.pt P'.pt (a', t), rfl⟩⟩
        · obtain ⟨y, hy⟩ := exists_cell_eq_incl (g := k.right.hom) (y₀ := R'.pt) hp
          exact key (r := y) hy (hzz.symm.trans hy)
  · rintro (rfl | ⟨⟨a, rfl⟩, ⟨a', rfl⟩⟩)
    · rfl
    · rw [coneMap_coneMap hc hc' f g k h h', coneMap_coneMap hc hc' f g k h h']

/-- The part of the mapping cone of `g : Q → Q'` over a cofibred subspace of `Q`, together with
`Q'`, is cofibred. -/
theorem cofibred_coneUnion (hc : IsCofibreSequence i.right.hom c.right.hom) (g : Q ⟶ Q')
    [CompactSpace P.right] [CompactSpace Q.right] [CompactSpace Q'.right] [T2Space Q.right]
    [T2Space Q'.right] :
    Cofibred (range (coneIncl g).right.hom ∪
      range fun p : P.right × I => cell g.right.hom Q.pt Q'.pt (i.right.hom p.1, p.2)) := by
  have hb : boundary Q.pt ⊆ (univ : Set Q.right) ×ˢ ({0, 1} : Set I) ∪
      range i.right.hom ×ˢ (univ : Set I) := by
    rintro ⟨x, t⟩ (h | h | h)
    · exact Or.inl ⟨mem_univ _, Or.inl h⟩
    · exact Or.inl ⟨mem_univ _, Or.inr h⟩
    · exact Or.inr ⟨⟨P.pt, (PointedTopCat.hom_pt i).trans (show x = Q.pt from h).symm⟩, mem_univ _⟩
  have hcont : Continuous fun p : P.right × I =>
      cell g.right.hom Q.pt Q'.pt (i.right.hom p.1, p.2) :=
    continuous_cell.comp ((i.right.hom.continuous.comp continuous_fst).prodMk continuous_snd)
  have : CompactSpace ↥(range (coneIncl g).right.hom ∪
      range fun p : P.right × I => cell g.right.hom Q.pt Q'.pt (i.right.hom p.1, p.2)) :=
    isCompact_iff_compactSpace.1
      ((isCompact_range (coneIncl g).right.hom.continuous).union (isCompact_range hcont))
  refine (hc.cofibred.prod cofibred_endpoints).of_attach (cellMap g.right.hom Q.pt Q'.pt) ?_ ?_ ?_
  · refine IsQuotientMap.of_surjective_continuous ?_
      (continuous_subtype_val.sumElim (cellMap g.right.hom Q.pt Q'.pt).continuous)
    intro z
    induction z using MappingCone.ind with
    | hcell p => exact ⟨Sum.inr p, rfl⟩
    | hincl y => exact ⟨Sum.inl ⟨_, Or.inl ⟨y, rfl⟩⟩, rfl⟩
  · intro p
    constructor
    · rintro (⟨y, hy⟩ | ⟨q, hq⟩)
      · exact hb (mem_boundary_of_cell_eq_incl (PointedTopCat.hom_pt g) hy.symm)
      · rcases eq_or_mem_boundary_of_cell_eq_cell hq.symm with e | ⟨hp, -⟩
        · rw [e]
          exact Or.inr ⟨⟨q.1, rfl⟩, mem_univ _⟩
        · exact hb hp
    · obtain ⟨x, t⟩ := p
      rintro (⟨-, h⟩ | ⟨⟨a, ha⟩, -⟩)
      · obtain ⟨y, hy⟩ := exists_cell_eq_incl (g := g.right.hom) (x₀ := Q.pt) (y₀ := Q'.pt)
          (p := (x, t)) (h.elim Or.inl fun h => Or.inr (Or.inl h))
        exact Or.inl ⟨y, hy.symm⟩
      · exact Or.inr ⟨(a, t), congrArg (fun y => cell g.right.hom Q.pt Q'.pt (y, t)) ha⟩
  · intro p q h
    exact (eq_or_mem_boundary_of_cell_eq_cell h).imp id fun h => ⟨hb h.1, hb h.2⟩

/-- The image of the first mapping cone in the second is cofibred. -/
theorem cofibred_range_coneMap (hc : IsCofibreSequence i.right.hom c.right.hom)
    (hc' : IsCofibreSequence i'.right.hom c'.right.hom) (f : P ⟶ P') (g : Q ⟶ Q')
    (h : i ≫ g = f ≫ i') [CompactSpace P.right] [CompactSpace P'.right] [CompactSpace Q.right]
    [CompactSpace Q'.right] [T2Space Q.right] [T2Space Q'.right] :
    Cofibred (range (coneMap f g i i' h).right.hom) := by
  have hcont : Continuous fun p : P.right × I =>
      cell g.right.hom Q.pt Q'.pt (i.right.hom p.1, p.2) :=
    continuous_cell.comp ((i.right.hom.continuous.comp continuous_fst).prodMk continuous_snd)
  have hsub : range (coneMap f g i i' h).right.hom ⊆ range (coneIncl g).right.hom ∪
      range fun p : P.right × I => cell g.right.hom Q.pt Q'.pt (i.right.hom p.1, p.2) := by
    rintro _ ⟨z, rfl⟩
    induction z using MappingCone.ind with
    | hcell p => exact Or.inr ⟨p, rfl⟩
    | hincl y => exact Or.inl ⟨i'.right.hom y, rfl⟩
  refine (cofibred_coneUnion hc g).trans ?_ hsub
  have hcl : IsClosed (range (coneMap f g i i' h).right.hom) :=
    (isCompact_range (coneMap f g i i' h).right.hom.continuous).isClosed
  have : CompactSpace ↥(range (coneIncl g).right.hom ∪
      range fun p : P.right × I => cell g.right.hom Q.pt Q'.pt (i.right.hom p.1, p.2)) :=
    isCompact_iff_compactSpace.1
      ((isCompact_range (coneIncl g).right.hom.continuous).union (isCompact_range hcont))
  have : CompactSpace (Subtype.val ⁻¹' range (coneMap f g i i' h).right.hom :
      Set ↥(range (coneIncl g).right.hom ∪
        range fun p : P.right × I => cell g.right.hom Q.pt Q'.pt (i.right.hom p.1, p.2))) :=
    isCompact_iff_compactSpace.1 (hcl.preimage continuous_subtype_val).isCompact
  let π : C(Q'.right, ↥(range (coneIncl g).right.hom ∪
      range fun p : P.right × I => cell g.right.hom Q.pt Q'.pt (i.right.hom p.1, p.2))) :=
    ⟨fun y => ⟨(coneIncl g).right.hom y, Or.inl ⟨y, rfl⟩⟩,
      (coneIncl g).right.hom.continuous.subtype_mk _⟩
  refine hc'.cofibred.of_attach π ?_ ?_ ?_
  · refine IsQuotientMap.of_surjective_continuous ?_
      (continuous_subtype_val.sumElim π.continuous)
    rintro ⟨_, ⟨y, rfl⟩ | ⟨p, rfl⟩⟩
    · exact ⟨Sum.inr y, rfl⟩
    · exact ⟨Sum.inl ⟨⟨_, Or.inr ⟨p, rfl⟩⟩, ⟨cell f.right.hom P.pt P'.pt p, rfl⟩⟩, rfl⟩
  · intro y
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨y', -, hy'⟩ := exists_eq_incl_of_coneMap_eq f g h hc.isEmbedding.injective hz
      exact ⟨y', hy'⟩
    · rintro ⟨y', rfl⟩
      exact ⟨incl f.right.hom P.pt P'.pt y', rfl⟩
  · intro y y' hyy
    exact Or.inl (incl_injective (PointedTopCat.hom_pt g) (congrArg Subtype.val hyy))

/-- **The cofibre sequence of mapping cones.**  A map from a cofibre sequence `P → Q → R` to a
cofibre sequence `P' → Q' → R'` of compact Hausdorff pointed spaces induces a cofibre sequence of
the three mapping cones. -/
theorem isCofibreSequence_coneMap (hc : IsCofibreSequence i.right.hom c.right.hom)
    (hc' : IsCofibreSequence i'.right.hom c'.right.hom)
    (f : P ⟶ P') (g : Q ⟶ Q') (k : R ⟶ R') (h : i ≫ g = f ≫ i') (h' : c ≫ k = g ≫ c')
    [CompactSpace P.right] [CompactSpace P'.right] [CompactSpace Q.right] [CompactSpace Q'.right]
    [CompactSpace R.right] [CompactSpace R'.right] [T2Space Q.right] [T2Space Q'.right]
    [T2Space R.right] [T2Space R'.right] :
    IsCofibreSequence (coneMap f g i i' h).right.hom (coneMap g k c c' h').right.hom where
  isEmbedding := ((coneMap f g i i' h).right.hom.continuous.isClosedEmbedding
    (injective_coneMap f g h hc.isEmbedding.injective hc'.isEmbedding.injective)).isEmbedding
  map_pt := PointedTopCat.hom_pt _
  cofibred := cofibred_range_coneMap hc hc' f g h
  isCollapse := by
    refine ⟨IsQuotientMap.of_surjective_continuous ?_ (coneMap g k c c' h').right.hom.continuous,
      coneMap_eq_iff hc hc' f g k h h'⟩
    intro z
    induction z using MappingCone.ind with
    | hcell p =>
      obtain ⟨x, hx⟩ := hc.isCollapse.1.surjective p.1
      exact ⟨cell g.right.hom Q.pt Q'.pt (x, p.2),
        congrArg (fun y => cell k.right.hom R.pt R'.pt (y, p.2)) hx⟩
    | hincl y =>
      obtain ⟨x, hx⟩ := hc'.isCollapse.1.surjective y
      exact ⟨incl g.right.hom Q.pt Q'.pt x, congrArg (incl k.right.hom R.pt R'.pt) hx⟩
  collapse_pt := PointedTopCat.hom_pt _
  isClosed_pt := isClosed_singleton

end Sequence

end StatementNotions.KhovanovFlow
