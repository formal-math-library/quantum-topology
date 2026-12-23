/-
The reduced mapping cone of a map of pointed spaces.
-/
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UnitInterval

/-!
# The reduced mapping cone

Let `g : X → Y` be a map with `g x₀ = y₀`.  The reduced mapping cone of `g` is the quotient of
the disjoint union of the cylinder `X × [0, 1]` and of `Y` in which the point `(x, 0)` is
identified with `g x`, and the points `(x, 1)` and `(x₀, t)` with the base point `y₀`.  So the
cylinder is glued to `Y` along its bottom, and its top and the segment over the base point
are collapsed to the base point.

## Main definitions

* `Topology.MappingCone g x₀ y₀`: the reduced mapping cone, with the quotient topology.
* `Topology.MappingCone.cell`: the map from the cylinder; `Topology.MappingCone.incl`: the map
  from `Y`; `Topology.MappingCone.base`: the base point.
* `Topology.MappingCone.cellMap`, `Topology.MappingCone.inclMap`: the same two maps, as
  continuous maps.
* `Topology.MappingCone.lift`: the map from the mapping cone given by compatible maps from the
  cylinder and from `Y`.

## Main results

* `Topology.MappingCone.exists_lift`: a family of compatible pairs of maps, continuous in a
  parameter from a locally compact space, gives a continuous family of maps of the cone.
* `Topology.MappingCone.cell_eq_incl_iff`, `Topology.MappingCone.cell_eq_cell_iff`,
  `Topology.MappingCone.incl_injective`: when two points of the pieces give the same point.
* `Topology.MappingCone.isClosedEmbedding_incl`: `Y` is a closed subspace of the cone, when
  the base point of `X` is closed.
-/

universe u v

open unitInterval

namespace Topology

variable {X Y : Type u}

/-- The identifications of the reduced mapping cone of `g`: the point `(x, 0)` of the cylinder
with `g x`, and the points `(x, 1)` and `(x₀, t)` with the base point `y₀`. -/
inductive MappingConeRel (g : X → Y) (x₀ : X) (y₀ : Y) : (X × I) ⊕ Y → (X × I) ⊕ Y → Prop
  | glue (x : X) : MappingConeRel g x₀ y₀ (Sum.inl (x, 0)) (Sum.inr (g x))
  | tip (x : X) : MappingConeRel g x₀ y₀ (Sum.inl (x, 1)) (Sum.inr y₀)
  | line (t : I) : MappingConeRel g x₀ y₀ (Sum.inl (x₀, t)) (Sum.inr y₀)

/-- The reduced mapping cone of a map `g : X → Y` for the base points `x₀` and `y₀`: the
quotient of `X × [0, 1] ⊔ Y` by the identifications `(x, 0) ∼ g x`, `(x, 1) ∼ y₀` and
`(x₀, t) ∼ y₀`. -/
def MappingCone (g : X → Y) (x₀ : X) (y₀ : Y) : Type u :=
  Quot (MappingConeRel g x₀ y₀)

namespace MappingCone

variable {g : X → Y} {x₀ : X} {y₀ : Y}

/-- The point of the mapping cone given by a point of the cylinder. -/
def cell (g : X → Y) (x₀ : X) (y₀ : Y) (p : X × I) : MappingCone g x₀ y₀ :=
  Quot.mk _ (Sum.inl p)

/-- The point of the mapping cone given by a point of `Y`. -/
def incl (g : X → Y) (x₀ : X) (y₀ : Y) (y : Y) : MappingCone g x₀ y₀ :=
  Quot.mk _ (Sum.inr y)

/-- The base point of the mapping cone: the image of `y₀`. -/
def base (g : X → Y) (x₀ : X) (y₀ : Y) : MappingCone g x₀ y₀ :=
  incl g x₀ y₀ y₀

/-- The point `(x, 0)` of the cylinder gives the same point of the mapping cone as `g x`. -/
theorem cell_zero (x : X) : cell g x₀ y₀ (x, 0) = incl g x₀ y₀ (g x) :=
  Quot.sound (MappingConeRel.glue x)

/-- The point `(x, 1)` of the cylinder gives the base point of the mapping cone. -/
theorem cell_one (x : X) : cell g x₀ y₀ (x, 1) = base g x₀ y₀ :=
  Quot.sound (MappingConeRel.tip x)

/-- Every point `(x₀, t)` of the cylinder over the base point of `X` gives the base point of the
mapping cone. -/
theorem cell_pt (t : I) : cell g x₀ y₀ (x₀, t) = base g x₀ y₀ :=
  Quot.sound (MappingConeRel.line t)

/-- Every point of the mapping cone comes from the cylinder or from `Y`. -/
theorem ind {P : MappingCone g x₀ y₀ → Prop} (hcell : ∀ p, P (cell g x₀ y₀ p))
    (hincl : ∀ y, P (incl g x₀ y₀ y)) (z : MappingCone g x₀ y₀) : P z := by
  induction z using Quot.ind with
  | mk a =>
    rcases a with p | y
    · exact hcell p
    · exact hincl y

/-- The function on the mapping cone given by a function `f` on the cylinder and a function
`f'` on `Y` that agree on the identified points. -/
def lift {Z : Sort v} (f : X × I → Z) (f' : Y → Z) (h₀ : ∀ x, f (x, 0) = f' (g x))
    (h₁ : ∀ x, f (x, 1) = f' y₀) (hpt : ∀ t, f (x₀, t) = f' y₀) : MappingCone g x₀ y₀ → Z :=
  Quot.lift (Sum.elim f f') fun a b hab => by
    cases hab with
    | glue x => exact h₀ x
    | tip x => exact h₁ x
    | line t => exact hpt t

/-- The function on the mapping cone given by `f` and `f'` takes the point given by a point `p` of
the cylinder to `f p`. -/
theorem lift_cell {Z : Sort v} (f : X × I → Z) (f' : Y → Z) (h₀ : ∀ x, f (x, 0) = f' (g x))
    (h₁ : ∀ x, f (x, 1) = f' y₀) (hpt : ∀ t, f (x₀, t) = f' y₀) (p : X × I) :
    lift f f' h₀ h₁ hpt (cell g x₀ y₀ p) = f p :=
  rfl

/-- The function on the mapping cone given by `f` and `f'` takes the point given by a point `y` of
`Y` to `f' y`. -/
theorem lift_incl {Z : Sort v} (f : X × I → Z) (f' : Y → Z) (h₀ : ∀ x, f (x, 0) = f' (g x))
    (h₁ : ∀ x, f (x, 1) = f' y₀) (hpt : ∀ t, f (x₀, t) = f' y₀) (y : Y) :
    lift f f' h₀ h₁ hpt (incl g x₀ y₀ y) = f' y :=
  rfl

section Points

variable (hg : g x₀ = y₀)

/-- The points of the cylinder that are identified with points of `Y`: the bottom, the top and
the segment over the base point. -/
def boundary (x₀ : X) : Set (X × I) :=
  {p | p.2 = 0 ∨ p.2 = 1 ∨ p.1 = x₀}

open Classical in
/-- The point of `Y` with which a point of the cylinder is identified, if there is one. -/
noncomputable def toOption (g : X → Y) (x₀ : X) (y₀ : Y) : (X × I) ⊕ Y → Option Y
  | Sum.inl p => if p.2 = 0 then some (g p.1) else if p.2 = 1 ∨ p.1 = x₀ then some y₀ else none
  | Sum.inr y => some y

include hg in
/-- If `g x₀ = y₀`, two points that are identified in the mapping cone are identified with the same
point of `Y`, or both with none. -/
theorem toOption_eq_of_rel {a b : (X × I) ⊕ Y} (hab : MappingConeRel g x₀ y₀ a b) :
    toOption g x₀ y₀ a = toOption g x₀ y₀ b := by
  cases hab with
  | glue x => simp [toOption]
  | tip x => simp [toOption]
  | line t =>
    by_cases ht : t = 0
    · simp [toOption, ht, hg]
    · simp [toOption, ht]

include hg in
/-- A point of the cylinder and a point `y` of `Y` give the same point of the mapping cone
exactly when the point of the cylinder is `(x, 0)` with `g x = y`, or it lies on the top or
over the base point and `y` is the base point. -/
theorem cell_eq_incl_iff (p : X × I) (y : Y) :
    cell g x₀ y₀ p = incl g x₀ y₀ y ↔
      (p.2 = 0 ∧ g p.1 = y) ∨ ((p.2 = 1 ∨ p.1 = x₀) ∧ y = y₀) := by
  constructor
  · intro h
    have h' : toOption g x₀ y₀ (Sum.inl p) = toOption g x₀ y₀ (Sum.inr y) :=
      congrArg (Quot.lift (toOption g x₀ y₀) fun a b hab => toOption_eq_of_rel hg hab) h
    by_cases h0 : p.2 = 0
    · simp only [toOption, h0, if_true, Option.some.injEq] at h'
      exact Or.inl ⟨h0, h'⟩
    · by_cases h1 : p.2 = 1 ∨ p.1 = x₀
      · simp only [toOption, h0, h1, if_true, if_false, Option.some.injEq] at h'
        exact Or.inr ⟨h1, h'.symm⟩
      · simp [toOption, h0, h1] at h'
  · rintro (⟨h0, rfl⟩ | ⟨h1 | h1, rfl⟩)
    · obtain ⟨x, t⟩ := p
      cases h0
      exact cell_zero x
    · obtain ⟨x, t⟩ := p
      cases h1
      exact cell_one x
    · obtain ⟨x, t⟩ := p
      cases h1
      exact cell_pt t

include hg in
/-- A point of the cylinder that gives a point of `Y` in the mapping cone lies on the bottom,
on the top or over the base point. -/
theorem mem_boundary_of_cell_eq_incl {p : X × I} {y : Y}
    (h : cell g x₀ y₀ p = incl g x₀ y₀ y) : p ∈ boundary x₀ := by
  rcases (cell_eq_incl_iff hg p y).1 h with ⟨h0, -⟩ | ⟨h1 | h1, -⟩
  exacts [Or.inl h0, Or.inr (Or.inl h1), Or.inr (Or.inr h1)]

/-- A point of the bottom, of the top or over the base point gives a point of `Y`. -/
theorem exists_cell_eq_incl {p : X × I} (hp : p ∈ boundary x₀) :
    ∃ y, cell g x₀ y₀ p = incl g x₀ y₀ y := by
  obtain ⟨x, t⟩ := p
  rcases hp with h | h | h
  · cases h
    exact ⟨g x, cell_zero x⟩
  · cases h
    exact ⟨y₀, cell_one x⟩
  · cases h
    exact ⟨y₀, cell_pt t⟩

include hg in
/-- The map from `Y` to the mapping cone is injective. -/
theorem incl_injective : Function.Injective (incl g x₀ y₀) := by
  intro y y' h
  have h' : toOption g x₀ y₀ (Sum.inr y) = toOption g x₀ y₀ (Sum.inr y') :=
    congrArg (Quot.lift (toOption g x₀ y₀) fun a b hab => toOption_eq_of_rel hg hab) h
  exact Option.some.inj h'

include hg in
/-- The points of the cylinder that give points of `Y` in the mapping cone are those of the
bottom, of the top and over the base point. -/
theorem preimage_cell_range_incl :
    cell g x₀ y₀ ⁻¹' Set.range (incl g x₀ y₀) = boundary x₀ := by
  ext p
  constructor
  · rintro ⟨y, hy⟩
    exact mem_boundary_of_cell_eq_incl hg hy.symm
  · intro hp
    obtain ⟨y, hy⟩ := exists_cell_eq_incl (g := g) (y₀ := y₀) hp
    exact ⟨y, hy.symm⟩

open Classical in
/-- A point of the cylinder outside the bottom, the top and the segment over the base point,
and nothing for the other points. -/
noncomputable def toInterior (x₀ : X) : (X × I) ⊕ Y → Option (X × I)
  | Sum.inl p => if p ∈ boundary x₀ then none else some p
  | Sum.inr _ => none

/-- Two points that are identified in the mapping cone have the same point of the cylinder outside
the bottom, the top and the segment over the base point, or both none. -/
theorem toInterior_eq_of_rel {a b : (X × I) ⊕ Y} (hab : MappingConeRel g x₀ y₀ a b) :
    toInterior x₀ a = toInterior x₀ b := by
  cases hab with
  | glue x => simp [toInterior, boundary]
  | tip x => simp [toInterior, boundary]
  | line t => simp [toInterior, boundary]

/-- Two points of the cylinder that give the same point of the mapping cone are equal, or both
lie on the bottom, on the top or over the base point. -/
theorem eq_or_mem_boundary_of_cell_eq_cell {p q : X × I}
    (h : cell g x₀ y₀ p = cell g x₀ y₀ q) : p = q ∨ (p ∈ boundary x₀ ∧ q ∈ boundary x₀) := by
  have h' : toInterior x₀ (Sum.inl p : (X × I) ⊕ Y) = toInterior x₀ (Sum.inl q) :=
    congrArg (Quot.lift (toInterior x₀) fun a b (hab : MappingConeRel g x₀ y₀ a b) =>
      toInterior_eq_of_rel hab) h
  by_cases hp : p ∈ boundary x₀
  · by_cases hq : q ∈ boundary x₀
    · exact Or.inr ⟨hp, hq⟩
    · simp [toInterior, hp, hq] at h'
  · by_cases hq : q ∈ boundary x₀
    · simp [toInterior, hp, hq] at h'
    · simp only [toInterior, hp, hq, if_false, Option.some.injEq] at h'
      exact Or.inl h'

end Points

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- The quotient topology of the mapping cone. -/
instance topologicalSpace (g : X → Y) (x₀ : X) (y₀ : Y) :
    TopologicalSpace (MappingCone g x₀ y₀) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The map from the cylinder to the mapping cone is continuous. -/
theorem continuous_cell : Continuous (cell g x₀ y₀) :=
  continuous_quot_mk.comp continuous_inl

/-- The map from `Y` to the mapping cone is continuous. -/
theorem continuous_incl : Continuous (incl g x₀ y₀) :=
  continuous_quot_mk.comp continuous_inr

/-- The map from the cylinder to the mapping cone, as a continuous map. -/
def cellMap (g : X → Y) (x₀ : X) (y₀ : Y) : C(X × I, MappingCone g x₀ y₀) :=
  ⟨cell g x₀ y₀, continuous_cell⟩

/-- The map from `Y` to the mapping cone, as a continuous map. -/
def inclMap (g : X → Y) (x₀ : X) (y₀ : Y) : C(Y, MappingCone g x₀ y₀) :=
  ⟨incl g x₀ y₀, continuous_incl⟩

/-- The function on the mapping cone given by continuous functions on the cylinder and on `Y` is
continuous. -/
theorem continuous_lift {Z : Type v} [TopologicalSpace Z] {f : X × I → Z} {f' : Y → Z}
    (hf : Continuous f) (hf' : Continuous f') (h₀ : ∀ x, f (x, 0) = f' (g x))
    (h₁ : ∀ x, f (x, 1) = f' y₀) (hpt : ∀ t, f (x₀, t) = f' y₀) :
    Continuous (lift f f' h₀ h₁ hpt) :=
  continuous_quot_lift _ (hf.sumElim hf')

/-- A subset of the mapping cone is open exactly when its preimages in the cylinder and in
`Y` are open. -/
theorem isOpen_iff {U : Set (MappingCone g x₀ y₀)} :
    IsOpen U ↔ IsOpen (cell g x₀ y₀ ⁻¹' U) ∧ IsOpen (incl g x₀ y₀ ⁻¹' U) :=
  (isQuotientMap_quot_mk (r := MappingConeRel g x₀ y₀)).isOpen_preimage.symm.trans
    isOpen_sum_iff

/-- A subset of the mapping cone is closed exactly when its preimages in the cylinder and in
`Y` are closed. -/
theorem isClosed_iff {U : Set (MappingCone g x₀ y₀)} :
    IsClosed U ↔ IsClosed (cell g x₀ y₀ ⁻¹' U) ∧ IsClosed (incl g x₀ y₀ ⁻¹' U) :=
  (isQuotientMap_quot_mk (r := MappingConeRel g x₀ y₀)).isClosed_preimage.symm.trans
    isClosed_sum_iff

section Subspace

variable (hg : g x₀ = y₀)

/-- The bottom, the top and the segment over the base point form a closed subset of the
cylinder, when the base point is closed. -/
theorem isClosed_boundary (hcl : IsClosed ({x₀} : Set X)) : IsClosed (boundary x₀) :=
  ((isClosed_singleton (x := (0 : I))).preimage continuous_snd).union
    (((isClosed_singleton (x := (1 : I))).preimage continuous_snd).union
      (hcl.preimage continuous_fst))

include hg in
/-- The image of `Y` in the mapping cone is closed, when the base point of `X` is closed. -/
theorem isClosed_range_incl (hcl : IsClosed ({x₀} : Set X)) :
    IsClosed (Set.range (incl g x₀ y₀)) := by
  rw [isClosed_iff, preimage_cell_range_incl hg]
  refine ⟨isClosed_boundary hcl, ?_⟩
  have h : incl g x₀ y₀ ⁻¹' Set.range (incl g x₀ y₀) = Set.univ :=
    Set.eq_univ_of_forall fun y => ⟨y, rfl⟩
  rw [h]
  exact isClosed_univ

include hg in
/-- The map from `Y` to the mapping cone of a continuous map is a closed embedding, when the
base point of `X` is closed. -/
theorem isClosedEmbedding_incl (hgc : Continuous g) (hcl : IsClosed ({x₀} : Set X)) :
    IsClosedEmbedding (incl g x₀ y₀) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_incl
    (incl_injective hg) fun F hF => ?_
  rw [isClosed_iff]
  constructor
  · have h : cell g x₀ y₀ ⁻¹' (incl g x₀ y₀ '' F) =
        ({p : X × I | p.2 = 0} ∩ (fun p : X × I => g p.1) ⁻¹' F) ∪
          ({p : X × I | p.2 = 1 ∨ p.1 = x₀} ∩ {_p : X × I | y₀ ∈ F}) := by
      ext p
      constructor
      · rintro ⟨y, hy, hyp⟩
        rcases (cell_eq_incl_iff hg p y).1 hyp.symm with ⟨h0, rfl⟩ | ⟨h1, rfl⟩
        · exact Or.inl ⟨h0, hy⟩
        · exact Or.inr ⟨h1, hy⟩
      · rintro (⟨h0, hF⟩ | ⟨h1, hF⟩)
        · exact ⟨g p.1, hF, ((cell_eq_incl_iff hg p _).2 (Or.inl ⟨h0, rfl⟩)).symm⟩
        · exact ⟨y₀, hF, ((cell_eq_incl_iff hg p _).2 (Or.inr ⟨h1, rfl⟩)).symm⟩
    rw [h]
    refine (((isClosed_singleton (x := (0 : I))).preimage continuous_snd).inter
      (hF.preimage (hgc.comp continuous_fst))).union ?_
    by_cases hy : y₀ ∈ F
    · simp only [hy, Set.ofPred_true, Set.inter_univ]
      exact ((isClosed_singleton (x := (1 : I))).preimage continuous_snd).union
        (hcl.preimage continuous_fst)
    · simp [hy]
  · rw [Set.preimage_image_eq F (incl_injective hg)]
    exact hF

include hg in
/-- The map from the cylinder to the mapping cone restricts to a homeomorphism from the
complement of the bottom, the top and the segment over the base point onto the complement of
the image of `Y`, when the base point of `X` is closed. -/
theorem isHomeomorph_restrictPreimage_cell (hcl : IsClosed ({x₀} : Set X)) :
    IsHomeomorph ((Set.range (incl g x₀ y₀))ᶜ.restrictPreimage (cell g x₀ y₀)) := by
  have hpre : cell g x₀ y₀ ⁻¹' (Set.range (incl g x₀ y₀))ᶜ = (boundary x₀)ᶜ := by
    rw [Set.preimage_compl, preimage_cell_range_incl hg]
  refine ⟨continuous_cell.restrictPreimage, ?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
    have himg : (Set.range (incl g x₀ y₀))ᶜ.restrictPreimage (cell g x₀ y₀) ''
        (Subtype.val ⁻¹' U') =
        Subtype.val ⁻¹' (cell g x₀ y₀ '' (U' ∩ (boundary x₀)ᶜ)) := by
      ext ⟨z, hz⟩
      constructor
      · rintro ⟨⟨p, hp⟩, hpU, hpz⟩
        have hpz' : cell g x₀ y₀ p = z := congrArg Subtype.val hpz
        exact ⟨p, ⟨hpU, by rw [← hpre]; exact hp⟩, hpz'⟩
      · rintro ⟨p, ⟨hpU, hpb⟩, hpz⟩
        have hpz' : cell g x₀ y₀ p = z := hpz
        exact ⟨⟨p, by rw [hpre]; exact hpb⟩, hpU, Subtype.ext hpz'⟩
    rw [himg]
    refine IsOpen.preimage continuous_subtype_val (isOpen_iff.2 ⟨?_, ?_⟩)
    · have h : cell g x₀ y₀ ⁻¹' (cell g x₀ y₀ '' (U' ∩ (boundary x₀)ᶜ)) =
          U' ∩ (boundary x₀)ᶜ := by
        ext q
        constructor
        · rintro ⟨p, hp, hpq⟩
          rcases eq_or_mem_boundary_of_cell_eq_cell hpq with rfl | ⟨hb, -⟩
          · exact hp
          · exact absurd hb hp.2
        · exact fun hq => ⟨q, hq, rfl⟩
      rw [h]
      exact hU'.inter (isClosed_boundary hcl).isOpen_compl
    · have h : incl g x₀ y₀ ⁻¹' (cell g x₀ y₀ '' (U' ∩ (boundary x₀)ᶜ)) = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
        rintro ⟨p, hp, hpy⟩
        exact hp.2 (mem_boundary_of_cell_eq_incl hg hpy)
      rw [h]
      exact isOpen_empty
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ hpq
    have hpq' : cell g x₀ y₀ p = cell g x₀ y₀ q := congrArg Subtype.val hpq
    rcases eq_or_mem_boundary_of_cell_eq_cell hpq' with rfl | ⟨hb, -⟩
    · rfl
    · rw [hpre] at hp
      exact absurd hb hp
  · rintro ⟨z, hz⟩
    induction z using ind with
    | hcell p => exact ⟨⟨p, hz⟩, rfl⟩
    | hincl y => exact absurd ⟨y, rfl⟩ hz

end Subspace

/-- **Families of maps of the mapping cone.**  A family of maps on the cylinder and a family
of maps on `Y`, continuous in a parameter from a locally compact space `T` and compatible with
the identifications for every value of the parameter, give a family of maps on the mapping
cone which is continuous in the parameter. -/
theorem exists_lift {T : Type*} [TopologicalSpace T] [LocallyCompactSpace T] {Z : Type v}
    [TopologicalSpace Z] (f : C(T × (X × I), Z)) (f' : C(T × Y, Z))
    (h₀ : ∀ s x, f (s, (x, 0)) = f' (s, g x)) (h₁ : ∀ s x, f (s, (x, 1)) = f' (s, y₀))
    (hpt : ∀ s t, f (s, (x₀, t)) = f' (s, y₀)) :
    ∃ K : C(T × MappingCone g x₀ y₀, Z),
      (∀ s p, K (s, cell g x₀ y₀ p) = f (s, p)) ∧ ∀ s y, K (s, incl g x₀ y₀ y) = f' (s, y) := by
  let K : T × MappingCone g x₀ y₀ → Z := fun z =>
    lift (fun p => f (z.1, p)) (fun y => f' (z.1, y)) (h₀ z.1) (h₁ z.1) (hpt z.1) z.2
  have hK : Continuous K := by
    refine (isQuotientMap_quot_mk (r := MappingConeRel g x₀ y₀)).continuous_lift_prod_right ?_
    change Continuous fun p : T × ((X × I) ⊕ Y) =>
      Sum.elim (fun q => f (p.1, q)) (fun y => f' (p.1, y)) p.2
    have h : (fun p : T × ((X × I) ⊕ Y) =>
        Sum.elim (fun q => f (p.1, q)) (fun y => f' (p.1, y)) p.2) =
        Sum.elim (fun q : T × (X × I) => f q) (fun q : T × Y => f' q) ∘
          (Homeomorph.prodSumDistrib : T × ((X × I) ⊕ Y) ≃ₜ _) := by
      funext ⟨s, a⟩
      rcases a with q | y <;> rfl
    rw [h]
    exact (f.continuous.sumElim f'.continuous).comp (Homeomorph.continuous _)
  exact ⟨⟨K, hK⟩, fun s p => rfl, fun s y => rfl⟩

end MappingCone

end Topology
