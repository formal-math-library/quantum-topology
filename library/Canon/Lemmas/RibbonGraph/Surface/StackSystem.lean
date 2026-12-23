import Canon.Lemmas.RibbonGraph.Surface.StackRel
import Mathlib.Logic.Relation

/-!
# Categories presented by diagrams, isomorphisms and stacks

A category of diagrams has the classes of diagrams as morphisms and stacking as composition.
This needs stacks to exist, to be well defined on classes and to be associative and unital up to
isomorphism. The category *presented* by the diagrams needs none of this: its morphisms are the
finite composable sequences of diagrams, and two sequences are identified when this follows from
the relations that isomorphic diagrams are equal, that a diagram followed by another is each of
their stacks, and that a unit diagram is an identity.

## Main definitions

* `RibbonGraphB.StackSystem`: objects, diagrams between them, and the three relations of being
  isomorphic, of being a stack and of being a unit.
* `RibbonGraphB.StackSystem.Presented`: the category presented by a stack system, with the
  morphism `RibbonGraphB.StackSystem.homMk` of a diagram.
* `RibbonGraphB.StackSystem.lift`: the functor out of the presented category given by a family of
  morphisms that satisfies the relations.
* `RibbonGraphB.StackSystem.Laws`: stacking is a composition law on classes of diagrams.
* `RibbonGraphB.StackSystem.Equiv`: a one-to-one correspondence between two stack systems.

## Main results

* `RibbonGraphB.StackSystem.exists_eq_homMk`, `RibbonGraphB.StackSystem.homMk_eq_homMk_iff`: for
  a stack system with `Laws`, every morphism of the presented category is the morphism of one
  diagram, and two diagrams give the same morphism exactly when they are related by a chain of
  isomorphisms. So the presented category is then the category of classes of diagrams.
* `RibbonGraphB.StackSystem.Laws.of_equiv`: the laws pass to a corresponding stack system.
-/

open CategoryTheory

universe v u

namespace RibbonGraphB

set_option linter.checkUnivs false in
/-- A stack system: a type of objects, a type of diagrams from each object to each object, and
three relations. `Iso D D'` says that two diagrams are isomorphic, `IsStack D₁ D₂ D` that `D`
is a stack of `D₁` below `D₂`, and `IsUnit U` that `U` is a unit for stacking. No property of
these relations is assumed. -/
structure StackSystem where
  /-- The objects. -/
  Obj : Type u
  /-- The diagrams from an object to an object. -/
  Dia : Obj → Obj → Type v
  /-- Two diagrams are isomorphic. -/
  Iso : ∀ {A B : Obj}, Dia A B → Dia A B → Prop
  /-- The third diagram is a stack of the first below the second. -/
  IsStack : ∀ {A B E : Obj}, Dia A B → Dia B E → Dia A E → Prop
  /-- The diagram is a unit for stacking. -/
  IsUnit : ∀ {A : Obj}, Dia A A → Prop

namespace StackSystem

variable (S : StackSystem.{v, u})

/-- The objects of a stack system as the vertices of the quiver whose arrows are the diagrams. -/
def Gen : Type u :=
  S.Obj

instance : Quiver.{v} S.Gen :=
  ⟨S.Dia⟩

/-- The relations of the category presented by a stack system, between composable sequences of
diagrams: isomorphic diagrams are related, a diagram followed by another is related to each of
their stacks, and a unit is related to the empty sequence. -/
def Rel : HomRel (Paths S.Gen) :=
  stackRel (V := S.Gen) (fun D D' => S.Iso D D') (fun D₁ D₂ D => S.IsStack D₁ D₂ D)
    fun U => S.IsUnit U

variable {S} in
/-- Isomorphic diagrams are related. -/
theorem Rel.iso {A B : S.Gen} {D D' : A ⟶ B} (h : S.Iso D D') :
    S.Rel ((Paths.of S.Gen).map D) ((Paths.of S.Gen).map D') :=
  stackRel_iso h

variable {S} in
/-- A diagram followed by another is related to each of their stacks. -/
theorem Rel.stack {A B E : S.Gen} {D₁ : A ⟶ B} {D₂ : B ⟶ E} {D : A ⟶ E}
    (h : S.IsStack D₁ D₂ D) :
    S.Rel ((Paths.of S.Gen).map D₁ ≫ (Paths.of S.Gen).map D₂) ((Paths.of S.Gen).map D) :=
  stackRel_stack h

variable {S} in
/-- A unit is related to the empty sequence. -/
theorem Rel.unit {A : S.Gen} {U : A ⟶ A} (h : S.IsUnit U) :
    S.Rel ((Paths.of S.Gen).map U) (𝟙 ((Paths.of S.Gen).obj A)) :=
  stackRel_unit h

/-- The category presented by a stack system. Its objects are the objects of the system. Its
morphisms are the finite composable sequences of diagrams, up to the smallest equivalence
relation compatible with composition for which isomorphic diagrams are equal, a diagram followed
by another is each of their stacks, and a unit is an identity. -/
def Presented : Type u :=
  Quotient S.Rel

instance : Category.{max u v} S.Presented :=
  inferInstanceAs (Category (Quotient S.Rel))

variable {S}

/-- An object of a stack system as an object of the presented category. -/
def obj (A : S.Obj) : S.Presented :=
  (Quotient.functor S.Rel).obj ((Paths.of S.Gen).obj A)

/-- The morphism of the presented category given by one diagram. -/
def homMk {A B : S.Obj} (D : S.Dia A B) : S.obj A ⟶ S.obj B :=
  (Quotient.functor S.Rel).map ((Paths.of S.Gen).map D)

/-- The objects of the presented category are the objects of the stack system. -/
theorem obj_bijective : Function.Bijective (obj : S.Obj → S.Presented) :=
  ⟨fun _ _ h => congrArg (fun X : Quotient S.Rel => X.as) h, fun X => ⟨X.as, rfl⟩⟩

/-- Isomorphic diagrams give the same morphism. -/
theorem homMk_eq_of_iso {A B : S.Obj} {D D' : S.Dia A B} (h : S.Iso D D') :
    S.homMk D = S.homMk D' :=
  CategoryTheory.Quotient.sound _ (Rel.iso h)

/-- Diagrams that are related by a chain of isomorphisms give the same morphism. -/
theorem homMk_eq_of_eqvGen {A B : S.Obj} {D D' : S.Dia A B} (h : Relation.EqvGen S.Iso D D') :
    S.homMk D = S.homMk D' := by
  induction h with
  | rel _ _ h => exact homMk_eq_of_iso h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The composite of the morphisms of two diagrams is the morphism of each of their stacks. -/
theorem homMk_comp_homMk {A B E : S.Obj} {D₁ : S.Dia A B} {D₂ : S.Dia B E} {D : S.Dia A E}
    (h : S.IsStack D₁ D₂ D) : S.homMk D₁ ≫ S.homMk D₂ = S.homMk D :=
  ((Quotient.functor S.Rel).map_comp _ _).symm.trans (CategoryTheory.Quotient.sound _ (Rel.stack h))

/-- The morphism of a unit diagram is the identity. -/
theorem homMk_eq_id {A : S.Obj} {U : S.Dia A A} (h : S.IsUnit U) : S.homMk U = 𝟙 (S.obj A) :=
  (CategoryTheory.Quotient.sound _ (Rel.unit h)).trans ((Quotient.functor S.Rel).map_id _)

/-- If every two composable diagrams have a stack and every object has a unit, every morphism of
the presented category is the morphism of one diagram. -/
theorem exists_eq_homMk
    (hs : ∀ {A B E : S.Obj} (D₁ : S.Dia A B) (D₂ : S.Dia B E), ∃ D, S.IsStack D₁ D₂ D)
    (hu : ∀ A : S.Obj, ∃ U : S.Dia A A, S.IsUnit U) {A B : S.Obj} (f : S.obj A ⟶ S.obj B) :
    ∃ D : S.Dia A B, f = S.homMk D := by
  obtain ⟨p, rfl⟩ := (Quotient.functor S.Rel).map_surjective f
  revert B
  refine Paths.induction_fixed_source (a := (Paths.of S.Gen).obj A)
    (P := fun {B} p => ∃ D : S.Dia A B, (Quotient.functor S.Rel).map p = S.homMk D) ?_ ?_
  · obtain ⟨U, hU⟩ := hu A
    exact ⟨U, ((Quotient.functor S.Rel).map_id _).trans (homMk_eq_id hU).symm⟩
  · rintro B E p D ⟨D₀, h₀⟩
    obtain ⟨D₁, h₁⟩ := hs D₀ D
    exact ⟨D₁, ((Quotient.functor S.Rel).map_comp _ _).trans
      ((congrArg (· ≫ S.homMk D) h₀).trans (homMk_comp_homMk h₁))⟩

section lift

variable {𝒟 : Type*} [Category 𝒟] (o : S.Obj → 𝒟) (c : ∀ {A B : S.Obj}, S.Dia A B → (o A ⟶ o B))

/-- The functor out of the category of composable sequences of diagrams given by a family of
morphisms of a category, one for each diagram. -/
def pathLift : Paths S.Gen ⥤ 𝒟 :=
  Paths.lift (V := S.Gen) { obj := o, map := fun D => c D }

theorem pathLift_map {A B : S.Obj} (D : S.Dia A B) :
    (pathLift o c).map ((Paths.of S.Gen).map D) = c D :=
  Paths.lift_toPath (V := S.Gen) { obj := o, map := fun D => c D } D

variable (h_iso : ∀ {A B : S.Obj} {D D' : S.Dia A B}, S.Iso D D' → c D = c D')
  (h_stack : ∀ {A B E : S.Obj} {D₁ : S.Dia A B} {D₂ : S.Dia B E} {D : S.Dia A E},
    S.IsStack D₁ D₂ D → c D₁ ≫ c D₂ = c D)
  (h_unit : ∀ {A : S.Obj} {U : S.Dia A A}, S.IsUnit U → c U = 𝟙 (o A))

/-- The functor out of the presented category given by a family of morphisms of a category, one
for each diagram, that satisfies the three relations. -/
def lift : S.Presented ⥤ 𝒟 :=
  CategoryTheory.Quotient.lift S.Rel (pathLift o c) fun _ _ _ _ h =>
    map_eq_of_stackRel (pathLift o c)
      (fun r => (pathLift_map o c _).trans ((h_iso r).trans (pathLift_map o c _).symm))
      (fun r => (congrArg₂ (· ≫ ·) (pathLift_map o c _) (pathLift_map o c _)).trans
        ((h_stack r).trans (pathLift_map o c _).symm))
      (fun r => (pathLift_map o c _).trans (h_unit r)) h

theorem lift_map_homMk {A B : S.Obj} (D : S.Dia A B) :
    (lift o c h_iso h_stack h_unit).map (S.homMk D) = c D :=
  pathLift_map o c D

end lift

variable (S)

/-- Stacking is a composition law on the classes of diagrams of a stack system: every two
composable diagrams have a stack and every object has a unit; the stacks of two diagrams are
related by a chain of isomorphisms, and so are the stacks of isomorphic diagrams; stacking is
associative up to such chains, units of one object are related by one, and stacking with a unit
on either side gives a diagram related to the given one. -/
structure Laws : Prop where
  exists_isStack : ∀ {A B E : S.Obj} (D₁ : S.Dia A B) (D₂ : S.Dia B E), ∃ D, S.IsStack D₁ D₂ D
  exists_isUnit : ∀ A : S.Obj, ∃ U : S.Dia A A, S.IsUnit U
  isStack_unique : ∀ {A B E : S.Obj} {D₁ : S.Dia A B} {D₂ : S.Dia B E} {D D' : S.Dia A E},
    S.IsStack D₁ D₂ D → S.IsStack D₁ D₂ D' → Relation.EqvGen S.Iso D D'
  isStack_congr_left : ∀ {A B E : S.Obj} {D₁ D₁' : S.Dia A B} {D₂ : S.Dia B E}
    {D D' : S.Dia A E}, S.Iso D₁ D₁' → S.IsStack D₁ D₂ D → S.IsStack D₁' D₂ D' →
    Relation.EqvGen S.Iso D D'
  isStack_congr_right : ∀ {A B E : S.Obj} {D₁ : S.Dia A B} {D₂ D₂' : S.Dia B E}
    {D D' : S.Dia A E}, S.Iso D₂ D₂' → S.IsStack D₁ D₂ D → S.IsStack D₁ D₂' D' →
    Relation.EqvGen S.Iso D D'
  isStack_assoc : ∀ {A B E F : S.Obj} {D₁ : S.Dia A B} {D₂ : S.Dia B E} {D₃ : S.Dia E F}
    {D₁₂ : S.Dia A E} {D₂₃ : S.Dia B F} {D D' : S.Dia A F}, S.IsStack D₁ D₂ D₁₂ →
    S.IsStack D₁₂ D₃ D → S.IsStack D₂ D₃ D₂₃ → S.IsStack D₁ D₂₃ D' → Relation.EqvGen S.Iso D D'
  isUnit_unique : ∀ {A : S.Obj} {U U' : S.Dia A A}, S.IsUnit U → S.IsUnit U' →
    Relation.EqvGen S.Iso U U'
  isUnit_isStack : ∀ {A B : S.Obj} {U : S.Dia A A} {D D' : S.Dia A B}, S.IsUnit U →
    S.IsStack U D D' → Relation.EqvGen S.Iso D' D
  isStack_isUnit : ∀ {A B : S.Obj} {U : S.Dia B B} {D D' : S.Dia A B}, S.IsUnit U →
    S.IsStack D U D' → Relation.EqvGen S.Iso D' D

variable {S}

namespace Laws

variable (h : S.Laws)
include h

/-- The stack of two classes of diagrams: the class of a stack of a diagram of the first class
below a diagram of the second. -/
noncomputable def stackClass {A B E : S.Obj} (a : Quot (S.Iso (A := A) (B := B)))
    (b : Quot (S.Iso (A := B) (B := E))) : Quot (S.Iso (A := A) (B := E)) :=
  Quot.liftOn₂ a b (fun D₁ D₂ => Quot.mk _ (Classical.choose (h.exists_isStack D₁ D₂)))
    (fun D₁ D₂ D₂' r => Quot.eqvGen_sound (h.isStack_congr_right r
      (Classical.choose_spec (h.exists_isStack D₁ D₂))
      (Classical.choose_spec (h.exists_isStack D₁ D₂'))))
    (fun D₁ D₁' D₂ r => Quot.eqvGen_sound (h.isStack_congr_left r
      (Classical.choose_spec (h.exists_isStack D₁ D₂))
      (Classical.choose_spec (h.exists_isStack D₁' D₂))))

theorem stackClass_mk {A B E : S.Obj} {D₁ : S.Dia A B} {D₂ : S.Dia B E} {D : S.Dia A E}
    (hD : S.IsStack D₁ D₂ D) : h.stackClass (Quot.mk _ D₁) (Quot.mk _ D₂) = Quot.mk _ D :=
  Quot.eqvGen_sound (h.isStack_unique (Classical.choose_spec (h.exists_isStack D₁ D₂)) hD)

/-- The category of classes of diagrams of a stack system with `Laws`: the objects are those of
the system, the morphisms are the classes of diagrams for the equivalence relation generated by
isomorphism, the composition is stacking, and the identities are the classes of the units. -/
@[implicit_reducible]
noncomputable def classCategory : Category.{v} S.Obj where
  Hom A B := Quot (S.Iso (A := A) (B := B))
  id A := Quot.mk _ (Classical.choose (h.exists_isUnit A))
  comp a b := h.stackClass a b
  id_comp := by
    rintro A B ⟨D⟩
    obtain ⟨D', hD'⟩ := h.exists_isStack (Classical.choose (h.exists_isUnit A)) D
    exact (h.stackClass_mk hD').trans (Quot.eqvGen_sound
      (h.isUnit_isStack (Classical.choose_spec (h.exists_isUnit A)) hD'))
  comp_id := by
    rintro A B ⟨D⟩
    obtain ⟨D', hD'⟩ := h.exists_isStack D (Classical.choose (h.exists_isUnit B))
    exact (h.stackClass_mk hD').trans (Quot.eqvGen_sound
      (h.isStack_isUnit (Classical.choose_spec (h.exists_isUnit B)) hD'))
  assoc := by
    rintro A B E F ⟨D₁⟩ ⟨D₂⟩ ⟨D₃⟩
    obtain ⟨D₁₂, h₁₂⟩ := h.exists_isStack D₁ D₂
    obtain ⟨D, hD⟩ := h.exists_isStack D₁₂ D₃
    obtain ⟨D₂₃, h₂₃⟩ := h.exists_isStack D₂ D₃
    obtain ⟨D', hD'⟩ := h.exists_isStack D₁ D₂₃
    rw [h.stackClass_mk h₁₂, h.stackClass_mk hD, h.stackClass_mk h₂₃, h.stackClass_mk hD']
    exact Quot.eqvGen_sound (h.isStack_assoc h₁₂ hD h₂₃ hD')

end Laws

/-- For a stack system with `Laws`, two diagrams give the same morphism of the presented
category exactly when they are related by a chain of isomorphisms. -/
theorem homMk_eq_homMk_iff (h : S.Laws) {A B : S.Obj} (D D' : S.Dia A B) :
    S.homMk D = S.homMk D' ↔ Relation.EqvGen S.Iso D D' := by
  refine ⟨fun e => ?_, homMk_eq_of_eqvGen⟩
  let _ := h.classCategory
  have key := fun {A B : S.Obj} (D : S.Dia A B) => lift_map_homMk (𝒟 := S.Obj) id
    (fun D => Quot.mk S.Iso D) (fun r => Quot.sound r) (fun hD => h.stackClass_mk hD)
    (fun {A} {U} hU => Quot.eqvGen_sound
      (h.isUnit_unique hU (Classical.choose_spec (h.exists_isUnit A)))) D
  exact Quot.eqvGen_exact ((key D).symm.trans ((congrArg _ e).trans (key D')))

variable (S) in
/-- A one-to-one correspondence between two stack systems: a bijection between the objects and,
for every two objects, a bijection between the diagrams, under which chains of isomorphisms, stacks
and units correspond. -/
structure Equiv (T : StackSystem.{v, u}) where
  /-- The correspondence on objects. -/
  obj : S.Obj → T.Obj
  /-- The correspondence on diagrams. -/
  dia : ∀ {A B : S.Obj}, S.Dia A B → T.Dia (obj A) (obj B)
  obj_bijective : Function.Bijective obj
  dia_bijective : ∀ A B : S.Obj, Function.Bijective (dia : S.Dia A B → T.Dia (obj A) (obj B))
  eqvGen_iso_iff : ∀ {A B : S.Obj} (D D' : S.Dia A B),
    Relation.EqvGen T.Iso (dia D) (dia D') ↔ Relation.EqvGen S.Iso D D'
  isStack_iff : ∀ {A B E : S.Obj} (D₁ : S.Dia A B) (D₂ : S.Dia B E) (D : S.Dia A E),
    T.IsStack (dia D₁) (dia D₂) (dia D) ↔ S.IsStack D₁ D₂ D
  isUnit_iff : ∀ {A : S.Obj} (U : S.Dia A A), T.IsUnit (dia U) ↔ S.IsUnit U

/-- Stacks of diagrams that are related by chains of isomorphisms are related by such a chain. -/
theorem Laws.eqvGen_of_isStack (h : S.Laws) {A B E : S.Obj} {D₁ D₁' : S.Dia A B}
    {D₂ D₂' : S.Dia B E} {D D' : S.Dia A E} (r₁ : Relation.EqvGen S.Iso D₁ D₁')
    (r₂ : Relation.EqvGen S.Iso D₂ D₂') (hD : S.IsStack D₁ D₂ D) (hD' : S.IsStack D₁' D₂' D') :
    Relation.EqvGen S.Iso D D' := by
  refine (homMk_eq_homMk_iff h D D').1 ?_
  rw [← homMk_comp_homMk hD, ← homMk_comp_homMk hD', homMk_eq_of_eqvGen r₁, homMk_eq_of_eqvGen r₂]

/-- The laws of stacking pass from a stack system to every stack system in one-to-one
correspondence with it. -/
theorem Laws.of_equiv {T : StackSystem.{v, u}} (e : S.Equiv T) (h : S.Laws) : T.Laws := by
  have ho := e.obj_bijective.2
  have hd := fun A B => (e.dia_bijective A B).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B E D₁ D₂
    obtain ⟨A, rfl⟩ := ho A
    obtain ⟨B, rfl⟩ := ho B
    obtain ⟨E, rfl⟩ := ho E
    obtain ⟨D₁, rfl⟩ := hd _ _ D₁
    obtain ⟨D₂, rfl⟩ := hd _ _ D₂
    obtain ⟨D, hD⟩ := h.exists_isStack D₁ D₂
    exact ⟨e.dia D, (e.isStack_iff _ _ _).2 hD⟩
  · intro A
    obtain ⟨A, rfl⟩ := ho A
    obtain ⟨U, hU⟩ := h.exists_isUnit A
    exact ⟨e.dia U, (e.isUnit_iff _).2 hU⟩
  · intro A B E D₁ D₂ D D' h₁ h₂
    obtain ⟨A, rfl⟩ := ho A
    obtain ⟨B, rfl⟩ := ho B
    obtain ⟨E, rfl⟩ := ho E
    obtain ⟨D₁, rfl⟩ := hd _ _ D₁
    obtain ⟨D₂, rfl⟩ := hd _ _ D₂
    obtain ⟨D, rfl⟩ := hd _ _ D
    obtain ⟨D', rfl⟩ := hd _ _ D'
    exact (e.eqvGen_iso_iff _ _).2
      (h.isStack_unique ((e.isStack_iff _ _ _).1 h₁) ((e.isStack_iff _ _ _).1 h₂))
  · intro A B E D₁ D₁' D₂ D D' r h₁ h₂
    obtain ⟨A, rfl⟩ := ho A
    obtain ⟨B, rfl⟩ := ho B
    obtain ⟨E, rfl⟩ := ho E
    obtain ⟨D₁, rfl⟩ := hd _ _ D₁
    obtain ⟨D₁', rfl⟩ := hd _ _ D₁'
    obtain ⟨D₂, rfl⟩ := hd _ _ D₂
    obtain ⟨D, rfl⟩ := hd _ _ D
    obtain ⟨D', rfl⟩ := hd _ _ D'
    exact (e.eqvGen_iso_iff _ _).2 (h.eqvGen_of_isStack ((e.eqvGen_iso_iff _ _).1 (.rel _ _ r))
      (.refl _) ((e.isStack_iff _ _ _).1 h₁) ((e.isStack_iff _ _ _).1 h₂))
  · intro A B E D₁ D₂ D₂' D D' r h₁ h₂
    obtain ⟨A, rfl⟩ := ho A
    obtain ⟨B, rfl⟩ := ho B
    obtain ⟨E, rfl⟩ := ho E
    obtain ⟨D₁, rfl⟩ := hd _ _ D₁
    obtain ⟨D₂, rfl⟩ := hd _ _ D₂
    obtain ⟨D₂', rfl⟩ := hd _ _ D₂'
    obtain ⟨D, rfl⟩ := hd _ _ D
    obtain ⟨D', rfl⟩ := hd _ _ D'
    exact (e.eqvGen_iso_iff _ _).2 (h.eqvGen_of_isStack (.refl _)
      ((e.eqvGen_iso_iff _ _).1 (.rel _ _ r)) ((e.isStack_iff _ _ _).1 h₁)
      ((e.isStack_iff _ _ _).1 h₂))
  · intro A B E F D₁ D₂ D₃ D₁₂ D₂₃ D D' h₁ h₂ h₃ h₄
    obtain ⟨A, rfl⟩ := ho A
    obtain ⟨B, rfl⟩ := ho B
    obtain ⟨E, rfl⟩ := ho E
    obtain ⟨F, rfl⟩ := ho F
    obtain ⟨D₁, rfl⟩ := hd _ _ D₁
    obtain ⟨D₂, rfl⟩ := hd _ _ D₂
    obtain ⟨D₃, rfl⟩ := hd _ _ D₃
    obtain ⟨D₁₂, rfl⟩ := hd _ _ D₁₂
    obtain ⟨D₂₃, rfl⟩ := hd _ _ D₂₃
    obtain ⟨D, rfl⟩ := hd _ _ D
    obtain ⟨D', rfl⟩ := hd _ _ D'
    exact (e.eqvGen_iso_iff _ _).2 (h.isStack_assoc ((e.isStack_iff _ _ _).1 h₁)
      ((e.isStack_iff _ _ _).1 h₂) ((e.isStack_iff _ _ _).1 h₃) ((e.isStack_iff _ _ _).1 h₄))
  · intro A U U' h₁ h₂
    obtain ⟨A, rfl⟩ := ho A
    obtain ⟨U, rfl⟩ := hd _ _ U
    obtain ⟨U', rfl⟩ := hd _ _ U'
    exact (e.eqvGen_iso_iff _ _).2
      (h.isUnit_unique ((e.isUnit_iff _).1 h₁) ((e.isUnit_iff _).1 h₂))
  · intro A B U D D' h₁ h₂
    obtain ⟨A, rfl⟩ := ho A
    obtain ⟨B, rfl⟩ := ho B
    obtain ⟨U, rfl⟩ := hd _ _ U
    obtain ⟨D, rfl⟩ := hd _ _ D
    obtain ⟨D', rfl⟩ := hd _ _ D'
    exact (e.eqvGen_iso_iff _ _).2
      (h.isUnit_isStack ((e.isUnit_iff _).1 h₁) ((e.isStack_iff _ _ _).1 h₂))
  · intro A B U D D' h₁ h₂
    obtain ⟨A, rfl⟩ := ho A
    obtain ⟨B, rfl⟩ := ho B
    obtain ⟨U, rfl⟩ := hd _ _ U
    obtain ⟨D, rfl⟩ := hd _ _ D
    obtain ⟨D', rfl⟩ := hd _ _ D'
    exact (e.eqvGen_iso_iff _ _).2
      (h.isStack_isUnit ((e.isUnit_iff _).1 h₁) ((e.isStack_iff _ _ _).1 h₂))

end StackSystem

end RibbonGraphB
