/-
Equivariant objects for the trivial action of a group are actions of the group.
-/
import Canon.TensorCat.Equivariantization.Monoidal
import Canon.TensorCat.GroupAction.Examples
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.FDRep
import Mathlib.CategoryTheory.Action.Monoidal

/-!
# The equivariantization for the trivial action

For the trivial action of a group `G` on a monoidal category `V`, an equivariant object is
an object `X` of `V` with isomorphisms `u g : X ≅ X` such that `u h ≫ u g = u (g * h)`,
that is, an action of `G` on `X`. This file makes the identification precise, against
Mathlib's category `Action V G`:

* `TensorCat.Equivariant.trivialEquivAction G V`: the equivalence between
  `Equivariant (GroupAction.trivial G V)` and `Action V G`; its functor
  `TensorCat.Equivariant.trivialToAction G V` is monoidal, and additive and linear when
  `V` is;
* `TensorCat.isTensorEquivalent_equivariant_trivial_fdRep`: the equivariantization of the
  finite dimensional vector spaces by `G` is tensor equivalent to the finite dimensional
  representations of `G`;
* `TensorCat.isFusion_equivariant_trivial_fgModuleCat`: it is a fusion category when `G`
  is finite of order invertible in the field.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

namespace Equivariant

variable {G : Type w} [Group G] {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-- For the trivial action, the structure isomorphisms of an equivariant object compose
like the group elements. -/
theorem trivial_u_comp (X : Equivariant (GroupAction.trivial G V)) (g h : G) :
    ((X.u h).hom : X.obj ⟶ X.obj) ≫ ((X.u g).hom : X.obj ⟶ X.obj) = (X.u (g * h)).hom := by
  have := X.comm g h
  simpa [GroupAction.trivial] using this

/-- For the trivial action, the structure isomorphism of the neutral element is the
identity. -/
theorem trivial_u_one (X : Equivariant (GroupAction.trivial G V)) :
    ((X.u 1).hom : X.obj ⟶ X.obj) = 𝟙 X.obj := by
  have h := trivial_u_comp X 1 1
  rw [mul_one] at h
  have h2 : ((X.u 1).hom : X.obj ⟶ X.obj) ≫ ((X.u 1).hom : X.obj ⟶ X.obj) =
      ((X.u 1).hom : X.obj ⟶ X.obj) ≫ 𝟙 X.obj := by rw [h, Category.comp_id]
  exact (cancel_epi ((X.u 1).hom)).1 h2

/-- The action of `G` on the underlying object of an equivariant object for the trivial
action: `g` acts by the structure isomorphism `u g`. -/
def trivialAction (X : Equivariant (GroupAction.trivial G V)) : Action V G where
  V := X.obj
  ρ :=
    { toFun := fun g => ((X.u g).hom : X.obj ⟶ X.obj)
      map_one' := trivial_u_one X
      map_mul' := fun g h => (trivial_u_comp X g h).symm }

/-- The object underlying the action of an equivariant object. -/
@[simp]
theorem trivialAction_V (X : Equivariant (GroupAction.trivial G V)) :
    (trivialAction X).V = X.obj := rfl

/-- The group element `g` acts on an equivariant object by its structure isomorphism. -/
theorem trivialAction_ρ (X : Equivariant (GroupAction.trivial G V)) (g : G) :
    (trivialAction X).ρ g = ((X.u g).hom : X.obj ⟶ X.obj) := rfl

variable (G V) in
/-- The functor from the equivariantization for the trivial action of `G` on `V` to the
category of actions of `G` on objects of `V`. -/
def trivialToAction : Equivariant (GroupAction.trivial G V) ⥤ Action V G where
  obj X := trivialAction X
  map {X Y} f :=
    { hom := f.1
      comm := fun g => by
        have := f.2 g
        simp only [GroupAction.trivial, Functor.id_map] at this
        exact this.symm }

/-- An action of `G` on an object of `V` as an equivariant object for the trivial action of
`G` on `V`. -/
def ofAction (A : Action V G) : Equivariant (GroupAction.trivial G V) where
  obj := A.V
  u g := (A.ρAut g : A.V ≅ A.V)
  comm g h := by
    simp only [GroupAction.trivial, Functor.id_map]
    change A.ρ h ≫ A.ρ g = 𝟙 _ ≫ A.ρ (g * h)
    rw [Category.id_comp, map_mul]
    rfl

variable (G V) in
/-- The functor from actions of `G` on objects of `V` to the equivariantization for the
trivial action of `G` on `V`. -/
def actionToTrivial : Action V G ⥤ Equivariant (GroupAction.trivial G V) where
  obj A := ofAction A
  map {A B} f := ⟨f.hom, fun g => (f.comm g).symm⟩

/-- An equivariant object for the trivial action is recovered from its action. -/
def ofActionTrivialActionIso (X : Equivariant (GroupAction.trivial G V)) :
    X ≅ ofAction (trivialAction X) :=
  isoMk (Iso.refl X.obj) (fun g => by
    exact (Category.id_comp (X := X.obj) (Y := X.obj) (X.u g).hom).trans
      (Category.comp_id (X := X.obj) (Y := X.obj) (X.u g).hom).symm)

/-- An action is recovered from its equivariant object. -/
def trivialActionOfActionIso (A : Action V G) : trivialAction (ofAction A) ≅ A :=
  Action.mkIso (Iso.refl A.V) (fun g => by
    change A.ρ g ≫ 𝟙 _ = 𝟙 _ ≫ A.ρ g
    rw [Category.id_comp, Category.comp_id])

variable (G V) in
/-- The equivalence between the equivariantization for the trivial action of `G` on `V` and
the category of actions of `G` on objects of `V`. -/
def trivialEquivAction : Equivariant (GroupAction.trivial G V) ≌ Action V G where
  functor := trivialToAction G V
  inverse := actionToTrivial G V
  unitIso := NatIso.ofComponents ofActionTrivialActionIso
    (fun {X Y} f => Subtype.ext (by
      change f.1 ≫ 𝟙 _ = 𝟙 _ ≫ f.1
      simp))
  counitIso := NatIso.ofComponents trivialActionOfActionIso
    (fun {A B} f => Action.hom_ext _ _ (by
      change f.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom
      simp))
  functor_unitIso_comp X := Action.hom_ext _ _ (by
    change 𝟙 X.obj ≫ 𝟙 X.obj = 𝟙 X.obj
    simp)

/-- The functor to actions is an equivalence of categories. -/
instance trivialToAction_isEquivalence : (trivialToAction G V).IsEquivalence :=
  (trivialEquivAction G V).isEquivalence_functor

/-- For the trivial action, the structure isomorphisms of a tensor product are the tensor
products of the structure isomorphisms. -/
theorem trivial_tensorObj_u (X Y : Equivariant (GroupAction.trivial G V)) (g : G) :
    (((X ⊗ Y).u g).hom : X.obj ⊗ Y.obj ⟶ X.obj ⊗ Y.obj) =
      (((X.u g).hom : X.obj ⟶ X.obj) ⊗ₘ ((Y.u g).hom : Y.obj ⟶ Y.obj)) :=
  Category.id_comp _

/-- For the trivial action, the structure isomorphisms of the unit object are identities. -/
theorem trivial_tensorUnit_u (g : G) :
    (((𝟙_ (Equivariant (GroupAction.trivial G V))).u g).hom : 𝟙_ V ⟶ 𝟙_ V) = 𝟙 (𝟙_ V) :=
  rfl

/-- The functor to actions is monoidal, with identities as structure isomorphisms. -/
instance trivialToAction_monoidal : (trivialToAction G V).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Action.mkIso (Iso.refl _) (fun g => by
        change 𝟙 (𝟙_ V) ≫ 𝟙 (𝟙_ V) = 𝟙 (𝟙_ V) ≫ 𝟙 (𝟙_ V)
        rfl)
      μIso := fun X Y => Action.mkIso (Iso.refl _) (fun g => by
        exact (Category.comp_id (X := X.obj ⊗ Y.obj) (Y := X.obj ⊗ Y.obj)
          (((X.u g).hom : X.obj ⟶ X.obj) ⊗ₘ ((Y.u g).hom : Y.obj ⟶ Y.obj))).trans
            ((trivial_tensorObj_u X Y g).symm.trans
              (Category.id_comp (X := X.obj ⊗ Y.obj) (Y := X.obj ⊗ Y.obj)
                ((X ⊗ Y).u g).hom).symm))
      μIso_hom_natural_left := fun {X Y} f X' => Action.hom_ext _ _ (by
        change f.1 ▷ X'.obj ≫ 𝟙 _ = 𝟙 _ ≫ f.1 ▷ X'.obj
        rw [Category.id_comp, Category.comp_id])
      μIso_hom_natural_right := fun {X Y} X' f => Action.hom_ext _ _ (by
        change X'.obj ◁ f.1 ≫ 𝟙 _ = 𝟙 _ ≫ X'.obj ◁ f.1
        rw [Category.id_comp, Category.comp_id])
      associativity := fun X Y Z => Action.hom_ext _ _ (by
        simp only [Action.comp_hom, Action.associator_hom_hom, Action.whiskerRight_hom,
          Action.whiskerLeft_hom]
        change 𝟙 (X.obj ⊗ Y.obj) ▷ Z.obj ≫ 𝟙 _ ≫ (α_ X.obj Y.obj Z.obj).hom =
          (α_ X.obj Y.obj Z.obj).hom ≫ X.obj ◁ 𝟙 (Y.obj ⊗ Z.obj) ≫ 𝟙 _
        simp)
      left_unitality := fun X => Action.hom_ext _ _ (by
        simp only [Action.comp_hom, Action.leftUnitor_hom_hom, Action.whiskerRight_hom]
        change (λ_ X.obj).hom = 𝟙 (𝟙_ V) ▷ X.obj ≫ 𝟙 _ ≫ (λ_ X.obj).hom
        simp)
      right_unitality := fun X => Action.hom_ext _ _ (by
        simp only [Action.comp_hom, Action.rightUnitor_hom_hom, Action.whiskerLeft_hom]
        change (ρ_ X.obj).hom = X.obj ◁ 𝟙 (𝟙_ V) ≫ 𝟙 _ ≫ (ρ_ X.obj).hom
        simp) }

end Equivariant

namespace Equivariant

variable (G : Type w) [Group G] (V : Type u) [Category.{v} V] [MonoidalCategory V]

/-- The functor to actions is additive. -/
instance trivialToAction_additive [Preadditive V] : (trivialToAction G V).Additive where
  map_add := rfl

/-- The functor to actions is linear. -/
instance trivialToAction_linear (k : Type*) [Semiring k] [Preadditive V] [Linear k V] :
    (trivialToAction G V).Linear k where
  map_smul _ _ := rfl

end Equivariant

section TensorEquivalence

universe w'

/-- The equivariantization of a linear monoidal category `V` for the trivial action of `G`
is tensor equivalent to the category of actions of `G` on objects of `V`. -/
theorem isTensorEquivalent_equivariant_trivial_action (k : Type w') [Field k]
    (G : Type w) [Group G] (V : Type u) [Category.{v} V] [MonoidalCategory V]
    [Preadditive V] [Linear k V] :
    IsTensorEquivalent k (Equivariant (GroupAction.trivial G V)) (Action V G) :=
  ⟨Equivariant.trivialToAction G V, inferInstance,
    IsTensorFunctor.of_isEquivalence _, inferInstance⟩

/-- The equivariantization of the finite dimensional vector spaces for the trivial action
of a group `G` is tensor equivalent to the finite dimensional representations of `G`. -/
theorem isTensorEquivalent_equivariant_trivial_fdRep (k G : Type u) [Field k] [Group G] :
    IsTensorEquivalent k (Equivariant (GroupAction.trivial G (FGModuleCat k))) (FDRep k G) :=
  isTensorEquivalent_equivariant_trivial_action k G (FGModuleCat k)

/-- The equivariantization of the finite dimensional vector spaces for the trivial action
of a finite group whose order is invertible in the field is a fusion category. -/
theorem isFusion_equivariant_trivial_fgModuleCat (k G : Type u) [Field k] [Group G]
    [Finite G] [NeZero (Nat.card G : k)] :
    IsFusion k (Equivariant (GroupAction.trivial G (FGModuleCat k))) :=
  haveI := fdRep_isFusion k G
  (isTensorEquivalent_equivariant_trivial_fdRep k G).symm.isFusion

end TensorEquivalence

end TensorCat
