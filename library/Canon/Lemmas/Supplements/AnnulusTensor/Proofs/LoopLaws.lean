/-
The laws of loops of an action, carried along functors of module categories.
-/
import Canon.Lemmas.Supplements.AnnulusTensor.RightLoops
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.Basic
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Loops of an action along a functor of module categories

An essentially surjective functor of right module categories that takes loops of one action to
natural automorphisms `Γ` of the other takes their laws along.

* `Supplements.isAnnulusModule_of_loopedAction`: then the inverses of `Γ` give a module category
  over the annulus.
-/

open CategoryTheory MonoidalCategory MonoidalRightAction Functor.OplaxRightLinear
open FactorizationHomology.Bridge (leftActionOfRight)

namespace Supplements

variable {A E M : Type*} [Category* A] [MonoidalCategory A] [Category* E] [Category* M]
  [MonoidalRightAction A M]

section Transport

variable [MonoidalRightAction A E] {Φ : E ⥤ M} [Φ.OplaxRightLinear A] {X : E} {m : M}
  (i : Φ.obj X ⟶ m)

/-- The image of a label acting on `X` goes to the label acting on `m`. -/
abbrev labelMap (x : A) : Φ.obj (X ⊙ᵣ x) ⟶ m ⊙ᵣ x :=
  δᵣ Φ X x ≫ i ⊵ᵣ x

theorem map_labelMap {x y : A} (f : x ⟶ y) :
    Φ.map (X ⊴ᵣ f) ≫ labelMap i y = labelMap i x ≫ m ⊴ᵣ f := by
  simp [labelMap, action_exchange]

theorem map_associator_hom (x y : A) :
    Φ.map (αᵣ X x y).hom ≫ labelMap (labelMap i x) y =
      labelMap i (x ⊗ y) ≫ (αᵣ m x y).hom := by
  have h := actionAssocIso_hom_naturality i (𝟙 x) (𝟙 y)
  simp only [id_tensorHom_id, actionHom_id] at h
  rw [labelMap, labelMap, labelMap, comp_actionHomLeft, Category.assoc, h,
    δᵣ_associativity_assoc]

theorem map_associator_inv (x y : A) :
    Φ.map (αᵣ X x y).inv ≫ labelMap i (x ⊗ y) =
      labelMap (labelMap i x) y ≫ (αᵣ m x y).inv := by
  rw [Iso.eq_comp_inv, Category.assoc, ← map_associator_hom, Iso.map_inv_hom_id_assoc]

variable {L : ∀ (X : E) (x : A), X ⊙ᵣ x ⟶ X ⊙ᵣ x} {Γ : ∀ (m : M) (x : A), m ⊙ᵣ x ⟶ m ⊙ᵣ x}
  (hΓ : ∀ {m m' : M} (f : m ⟶ m') (x : A), f ⊵ᵣ x ≫ Γ m' x = Γ m x ≫ f ⊵ᵣ x)
  (hl : ∀ (X : E) (x : A), Φ.map (L X x) ≫ δᵣ Φ X x = δᵣ Φ X x ≫ Γ (Φ.obj X) x)

include hΓ hl

theorem map_loop (x : A) : Φ.map (L X x) ≫ labelMap i x = labelMap i x ≫ Γ m x := by
  rw [labelMap, reassoc_of% hl, ← hΓ, Category.assoc]

theorem map_loop_act (x y : A) : Φ.map (L X x ⊵ᵣ y) ≫ labelMap (labelMap i x) y =
    labelMap (labelMap i x) y ≫ Γ m x ⊵ᵣ y := by
  rw [labelMap, δᵣ_naturality_left_assoc, ← comp_actionHomLeft, map_loop i hΓ hl,
    comp_actionHomLeft, Category.assoc]

variable [BraidedCategory A] [∀ (X : E) (x : A), IsIso (δᵣ Φ X x)] [Φ.EssSurj]

/-- The law of the loop of a disc beside another one is carried along. -/
theorem loop_act_of_map (hL : ∀ (X : E) (a b : A), L (X ⊙ᵣ a) b =
      (αᵣ X a b).inv ≫ X ⊴ᵣ (β_ b a).inv ≫ (αᵣ X b a).hom ≫ L X b ⊵ᵣ a ≫
        (αᵣ X b a).inv ≫ X ⊴ᵣ (β_ a b).inv ≫ (αᵣ X a b).hom) (m : M) (a b : A) :
    Γ (m ⊙ᵣ a) b = (αᵣ m a b).inv ≫ m ⊴ᵣ (β_ b a).inv ≫ (αᵣ m b a).hom ≫ Γ m b ⊵ᵣ a ≫
      (αᵣ m b a).inv ≫ m ⊴ᵣ (β_ a b).inv ≫ (αᵣ m a b).hom := by
  let i := (Φ.objObjPreimageIso m).hom
  rw [← cancel_epi (labelMap (labelMap i a) b), ← map_loop (labelMap i a) hΓ hl, hL]
  simp only [Φ.map_comp, Category.assoc, map_associator_hom, reassoc_of% map_associator_inv i,
    reassoc_of% map_labelMap i, reassoc_of% map_associator_hom i,
    reassoc_of% map_loop_act i hΓ hl]

/-- The law of the loop of two discs is carried along. -/
theorem loop_tensor_of_map (hL : ∀ (X : E) (a b : A), L X (a ⊗ b) =
      X ⊴ᵣ (β_ b a).inv ≫ X ⊴ᵣ (β_ a b).inv ≫ (αᵣ X a b).hom ≫ L (X ⊙ᵣ a) b ≫
        L X a ⊵ᵣ b ≫ (αᵣ X a b).inv) (m : M) (a b : A) :
    Γ m (a ⊗ b) = m ⊴ᵣ (β_ b a).inv ≫ m ⊴ᵣ (β_ a b).inv ≫ (αᵣ m a b).hom ≫
      Γ (m ⊙ᵣ a) b ≫ Γ m a ⊵ᵣ b ≫ (αᵣ m a b).inv := by
  let i := (Φ.objObjPreimageIso m).hom
  rw [← cancel_epi (labelMap i (a ⊗ b)), ← map_loop i hΓ hl, hL]
  simp only [Φ.map_comp, Category.assoc, map_associator_inv, reassoc_of% map_labelMap i,
    reassoc_of% map_associator_hom i, reassoc_of% map_loop_act i hΓ hl,
    reassoc_of% map_loop (labelMap i a) hΓ hl]

end Transport

attribute [local instance] endofunctorMonoidalCategory leftActionOfRight

/-- An essentially surjective functor of module categories that takes the loops of an action to
natural automorphisms `Γ` makes its target, with the inverses of `Γ`, a module category over the
annulus. -/
theorem isAnnulusModule_of_loopedAction [BraidedCategory A] {act : A ⥤ E ⥤ E} [act.Monoidal]
    (L : Canon.LoopedAction act) :
    letI := actionOfMonoidalFunctorToEndofunctor act
    ∀ {Φ : E ⥤ M} [Φ.OplaxRightLinear A] [Φ.EssSurj] [∀ (X : E) (x : A), IsIso (δᵣ Φ X x)]
      {Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a}
      (_ : ∀ {m m' : M} {a a' : A} (f : m ⟶ m') (g : a ⟶ a'),
        (f ⊙ᵣₘ g) ≫ (Γ m' a').hom = (Γ m a).hom ≫ (f ⊙ᵣₘ g))
      (_ : ∀ (X : E) (x : A),
        Φ.map ((L.loop x).hom.app X) ≫ δᵣ Φ X x = δᵣ Φ X x ≫ (Γ (Φ.obj X) x).hom),
      IsAnnulusModule fun (a : A) (m : M) => (Γ m a).symm := by
  let := actionOfMonoidalFunctorToEndofunctor act
  intro Φ _ _ _ Γ hΓ hl
  have hΓ' {m m' : M} (f : m ⟶ m') (x : A) :
      f ⊵ᵣ x ≫ (Γ m' x).hom = (Γ m x).hom ≫ f ⊵ᵣ x := by
    simpa using hΓ f (𝟙 x)
  refine isAnnulusModule_symm hΓ
    (loop_act_of_map (L := fun X x => (L.loop x).hom.app X) (Γ := fun m x => (Γ m x).hom) hΓ' hl
      fun X a b => L.loop_act b a X)
    (loop_tensor_of_map (L := fun X x => (L.loop x).hom.app X) (Γ := fun m x => (Γ m x).hom) hΓ' hl
      fun X a b => (L.loop_tensor a b X).trans ?_)
  rw [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rfl

end Supplements
