/-
Universal evaluations out of an object of a right module category, and the functor to the
modules over an algebra of internal endomorphisms.
-/
import Canon.CategoryTheory.Monoidal.Module.Twisted
import Canon.Lemmas.TensorCat.LaxLineator
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Retract

/-!
# Universal evaluations in a right module category

Let a monoidal category `C` act on the right on `D` and let `m` be an object of `D`. A morphism
`ev : m ⊙ᵣ h ⟶ n` is a universal evaluation when `f ↦ m ⊴ᵣ f ≫ ev` is a bijection from
`X ⟶ h` to `m ⊙ᵣ X ⟶ n` for every `X`, so that `h` is an internal Hom from `m` to `n`.

Given universal evaluations `ev n : m ⊙ᵣ h n ⟶ n` for all `n` and an action `u : m ⊙ᵣ A ⟶ m`
of an algebra `A` of `C`, the objects `h n` are left `A`-modules and `n ↦ h n` is a functor of
right module categories when `C` is rigid. It is an equivalence when `u` is itself a universal
evaluation, `m` generates `D` and every `A`-module is free.

* `TensorCat.RightAction.IsUniversalEvaluation`: the predicate.
* `TensorCat.RightAction.Evaluations`: a choice of universal evaluations out of `m`.
* `TensorCat.RightAction.Evaluations.toMod`: the functor `D ⥤ Mod C A`.
* `TensorCat.RightAction.Evaluations.toModRightLinear`: its right linear structure.
* `TensorCat.RightAction.Evaluations.toMod_isEquivalence`: the criterion.
-/

universe v u v₂ u₂

open CategoryTheory MonoidalCategory MonoidalRightAction MonObj

attribute [local instance] CategoryTheory.Mod.rightAction

namespace TensorCat

namespace RightAction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalRightAction C D]

/-- The morphism `ev : m ⊙ᵣ h ⟶ n` is a universal evaluation: every morphism `m ⊙ᵣ X ⟶ n` is
`m ⊴ᵣ f ≫ ev` for exactly one `f : X ⟶ h`. -/
def IsUniversalEvaluation {m n : D} {h : C} (ev : m ⊙ᵣ h ⟶ n) : Prop :=
  ∀ X : C, Function.Bijective fun f : X ⟶ h => m ⊴ᵣ f ≫ ev

/-- A triangle identity for an exact pairing, acted on from the right. -/
theorem coevaluation_evaluation_right (Y X : C) [ExactPairing Y X] (n : D) :
    (ρᵣ (n ⊙ᵣ X)).inv ≫ (n ⊙ᵣ X) ⊴ᵣ η_ Y X ≫ (αᵣ (n ⊙ᵣ X) Y X).hom ≫
      ((αᵣ n X Y).inv ≫ n ⊴ᵣ ε_ Y X ≫ (ρᵣ n).hom) ⊵ᵣ X = 𝟙 (n ⊙ᵣ X) := by
  have h := congrArg (fun f => n ⊴ᵣ f) (ExactPairing.coevaluation_evaluation Y X)
  simp only [actionHomRight_comp, whiskerRight_actionHomLeft, actionHomRight_whiskerRight,
    actionHom_rightUnitor] at h
  have ha : n ⊴ᵣ (α_ X Y X).inv = (αᵣ n X (Y ⊗ X)).hom ≫ (αᵣ (n ⊙ᵣ X) Y X).hom ≫
      (αᵣ n X Y).inv ⊵ᵣ X ≫ (αᵣ n (X ⊗ Y) X).inv := by
    rw [← cancel_epi (n ⊴ᵣ (α_ X Y X).hom), ← actionHomRight_comp, Iso.hom_inv_id,
      actionHomRight_id, actionHom_associator_assoc, hom_inv_actionHomLeft_assoc, Iso.hom_inv_id]
  have hl : n ⊴ᵣ (λ_ X).inv = (ρᵣ n).inv ⊵ᵣ X ≫ (αᵣ n (𝟙_ C) X).inv := by
    rw [← cancel_epi (n ⊴ᵣ (λ_ X).hom), ← actionHomRight_comp, Iso.hom_inv_id, actionHomRight_id,
      actionHom_leftUnitor]
    simp
  rw [ha, hl] at h
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at h
  have h' : (n ⊙ᵣ X) ⊴ᵣ η_ Y X ≫ (αᵣ (n ⊙ᵣ X) Y X).hom ≫ (αᵣ n X Y).inv ⊵ᵣ X ≫
      (n ⊴ᵣ ε_ Y X) ⊵ᵣ X = (ρᵣ (n ⊙ᵣ X)).hom ≫ (ρᵣ n).inv ⊵ᵣ X := by
    rw [← cancel_epi (αᵣ n X (𝟙_ C)).hom, ← cancel_mono (αᵣ n (𝟙_ C) X).inv]
    simpa only [Category.assoc] using h
  simp only [comp_actionHomLeft]
  rw [reassoc_of% h']
  simp

/-- A choice, for every object `n`, of an internal Hom from `m` to `n`. -/
structure Evaluations (C : Type u) [Category.{v} C] [MonoidalCategory C] {D : Type u₂}
    [Category.{v₂} D] [MonoidalRightAction C D] (m : D) where
  /-- The internal Hom from `m` to an object. -/
  obj : D → C
  /-- Its evaluation. -/
  ev (n : D) : m ⊙ᵣ obj n ⟶ n
  /-- The evaluations are universal. -/
  universal (n : D) : IsUniversalEvaluation (ev n)

namespace Evaluations

variable {m : D} (E : Evaluations C m)

/-- The morphism to the internal Hom whose evaluation is a given morphism. -/
noncomputable def lift {X : C} {n : D} (g : m ⊙ᵣ X ⟶ n) : X ⟶ E.obj n :=
  ((E.universal n X).surjective g).choose

/-- The evaluation of the lift is the given morphism. -/
@[reassoc]
theorem lift_ev {X : C} {n : D} (g : m ⊙ᵣ X ⟶ n) : m ⊴ᵣ E.lift g ≫ E.ev n = g :=
  ((E.universal n X).surjective g).choose_spec

/-- Morphisms into an internal Hom agree when their evaluations agree. -/
theorem hom_ext {X : C} {n : D} {f f' : X ⟶ E.obj n}
    (h : m ⊴ᵣ f ≫ E.ev n = m ⊴ᵣ f' ≫ E.ev n) : f = f' :=
  (E.universal n X).injective h

/-- The morphism of internal Homs induced by a morphism of `D`. -/
noncomputable def map {n n' : D} (f : n ⟶ n') : E.obj n ⟶ E.obj n' :=
  E.lift (E.ev n ≫ f)

/-- The evaluation of the induced morphism. -/
@[reassoc]
theorem map_ev {n n' : D} (f : n ⟶ n') : m ⊴ᵣ E.map f ≫ E.ev n' = E.ev n ≫ f :=
  E.lift_ev _

/-- An identity induces the identity. -/
theorem map_id (n : D) : E.map (𝟙 n) = 𝟙 (E.obj n) :=
  E.hom_ext (by rw [map_ev, actionHomRight_id, Category.id_comp, Category.comp_id])

/-- A composite induces the composite. -/
@[reassoc]
theorem map_comp {n₁ n₂ n₃ : D} (f : n₁ ⟶ n₂) (g : n₂ ⟶ n₃) :
    E.map (f ≫ g) = E.map f ≫ E.map g :=
  E.hom_ext (by rw [map_ev, actionHomRight_comp, Category.assoc, map_ev, map_ev_assoc])

/-- A morphism of modules whose underlying morphism is an isomorphism is an isomorphism. -/
theorem isIso_of_isIso_hom {A : C} [MonObj A] {M N : Mod C A} (f : M ⟶ N) (hf : IsIso f.hom) :
    IsIso f := by
  have h := f.isModHom.smul_hom
  have hi : γ[A, N.X] ≫ inv f.hom = A ◁ inv f.hom ≫ γ[A, M.X] := by
    rw [IsIso.comp_inv_eq, Category.assoc, h]
    exact ((whiskerLeft_comp_assoc A (inv f.hom) f.hom _).symm.trans (by
      rw [IsIso.inv_hom_id, whiskerLeft_id, Category.id_comp])).symm
  exact ⟨Mod.Hom.mk' (inv f.hom) hi, Mod.hom_ext _ _ (IsIso.hom_inv_id f.hom),
    Mod.hom_ext _ _ (IsIso.inv_hom_id f.hom)⟩

/-! ### The lineator -/

/-- The morphism `Hom(m, n) ⊗ X ⟶ Hom(m, n ⊙ᵣ X)`: its evaluation is the evaluation of
`Hom(m, n)` acted on by `X`. -/
noncomputable def tau (n : D) (X : C) : E.obj n ⊗ X ⟶ E.obj (n ⊙ᵣ X) :=
  E.lift ((αᵣ m (E.obj n) X).hom ≫ E.ev n ⊵ᵣ X)

/-- The evaluation of the lineator. -/
@[reassoc]
theorem tau_ev (n : D) (X : C) :
    m ⊴ᵣ E.tau n X ≫ E.ev (n ⊙ᵣ X) = (αᵣ m (E.obj n) X).hom ≫ E.ev n ⊵ᵣ X :=
  E.lift_ev _

/-- The lineator is natural in the acting object. -/
@[reassoc]
theorem tau_naturality_right (n : D) {X X' : C} (f : X ⟶ X') :
    E.obj n ◁ f ≫ E.tau n X' = E.tau n X ≫ E.map (n ⊴ᵣ f) := by
  apply E.hom_ext
  simp only [actionHomRight_comp, Category.assoc, map_ev, tau_ev, tau_ev_assoc,
    whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [action_exchange]

/-- The lineator is natural in the object acted on. -/
@[reassoc]
theorem tau_naturality_left {n n' : D} (g : n ⟶ n') (X : C) :
    E.map g ▷ X ≫ E.tau n' X = E.tau n X ≫ E.map (g ⊵ᵣ X) := by
  apply E.hom_ext
  simp only [actionHomRight_comp, Category.assoc, map_ev, tau_ev, tau_ev_assoc,
    actionHomRight_whiskerRight, Iso.inv_hom_id_assoc]
  rw [← comp_actionHomLeft, map_ev, comp_actionHomLeft]

/-- The lineator is compatible with the associators. -/
@[reassoc]
theorem tau_associativity (n : D) (X Y : C) :
    E.tau n (X ⊗ Y) ≫ E.map (αᵣ n X Y).hom =
      (α_ (E.obj n) X Y).inv ≫ E.tau n X ▷ Y ≫ E.tau (n ⊙ᵣ X) Y := by
  apply E.hom_ext
  have ha : m ⊴ᵣ (α_ (E.obj n) X Y).inv = (αᵣ m (E.obj n) (X ⊗ Y)).hom ≫
      (αᵣ (m ⊙ᵣ E.obj n) X Y).hom ≫ (αᵣ m (E.obj n) X).inv ⊵ᵣ Y ≫
        (αᵣ m (E.obj n ⊗ X) Y).inv := by
    rw [← cancel_epi (m ⊴ᵣ (α_ (E.obj n) X Y).hom), ← actionHomRight_comp, Iso.hom_inv_id,
      actionHomRight_id, actionHom_associator_assoc, hom_inv_actionHomLeft_assoc, Iso.hom_inv_id]
  simp only [actionHomRight_comp, Category.assoc, map_ev, tau_ev, tau_ev_assoc,
    actionHomRight_whiskerRight, Iso.inv_hom_id_assoc, ha]
  rw [← comp_actionHomLeft, tau_ev, comp_actionHomLeft, inv_hom_actionHomLeft_assoc,
    actionHomLeft_tensor_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The lineator is compatible with the unitors. -/
theorem tau_unitality (n : D) :
    (ρ_ (E.obj n)).hom = E.tau n (𝟙_ C) ≫ E.map (ρᵣ n).hom := by
  apply E.hom_ext
  simp only [actionHomRight_comp, Category.assoc, map_ev, tau_ev_assoc, actionHom_rightUnitor]
  rw [actionUnitIso_hom_naturality]

/-- The lineator at an object with a left dual is an isomorphism. -/
theorem isIso_tau (n : D) (Y X : C) [ExactPairing Y X] : IsIso (E.tau n X) := by
  let e : (n ⊙ᵣ X) ⊙ᵣ Y ⟶ n := (αᵣ n X Y).inv ≫ n ⊴ᵣ ε_ Y X ≫ (ρᵣ n).hom
  let σ : E.obj (n ⊙ᵣ X) ⟶ E.obj n ⊗ X :=
    (ρ_ (E.obj (n ⊙ᵣ X))).inv ≫ E.obj (n ⊙ᵣ X) ◁ η_ Y X ≫
      (α_ (E.obj (n ⊙ᵣ X)) Y X).inv ≫ (E.tau (n ⊙ᵣ X) Y ≫ E.map e) ▷ X
  refine ⟨σ, ?_, ?_⟩
  · have h1 : E.tau n X ▷ Y ≫ E.tau (n ⊙ᵣ X) Y ≫ E.map e =
        (α_ (E.obj n) X Y).hom ≫ E.obj n ◁ ε_ Y X ≫ (ρ_ (E.obj n)).hom := by
      have h2 := E.tau_associativity_assoc n X Y (E.map e)
      rw [← E.map_comp, Iso.hom_inv_id_assoc, E.map_comp, ← E.tau_naturality_right_assoc,
        ← E.tau_unitality] at h2
      rw [h2, Iso.hom_inv_id_assoc]
    calc E.tau n X ≫ σ
        = (ρ_ (E.obj n ⊗ X)).inv ≫ (E.obj n ⊗ X) ◁ η_ Y X ≫ (α_ (E.obj n ⊗ X) Y X).inv ≫
            (E.tau n X ▷ Y ≫ E.tau (n ⊙ᵣ X) Y ≫ E.map e) ▷ X := by
          simp only [σ, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
            associator_inv_naturality_left_assoc, comp_whiskerRight]
      _ = 𝟙 _ ⊗≫ E.obj n ◁ (X ◁ η_ Y X ≫ (α_ X Y X).inv ≫ ε_ Y X ▷ X) ⊗≫ 𝟙 _ := by
          rw [h1]
          monoidal
      _ = 𝟙 (E.obj n ⊗ X) := by
          rw [ExactPairing.coevaluation_evaluation]
          monoidal
  · have h1 : (α_ (E.obj (n ⊙ᵣ X)) Y X).inv ≫ E.tau (n ⊙ᵣ X) Y ▷ X ≫
        E.tau ((n ⊙ᵣ X) ⊙ᵣ Y) X =
          E.tau (n ⊙ᵣ X) (Y ⊗ X) ≫ E.map (αᵣ (n ⊙ᵣ X) Y X).hom :=
      (E.tau_associativity (n ⊙ᵣ X) Y X).symm
    have h2 : (ρ_ (E.obj (n ⊙ᵣ X))).inv ≫ E.tau (n ⊙ᵣ X) (𝟙_ C) =
        E.map (ρᵣ (n ⊙ᵣ X)).inv := by
      rw [Iso.inv_comp_eq, E.tau_unitality, Category.assoc, ← E.map_comp, Iso.hom_inv_id,
        E.map_id, Category.comp_id]
    simp only [σ, Category.assoc, comp_whiskerRight, E.tau_naturality_left]
    rw [reassoc_of% h1, E.tau_naturality_right_assoc, reassoc_of% h2, ← E.map_comp,
      ← E.map_comp, ← E.map_comp, coevaluation_evaluation_right, E.map_id]

/-! ### The modules -/

section Modules

variable {A : C} [MonObj A] (u : m ⊙ᵣ A ⟶ m)

/-- The action `A ⊗ Hom(m, n) ⟶ Hom(m, n)` coming from an action of `A` on `m`. -/
noncomputable def act (n : D) : A ⊗ E.obj n ⟶ E.obj n :=
  E.lift ((αᵣ m A (E.obj n)).hom ≫ u ⊵ᵣ E.obj n ≫ E.ev n)

omit [MonObj A] in
/-- The evaluation of the action. -/
@[reassoc]
theorem act_ev (n : D) :
    m ⊴ᵣ E.act u n ≫ E.ev n = (αᵣ m A (E.obj n)).hom ≫ u ⊵ᵣ E.obj n ≫ E.ev n :=
  E.lift_ev _

omit [MonObj A] in
/-- The action is natural. -/
@[reassoc]
theorem act_naturality {n n' : D} (f : n ⟶ n') :
    E.act u n ≫ E.map f = A ◁ E.map f ≫ E.act u n' := by
  apply E.hom_ext
  simp only [actionHomRight_comp, Category.assoc, map_ev, act_ev, act_ev_assoc,
    whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [action_exchange_assoc, map_ev]

omit [MonObj A] in
/-- The lineator commutes with the actions. -/
@[reassoc]
theorem act_tau (n : D) (X : C) :
    ((α_ A (E.obj n) X).inv ≫ E.act u n ▷ X) ≫ E.tau n X =
      A ◁ E.tau n X ≫ E.act u (n ⊙ᵣ X) := by
  apply E.hom_ext
  have ha : m ⊴ᵣ (α_ A (E.obj n) X).inv = (αᵣ m A (E.obj n ⊗ X)).hom ≫
      (αᵣ (m ⊙ᵣ A) (E.obj n) X).hom ≫ (αᵣ m A (E.obj n)).inv ⊵ᵣ X ≫
        (αᵣ m (A ⊗ E.obj n) X).inv := by
    rw [← cancel_epi (m ⊴ᵣ (α_ A (E.obj n) X).hom), ← actionHomRight_comp, Iso.hom_inv_id,
      actionHomRight_id, actionHom_associator_assoc, hom_inv_actionHomLeft_assoc, Iso.hom_inv_id]
  simp only [actionHomRight_comp, Category.assoc, act_ev, tau_ev, actionHomRight_whiskerRight,
    whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc, ha]
  rw [← comp_actionHomLeft, act_ev, comp_actionHomLeft, inv_hom_actionHomLeft_assoc,
    action_exchange_assoc, tau_ev, comp_actionHomLeft, actionHomLeft_tensor_assoc,
    Iso.inv_hom_id_assoc]

variable (hone : m ⊴ᵣ η[A] ≫ u = (ρᵣ m).hom)
  (hmul : m ⊴ᵣ μ[A] ≫ u = (αᵣ m A A).hom ≫ u ⊵ᵣ A ≫ u)

include hone in
/-- The action is unital. -/
theorem one_act (n : D) : η[A] ▷ E.obj n ≫ E.act u n = (λ_ (E.obj n)).hom := by
  apply E.hom_ext
  simp only [actionHomRight_comp, Category.assoc, act_ev, actionHomRight_whiskerRight,
    Iso.inv_hom_id_assoc, actionHom_leftUnitor]
  rw [← comp_actionHomLeft_assoc, hone]

include hmul in
/-- The action is associative. -/
theorem mul_act (n : D) : μ[A] ▷ E.obj n ≫ E.act u n =
    (α_ A A (E.obj n)).hom ≫ A ◁ E.act u n ≫ E.act u n := by
  apply E.hom_ext
  simp only [actionHomRight_comp, Category.assoc, act_ev, actionHomRight_whiskerRight,
    whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [← comp_actionHomLeft_assoc, hmul, comp_actionHomLeft, comp_actionHomLeft,
    action_exchange_assoc, act_ev, actionHomLeft_tensor_assoc, Iso.inv_hom_id_assoc,
    actionHom_associator_assoc]
  simp only [Category.assoc]

/-- The functor `n ↦ Hom(m, n)` to left `A`-modules. -/
noncomputable def toMod : D ⥤ Mod C A where
  obj n :=
    { X := E.obj n
      mod :=
        { smul := E.act u n
          one_smul := E.one_act u hone n
          mul_smul := E.mul_act u hmul n } }
  map f := Mod.Hom.mk' (E.map f) (E.act_naturality u f)
  map_id n := Mod.hom_ext _ _ (E.map_id n)
  map_comp f g := Mod.hom_ext _ _ (E.map_comp f g)

/-- The lineator as an isomorphism of modules, in a category with left duals. -/
noncomputable def toModLineator [LeftRigidCategory C] (n : D) (X : C) :
    (E.toMod u hone hmul).obj n ⊙ᵣ X ≅ (E.toMod u hone hmul).obj (n ⊙ᵣ X) :=
  let f : (E.toMod u hone hmul).obj n ⊙ᵣ X ⟶ (E.toMod u hone hmul).obj (n ⊙ᵣ X) :=
    Mod.Hom.mk' (E.tau n X) (E.act_tau u n X)
  haveI : IsIso f := isIso_of_isIso_hom f (E.isIso_tau n (ᘁX) X)
  asIso f

/-- The functor to modules is a functor of right module categories. -/
@[instance_reducible]
noncomputable def toModRightLinear [LeftRigidCategory C] :
    (E.toMod u hone hmul).RightLinear C :=
  rightLinearOfLaxLineator (E.toMod u hone hmul) (E.toModLineator u hone hmul)
    (fun n _ _ f => Mod.hom_ext _ _ (E.tau_naturality_right n f))
    (fun g X => Mod.hom_ext _ _ (E.tau_naturality_left g X))
    (fun n X Y => Mod.hom_ext _ _ (E.tau_associativity n X Y))
    (fun n => Mod.hom_ext _ _ (E.tau_unitality n))

/-! ### The equivalence -/

/-- The coevaluation `X ⟶ Hom(m, m ⊙ᵣ X)`. -/
noncomputable def coev (X : C) : X ⟶ E.obj (m ⊙ᵣ X) := E.lift (𝟙 (m ⊙ᵣ X))

omit [MonObj A] in
/-- When `u` is a universal evaluation, `A` is the internal Hom from `m` to `m`, so that
`Hom(m, m ⊙ᵣ X)` is the free module on `X`, spanned by the coevaluation. -/
theorem isIso_whiskerLeft_coev_act [LeftRigidCategory C] (hA : IsUniversalEvaluation u) (X : C) :
    IsIso (A ◁ E.coev X ≫ E.act u (m ⊙ᵣ X)) := by
  have hθ : IsIso (E.lift u : A ⟶ E.obj m) := by
    refine ⟨((hA (E.obj m)).surjective (E.ev m)).choose, ?_, ?_⟩
    · apply (hA A).injective
      change m ⊴ᵣ _ ≫ u = m ⊴ᵣ 𝟙 A ≫ u
      rw [actionHomRight_comp, Category.assoc,
        show m ⊴ᵣ ((hA (E.obj m)).surjective (E.ev m)).choose ≫ u = E.ev m from
          ((hA (E.obj m)).surjective (E.ev m)).choose_spec,
        lift_ev, actionHomRight_id, Category.id_comp]
    · apply E.hom_ext
      rw [actionHomRight_comp, Category.assoc, lift_ev,
        show m ⊴ᵣ ((hA (E.obj m)).surjective (E.ev m)).choose ≫ u = E.ev m from
          ((hA (E.obj m)).surjective (E.ev m)).choose_spec,
        actionHomRight_id, Category.id_comp]
  have := E.isIso_tau m (ᘁX) X
  have h : A ◁ E.coev X ≫ E.act u (m ⊙ᵣ X) = E.lift u ▷ X ≫ E.tau m X := by
    apply E.hom_ext
    simp only [actionHomRight_comp, Category.assoc, act_ev, tau_ev, actionHomRight_whiskerRight,
      whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc]
    rw [action_exchange_assoc, coev, lift_ev, Category.comp_id, ← comp_actionHomLeft, lift_ev]
  rw [h]
  infer_instance

/-- Each morphism out of an object generated by `m` is determined by its image. -/
theorem toMod_faithful (hgen : ∀ n : D, ∃ X : C, Nonempty (Retract n (m ⊙ᵣ X))) :
    (E.toMod u hone hmul).Faithful := by
  refine ⟨fun {n n'} f g h => ?_⟩
  obtain ⟨X, ⟨r⟩⟩ := hgen n
  have h' : E.map f = E.map g := congrArg Mod.Hom.hom h
  have hr : r.r ≫ f = r.r ≫ g := by
    rw [← E.lift_ev r.r, Category.assoc, Category.assoc, ← map_ev, ← map_ev, h']
  calc f = r.i ≫ r.r ≫ f := by simp
    _ = r.i ≫ r.r ≫ g := by rw [hr]
    _ = g := by simp

/-- Every morphism of modules between internal Homs is induced by a morphism of `D`. -/
theorem toMod_full [LeftRigidCategory C] (hA : IsUniversalEvaluation u)
    (hgen : ∀ n : D, ∃ X : C, Nonempty (Retract n (m ⊙ᵣ X))) :
    (E.toMod u hone hmul).Full := by
  refine ⟨fun {n n'} φ => ?_⟩
  obtain ⟨X, ⟨r⟩⟩ := hgen n
  have := E.isIso_whiskerLeft_coev_act u hA X
  obtain ⟨ψ, hψ, hφ⟩ : ∃ ψ : E.obj n ⟶ E.obj n', ψ = φ.hom ∧
      E.act u n ≫ ψ = A ◁ ψ ≫ E.act u n' := ⟨φ.hom, rfl, φ.isModHom.smul_hom⟩
  let g : m ⊙ᵣ X ⟶ n' := m ⊴ᵣ (E.coev X ≫ E.map r.r ≫ ψ) ≫ E.ev n'
  have h1 : E.coev X ≫ E.map g = E.coev X ≫ E.map r.r ≫ ψ := by
    apply E.hom_ext
    rw [actionHomRight_comp, Category.assoc, map_ev, coev, lift_ev_assoc,
      Category.id_comp]
    rfl
  have h2 : E.map g = E.map r.r ≫ ψ := by
    rw [← cancel_epi (A ◁ E.coev X ≫ E.act u (m ⊙ᵣ X)), Category.assoc, Category.assoc,
      act_naturality, act_naturality_assoc, hφ, ← whiskerLeft_comp_assoc, h1]
    simp only [whiskerLeft_comp, Category.assoc]
  refine ⟨r.i ≫ g, Mod.hom_ext _ _ (Eq.trans ?_ hψ)⟩
  change E.map (r.i ≫ g) = ψ
  rw [map_comp, h2, ← map_comp_assoc, r.retract, map_id, Category.id_comp]

/-- Free modules are internal Homs out of `m`. -/
theorem nonempty_free_iso_toMod [LeftRigidCategory C] (hA : IsUniversalEvaluation u) (X : C) :
    Nonempty (Mod.regular A ⊙ᵣ X ≅ (E.toMod u hone hmul).obj (m ⊙ᵣ X)) := by
  have := E.isIso_whiskerLeft_coev_act u hA X
  let f : Mod.regular A ⊙ᵣ X ⟶ (E.toMod u hone hmul).obj (m ⊙ᵣ X) :=
    Mod.Hom.mk' (A ◁ E.coev X ≫ E.act u (m ⊙ᵣ X)) (by
      change ((α_ A A X).inv ≫ μ[A] ▷ X) ≫ A ◁ E.coev X ≫ E.act u (m ⊙ᵣ X) =
        A ◁ (A ◁ E.coev X ≫ E.act u (m ⊙ᵣ X)) ≫ E.act u (m ⊙ᵣ X)
      rw [Category.assoc, ← whisker_exchange_assoc, E.mul_act u hmul]
      monoidal)
  have := isIso_of_isIso_hom f this
  exact ⟨asIso f⟩

/-- The functor to modules is an equivalence when `u` is a universal evaluation, `m` generates
`D` and every module is free. -/
theorem toMod_isEquivalence [LeftRigidCategory C] (hA : IsUniversalEvaluation u)
    (hgen : ∀ n : D, ∃ X : C, Nonempty (Retract n (m ⊙ᵣ X)))
    (hfree : ∀ N : Mod C A, ∃ X : C, Nonempty (N ≅ Mod.regular A ⊙ᵣ X)) :
    (E.toMod u hone hmul).IsEquivalence := by
  have h1 := E.toMod_faithful u hone hmul hgen
  have h2 := E.toMod_full u hone hmul hA hgen
  have h3 : (E.toMod u hone hmul).EssSurj := by
    refine ⟨fun N => ?_⟩
    obtain ⟨X, ⟨e⟩⟩ := hfree N
    obtain ⟨e'⟩ := E.nonempty_free_iso_toMod u hone hmul hA X
    exact ⟨m ⊙ᵣ X, ⟨(e ≪≫ e').symm⟩⟩
  exact { }

end Modules

end Evaluations

end RightAction

end TensorCat
