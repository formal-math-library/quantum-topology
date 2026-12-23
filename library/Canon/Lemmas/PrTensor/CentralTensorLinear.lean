/-
The tensor products with a fixed object as module functors for the actions through a functor
to the Drinfeld centre.
-/
import Canon.PrTensor.Central

/-!
# Tensoring in a central algebra commutes with the actions

Let `C` be an `A`–`B`-central algebra. `A` acts on `C` by `a ⊙ₗ c = F (a ⊠ 𝟙) ⊗ c` and `B`
by `c ⊙ᵣ b = c ⊗ F (𝟙 ⊠ b)`. This file writes the structure isomorphisms of the two actions
out, and shows that for a fixed object `X` of `C` the functors `X ⊗ -` and `- ⊗ X` commute
with each of the actions, by the associator and, where the central object has to cross `X`,
by its half-braiding.

* `PrTensor.CentralAlg.tensorRightRightLinear`, `tensorLeftRightLinear`: `- ⊗ X` and `X ⊗ -`
  commute with the right action.
* `PrTensor.CentralAlg.tensorRightLeftLinear`, `tensorLeftLeftLinear`: `- ⊗ X` and `X ⊗ -`
  commute with the left action.
-/

universe u

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

section Crossing

variable {M : Type*} [Category M] [MonoidalCategory M]

/-- A morphism `g : t ⟶ y ⊗ z` that commutes with crossings over `X`, between the crossings
of `t` and of `y`, `z` behind an object `c`. -/
private theorem crossing_split {c X t y z : M} (g : t ⟶ y ⊗ z) (st : t ⊗ X ⟶ X ⊗ t)
    (sy : y ⊗ X ⟶ X ⊗ y) (sz : z ⊗ X ⟶ X ⊗ z)
    (h : g ▷ X ≫ (α_ y z X).hom ≫ y ◁ sz ≫ (α_ y X z).inv ≫ sy ▷ z ≫ (α_ X y z).hom =
      st ≫ X ◁ g) :
    ((α_ c t X).hom ≫ c ◁ st ≫ (α_ c X t).inv) ≫ (c ⊗ X) ◁ g ≫ (α_ (c ⊗ X) y z).inv =
      ((c ◁ g ≫ (α_ c y z).inv) ▷ X) ≫
        ((α_ (c ⊗ y) z X).hom ≫ (c ⊗ y) ◁ sz ≫ (α_ (c ⊗ y) X z).inv) ≫
          ((α_ c y X).hom ≫ c ◁ sy ≫ (α_ c X y).inv) ▷ z := by
  calc
    _ = 𝟙 _ ⊗≫ c ◁ (st ≫ X ◁ g) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← h]; monoidal

/-- A morphism `g : t ⟶ 𝟙` that commutes with crossings over `X`, behind an object `c`. -/
private theorem crossing_unit {c X t : M} (g : t ⟶ 𝟙_ M) (st : t ⊗ X ⟶ X ⊗ t)
    (h : g ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv = st ≫ X ◁ g) :
    ((α_ c t X).hom ≫ c ◁ st ≫ (α_ c X t).inv) ≫ (c ⊗ X) ◁ g ≫ (ρ_ (c ⊗ X)).hom =
      (c ◁ g ≫ (ρ_ c).hom) ▷ X := by
  calc
    _ = 𝟙 _ ⊗≫ c ◁ (st ≫ X ◁ g) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← h]; monoidal

/-- A morphism `g : t ⟶ y ⊗ z` that commutes with crossings under `X`, between the crossings
of `t` and of `y`, `z` in front of an object `c`. -/
private theorem crossing_split' {c X t y z : M} (g : t ⟶ y ⊗ z) (st : X ⊗ t ⟶ t ⊗ X)
    (sy : X ⊗ y ⟶ y ⊗ X) (sz : X ⊗ z ⟶ z ⊗ X)
    (h : X ◁ g ≫ (α_ X y z).inv ≫ sy ▷ z ≫ (α_ y X z).hom ≫ y ◁ sz ≫ (α_ y z X).inv =
      st ≫ g ▷ X) :
    ((α_ X t c).inv ≫ st ▷ c ≫ (α_ t X c).hom) ≫ g ▷ (X ⊗ c) ≫ (α_ y z (X ⊗ c)).hom =
      (X ◁ (g ▷ c ≫ (α_ y z c).hom)) ≫
        ((α_ X y (z ⊗ c)).inv ≫ sy ▷ (z ⊗ c) ≫ (α_ y X (z ⊗ c)).hom) ≫
          y ◁ ((α_ X z c).inv ≫ sz ▷ c ≫ (α_ z X c).hom) := by
  calc
    _ = 𝟙 _ ⊗≫ (st ≫ g ▷ X) ▷ c ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← h]; monoidal

/-- A morphism `g : t ⟶ 𝟙` that commutes with crossings under `X`, in front of an object
`c`. -/
private theorem crossing_unit' {c X t : M} (g : t ⟶ 𝟙_ M) (st : X ⊗ t ⟶ t ⊗ X)
    (h : X ◁ g ≫ (ρ_ X).hom ≫ (λ_ X).inv = st ≫ g ▷ X) :
    ((α_ X t c).inv ≫ st ▷ c ≫ (α_ t X c).hom) ≫ g ▷ (X ⊗ c) ≫ (λ_ (X ⊗ c)).hom =
      X ◁ (g ▷ c ≫ (λ_ c).hom) := by
  calc
    _ = 𝟙 _ ⊗≫ (st ≫ g ▷ X) ▷ c ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← h]; monoidal

end Crossing

namespace CentralAlg

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction

variable {k : Type u} [Field k] {A B : BrTensCat k} (C : CentralAlg A B)

/-- The associator of the right action: the inverse tensor constraint of the central functor,
then the inverse associator. -/
theorem rightAction_actionAssocIso_hom (c : C.carrier) (b b' : B.carrier) :
    (αᵣ c b b').hom =
      c ◁ (δ C.right b b').f ≫ (α_ c (C.right.obj b).1 (C.right.obj b').1).inv := by
  exact congrArg (fun t => c ◁ t ≫ (α_ c (C.right.obj b).1 (C.right.obj b').1).inv)
    (Category.comp_id (δ C.right b b').f)

/-- The unitor of the right action: the inverse unit constraint of the central functor, then
the right unitor. -/
theorem rightAction_actionUnitIso_hom (c : C.carrier) :
    (ρᵣ c : c ⊙ᵣ 𝟙_ B.carrier ≅ c).hom = c ◁ (η C.right).f ≫ (ρ_ c).hom := by
  exact congrArg (fun t => c ◁ t ≫ (ρ_ c).hom) (Category.comp_id (η C.right).f)

/-- The associator of the left action: the inverse tensor constraint of the central functor,
then the associator. -/
theorem leftAction_actionAssocIso_hom (c : C.carrier) (a a' : A.carrier) :
    (αₗ a a' c).hom =
      (δ C.left a a').f ▷ c ≫ (α_ (C.left.obj a).1 (C.left.obj a').1 c).hom := by
  exact congrArg (fun t => t ▷ c ≫ (α_ (C.left.obj a).1 (C.left.obj a').1 c).hom)
    (Category.comp_id (δ C.left a a').f)

/-- The unitor of the left action: the inverse unit constraint of the central functor, then
the left unitor. -/
theorem leftAction_actionUnitIso_hom (c : C.carrier) :
    (λₗ c : 𝟙_ A.carrier ⊙ₗ c ≅ c).hom = (η C.left).f ▷ c ≫ (λ_ c).hom := by
  exact congrArg (fun t => t ▷ c ≫ (λ_ c).hom) (Category.comp_id (η C.left).f)

/-- `- ⊗ X` commutes with the right action: the half-braiding of `F (𝟙 ⊠ b)` moves it
across `X`. -/
@[reducible]
noncomputable def tensorRightRightLinear (X : C.carrier) :
    (tensorRight X).RightLinear B.carrier :=
  TensorCat.rightLinearOfLineator (tensorRight X)
    (fun c b => α_ c (C.right.obj b).1 X ≪≫ whiskerLeftIso c ((C.right.obj b).2.β X) ≪≫
      (α_ c X (C.right.obj b).1).symm)
    (fun c b b' g => by
      change ((c ◁ (C.right.map g).f) ▷ X) ≫ (α_ c (C.right.obj b').1 X).hom ≫
          c ◁ ((C.right.obj b').2.β X).hom ≫ (α_ c X (C.right.obj b').1).inv =
        ((α_ c (C.right.obj b).1 X).hom ≫ c ◁ ((C.right.obj b).2.β X).hom ≫
          (α_ c X (C.right.obj b).1).inv) ≫ (c ⊗ X) ◁ (C.right.map g).f
      rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        (C.right.map g).comm, MonoidalCategory.whiskerLeft_comp_assoc]
      monoidal)
    (fun f b => by
      change ((f ▷ (C.right.obj b).1) ▷ X) ≫ (α_ _ (C.right.obj b).1 X).hom ≫
          _ ◁ ((C.right.obj b).2.β X).hom ≫ (α_ _ X (C.right.obj b).1).inv =
        ((α_ _ (C.right.obj b).1 X).hom ≫ _ ◁ ((C.right.obj b).2.β X).hom ≫
          (α_ _ X (C.right.obj b).1).inv) ≫ (f ▷ X) ▷ (C.right.obj b).1
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
      monoidal)
    (fun c b b' => by
      rw [rightAction_actionAssocIso_hom, rightAction_actionAssocIso_hom]
      change ((α_ c (C.right.obj (b ⊗ b')).1 X).hom ≫
            c ◁ ((C.right.obj (b ⊗ b')).2.β X).hom ≫ (α_ c X (C.right.obj (b ⊗ b')).1).inv) ≫
          (c ⊗ X) ◁ (δ C.right b b').f ≫ (α_ (c ⊗ X) (C.right.obj b).1 (C.right.obj b').1).inv =
        ((c ◁ (δ C.right b b').f ≫ (α_ c (C.right.obj b).1 (C.right.obj b').1).inv) ▷ X) ≫
          ((α_ (c ⊗ (C.right.obj b).1) (C.right.obj b').1 X).hom ≫
            (c ⊗ (C.right.obj b).1) ◁ ((C.right.obj b').2.β X).hom ≫
              (α_ (c ⊗ (C.right.obj b).1) X (C.right.obj b').1).inv) ≫
            ((α_ c (C.right.obj b).1 X).hom ≫ c ◁ ((C.right.obj b).2.β X).hom ≫
              (α_ c X (C.right.obj b).1).inv) ▷ (C.right.obj b').1
      have h := (δ C.right b b').comm X
      simp only [Center.tensor_β, Center.tensor_fst, Iso.trans_hom, whiskerLeftIso_hom,
        Iso.symm_hom, whiskerRightIso_hom] at h
      exact crossing_split _ _ _ _ h)
    (fun c => by
      rw [rightAction_actionUnitIso_hom, rightAction_actionUnitIso_hom]
      change ((α_ c (C.right.obj (𝟙_ B.carrier)).1 X).hom ≫
            c ◁ ((C.right.obj (𝟙_ B.carrier)).2.β X).hom ≫
              (α_ c X (C.right.obj (𝟙_ B.carrier)).1).inv) ≫
          (c ⊗ X) ◁ (η C.right).f ≫ (ρ_ (c ⊗ X)).hom =
        (c ◁ (η C.right).f ≫ (ρ_ c).hom) ▷ X
      have h := (η C.right).comm X
      simp only [Center.tensorUnit_β, Iso.trans_hom, Iso.symm_hom] at h
      exact crossing_unit _ _ h)

/-- `X ⊗ -` commutes with the right action by the inverse associator. -/
@[reducible]
noncomputable def tensorLeftRightLinear (X : C.carrier) :
    (tensorLeft X).RightLinear B.carrier :=
  TensorCat.rightLinearOfLineator (tensorLeft X)
    (fun c b => (α_ X c (C.right.obj b).1).symm)
    (fun c b b' g => by
      change (X ◁ (c ◁ (C.right.map g).f)) ≫ (α_ X c (C.right.obj b').1).inv =
        (α_ X c (C.right.obj b).1).inv ≫ (X ⊗ c) ◁ (C.right.map g).f
      monoidal)
    (fun f b => by
      change (X ◁ (f ▷ (C.right.obj b).1)) ≫ (α_ X _ (C.right.obj b).1).inv =
        (α_ X _ (C.right.obj b).1).inv ≫ (X ◁ f) ▷ (C.right.obj b).1
      monoidal)
    (fun c b b' => by
      rw [rightAction_actionAssocIso_hom, rightAction_actionAssocIso_hom]
      change (α_ X c (C.right.obj (b ⊗ b')).1).inv ≫
          (X ⊗ c) ◁ (δ C.right b b').f ≫ (α_ (X ⊗ c) (C.right.obj b).1 (C.right.obj b').1).inv =
        (X ◁ (c ◁ (δ C.right b b').f ≫ (α_ c (C.right.obj b).1 (C.right.obj b').1).inv)) ≫
          (α_ X (c ⊗ (C.right.obj b).1) (C.right.obj b').1).inv ≫
            (α_ X c (C.right.obj b).1).inv ▷ (C.right.obj b').1
      monoidal)
    (fun c => by
      rw [rightAction_actionUnitIso_hom, rightAction_actionUnitIso_hom]
      change (α_ X c (C.right.obj (𝟙_ B.carrier)).1).inv ≫
          (X ⊗ c) ◁ (η C.right).f ≫ (ρ_ (X ⊗ c)).hom = X ◁ (c ◁ (η C.right).f ≫ (ρ_ c).hom)
      monoidal)

/-- `- ⊗ X` commutes with the left action by the associator. -/
@[reducible]
noncomputable def tensorRightLeftLinear (X : C.carrier) :
    (tensorRight X).LeftLinear A.carrier :=
  TensorCat.leftLinearOfLineator (tensorRight X)
    (fun a c => α_ (C.left.obj a).1 c X)
    (fun g c => by
      change (((C.left.map g).f ▷ c) ▷ X) ≫ (α_ _ c X).hom =
        (α_ _ c X).hom ≫ (C.left.map g).f ▷ (c ⊗ X)
      monoidal)
    (fun a _ _ f => by
      change (((C.left.obj a).1 ◁ f) ▷ X) ≫ (α_ (C.left.obj a).1 _ X).hom =
        (α_ (C.left.obj a).1 _ X).hom ≫ (C.left.obj a).1 ◁ (f ▷ X)
      monoidal)
    (fun a a' c => by
      rw [leftAction_actionAssocIso_hom, leftAction_actionAssocIso_hom]
      change (α_ (C.left.obj (a ⊗ a')).1 c X).hom ≫
          (δ C.left a a').f ▷ (c ⊗ X) ≫ (α_ (C.left.obj a).1 (C.left.obj a').1 (c ⊗ X)).hom =
        (((δ C.left a a').f ▷ c ≫ (α_ (C.left.obj a).1 (C.left.obj a').1 c).hom) ▷ X) ≫
          (α_ (C.left.obj a).1 ((C.left.obj a').1 ⊗ c) X).hom ≫
            (C.left.obj a).1 ◁ (α_ (C.left.obj a').1 c X).hom
      monoidal)
    (fun c => by
      rw [leftAction_actionUnitIso_hom, leftAction_actionUnitIso_hom]
      change (α_ (C.left.obj (𝟙_ A.carrier)).1 c X).hom ≫
          (η C.left).f ▷ (c ⊗ X) ≫ (λ_ (c ⊗ X)).hom = ((η C.left).f ▷ c ≫ (λ_ c).hom) ▷ X
      monoidal)

/-- `X ⊗ -` commutes with the left action: the half-braiding of `F (a ⊠ 𝟙)` moves it across
`X`. -/
@[reducible]
noncomputable def tensorLeftLeftLinear (X : C.carrier) :
    (tensorLeft X).LeftLinear A.carrier :=
  TensorCat.leftLinearOfLineator (tensorLeft X)
    (fun a c => (α_ X (C.left.obj a).1 c).symm ≪≫
      whiskerRightIso ((C.left.obj a).2.β X).symm c ≪≫ α_ (C.left.obj a).1 X c)
    (fun {a a'} g c => by
      change (X ◁ ((C.left.map g).f ▷ c)) ≫ (α_ X (C.left.obj a').1 c).inv ≫
          ((C.left.obj a').2.β X).inv ▷ c ≫ (α_ (C.left.obj a').1 X c).hom =
        ((α_ X (C.left.obj a).1 c).inv ≫ ((C.left.obj a).2.β X).inv ▷ c ≫
          (α_ (C.left.obj a).1 X c).hom) ≫ (C.left.map g).f ▷ (X ⊗ c)
      have h : X ◁ (C.left.map g).f ≫ ((C.left.obj a').2.β X).inv =
          ((C.left.obj a).2.β X).inv ≫ (C.left.map g).f ▷ X := by
        rw [Iso.eq_inv_comp, ← Category.assoc, ← (C.left.map g).comm, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      calc
        _ = 𝟙 _ ⊗≫ (X ◁ (C.left.map g).f ≫ ((C.left.obj a').2.β X).inv) ▷ c ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [h]; monoidal)
    (fun a _ _ f => by
      change (X ◁ ((C.left.obj a).1 ◁ f)) ≫ (α_ X (C.left.obj a).1 _).inv ≫
          ((C.left.obj a).2.β X).inv ▷ _ ≫ (α_ (C.left.obj a).1 X _).hom =
        ((α_ X (C.left.obj a).1 _).inv ≫ ((C.left.obj a).2.β X).inv ▷ _ ≫
          (α_ (C.left.obj a).1 X _).hom) ≫ (C.left.obj a).1 ◁ (X ◁ f)
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
      monoidal)
    (fun a a' c => by
      rw [leftAction_actionAssocIso_hom, leftAction_actionAssocIso_hom]
      change ((α_ X (C.left.obj (a ⊗ a')).1 c).inv ≫
            ((C.left.obj (a ⊗ a')).2.β X).inv ▷ c ≫ (α_ (C.left.obj (a ⊗ a')).1 X c).hom) ≫
          (δ C.left a a').f ▷ (X ⊗ c) ≫
            (α_ (C.left.obj a).1 (C.left.obj a').1 (X ⊗ c)).hom =
        (X ◁ ((δ C.left a a').f ▷ c ≫ (α_ (C.left.obj a).1 (C.left.obj a').1 c).hom)) ≫
          ((α_ X (C.left.obj a).1 ((C.left.obj a').1 ⊗ c)).inv ≫
            ((C.left.obj a).2.β X).inv ▷ ((C.left.obj a').1 ⊗ c) ≫
              (α_ (C.left.obj a).1 X ((C.left.obj a').1 ⊗ c)).hom) ≫
            (C.left.obj a).1 ◁ ((α_ X (C.left.obj a').1 c).inv ≫
              ((C.left.obj a').2.β X).inv ▷ c ≫ (α_ (C.left.obj a').1 X c).hom)
      have h : X ◁ (δ C.left a a').f ≫ ((C.left.obj a ⊗ C.left.obj a').2.β X).inv =
          ((C.left.obj (a ⊗ a')).2.β X).inv ≫ (δ C.left a a').f ▷ X := by
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
        exact ((δ C.left a a').comm X).symm
      simp only [Center.tensor_β, Center.tensor_fst, Iso.trans_inv, whiskerLeftIso_inv,
        Iso.symm_inv, whiskerRightIso_inv, Category.assoc] at h
      exact crossing_split' _ _ _ _ h)
    (fun c => by
      rw [leftAction_actionUnitIso_hom, leftAction_actionUnitIso_hom]
      change ((α_ X (C.left.obj (𝟙_ A.carrier)).1 c).inv ≫
            ((C.left.obj (𝟙_ A.carrier)).2.β X).inv ▷ c ≫
              (α_ (C.left.obj (𝟙_ A.carrier)).1 X c).hom) ≫
          (η C.left).f ▷ (X ⊗ c) ≫ (λ_ (X ⊗ c)).hom = X ◁ ((η C.left).f ▷ c ≫ (λ_ c).hom)
      have h : X ◁ (η C.left).f ≫ ((𝟙_ (Center C.carrier)).2.β X).inv =
          ((C.left.obj (𝟙_ A.carrier)).2.β X).inv ≫ (η C.left).f ▷ X := by
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
        exact ((η C.left).comm X).symm
      simp only [Center.tensorUnit_β, Iso.trans_inv, Iso.symm_inv] at h
      exact crossing_unit' _ _ h)

end CentralAlg

end PrTensor
