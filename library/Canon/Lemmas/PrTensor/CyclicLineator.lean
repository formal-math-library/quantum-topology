import Canon.Lemmas.PrOperad.CyclicRepresentations
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Lineators of the identity functor that do not commute

An automorphism `θ` of the identity functor of a monoidal category gives the identity functor a
left linear structure with lineator `a ◁ θ⁻¹_m ≫ θ_{a ⊗ m}`. For representations of the cyclic
group of order three and `θ = 1 + g`, `g` a generator, this structure and the right linear
structure with identity lineators do not satisfy the compatibility with the associator.

* `PrTensor.twistedIdLeftLinear θ`: the left linear structure.
* `PrTensor.idRightLinear C`: the right linear structure with identity lineators.
* `PrTensor.CyclicRep.twistedLineator_ne`: the failure.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem twisted_naturality_left (θ : 𝟭 C ≅ 𝟭 C) {a a' : C} (f : a ⟶ a') (m : C) :
    f ▷ m ≫ (a' ◁ θ.inv.app m ≫ θ.hom.app (a' ⊗ m)) =
      (a ◁ θ.inv.app m ≫ θ.hom.app (a ⊗ m)) ≫ f ▷ m := by
  have h : f ▷ m ≫ θ.hom.app (a' ⊗ m) = θ.hom.app (a ⊗ m) ≫ f ▷ m := θ.hom.naturality (f ▷ m)
  calc f ▷ m ≫ (a' ◁ θ.inv.app m ≫ θ.hom.app (a' ⊗ m)) =
        a ◁ θ.inv.app m ≫ f ▷ m ≫ θ.hom.app (a' ⊗ m) := (whisker_exchange_assoc f _ _).symm
    _ = _ := by rw [h, Category.assoc]

theorem twisted_naturality_right (θ : 𝟭 C ≅ 𝟭 C) (a : C) {m m' : C} (f : m ⟶ m') :
    a ◁ f ≫ (a ◁ θ.inv.app m' ≫ θ.hom.app (a ⊗ m')) =
      (a ◁ θ.inv.app m ≫ θ.hom.app (a ⊗ m)) ≫ a ◁ f := by
  have h : a ◁ f ≫ θ.hom.app (a ⊗ m') = θ.hom.app (a ⊗ m) ≫ a ◁ f := θ.hom.naturality (a ◁ f)
  have h' : f ≫ θ.inv.app m' = θ.inv.app m ≫ f := θ.inv.naturality f
  calc a ◁ f ≫ (a ◁ θ.inv.app m' ≫ θ.hom.app (a ⊗ m')) =
        a ◁ (f ≫ θ.inv.app m') ≫ θ.hom.app (a ⊗ m') := by
          rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = _ := by rw [h', MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, h]

/-- The left linear structure on the identity functor given by an automorphism `θ` of it: the
lineator at `a`, `m` is `a ◁ θ⁻¹_m ≫ θ_{a ⊗ m}`. -/
@[reducible]
def twistedIdLeftLinear (θ : 𝟭 C ≅ 𝟭 C) : (𝟭 C).LeftLinear C where
  μₗ a m := a ◁ θ.inv.app m ≫ θ.hom.app (a ⊗ m)
  δₗ a m := θ.inv.app (a ⊗ m) ≫ a ◁ θ.hom.app m
  μₗ_comp_δₗ a m := by
    change (a ◁ θ.inv.app m ≫ θ.hom.app (a ⊗ m)) ≫ θ.inv.app (a ⊗ m) ≫ a ◁ θ.hom.app m = 𝟙 _
    rw [Category.assoc, Iso.hom_inv_id_app_assoc, ← MonoidalCategory.whiskerLeft_comp,
      Iso.inv_hom_id_app]
    exact MonoidalCategory.whiskerLeft_id _ _
  δₗ_comp_μₗ a m := by
    change (θ.inv.app (a ⊗ m) ≫ a ◁ θ.hom.app m) ≫ a ◁ θ.inv.app m ≫ θ.hom.app (a ⊗ m) = 𝟙 _
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id_app]
    simp
  μₗ_naturality_left f m := twisted_naturality_left θ f m
  μₗ_naturality_right a _ _ f := twisted_naturality_right θ a f
  μₗ_associativity a a' m := by
    have h : (α_ a a' m).hom ≫ θ.hom.app (a ⊗ a' ⊗ m) =
        θ.hom.app ((a ⊗ a') ⊗ m) ≫ (α_ a a' m).hom := θ.hom.naturality (α_ a a' m).hom
    change ((a ⊗ a') ◁ θ.inv.app m ≫ θ.hom.app ((a ⊗ a') ⊗ m)) ≫ (α_ a a' m).hom =
      (α_ a a' m).hom ≫ a ◁ (a' ◁ θ.inv.app m ≫ θ.hom.app (a' ⊗ m)) ≫
        a ◁ θ.inv.app (a' ⊗ m) ≫ θ.hom.app (a ⊗ a' ⊗ m)
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, Category.assoc,
      Iso.hom_inv_id_app, ← h]
    simp
  μₗ_unitality m := by
    change (λ_ m).hom = (𝟙_ C ◁ θ.inv.app m ≫ θ.hom.app (𝟙_ C ⊗ m)) ≫ (λ_ m).hom
    have h : θ.hom.app (𝟙_ C ⊗ m) ≫ (λ_ m).hom = (λ_ m).hom ≫ θ.hom.app m :=
      (θ.hom.naturality (λ_ m).hom).symm
    rw [Category.assoc, h, ← Category.assoc, leftUnitor_naturality, Category.assoc,
      Iso.inv_hom_id_app]
    exact (Category.comp_id _).symm
  δₗ_naturality_left f m := by
    have h : f ▷ m ≫ θ.inv.app (_ ⊗ m) = θ.inv.app (_ ⊗ m) ≫ f ▷ m := θ.inv.naturality (f ▷ m)
    change f ▷ m ≫ θ.inv.app _ ≫ _ = (θ.inv.app _ ≫ _) ≫ f ▷ m
    rw [reassoc_of% h, Category.assoc]
    exact congrArg _ (whisker_exchange f _).symm
  δₗ_naturality_right a m m' f := by
    have h : a ◁ f ≫ θ.inv.app (a ⊗ m') = θ.inv.app (a ⊗ m) ≫ a ◁ f := θ.inv.naturality (a ◁ f)
    have h' : f ≫ θ.hom.app m' = θ.hom.app m ≫ f := θ.hom.naturality f
    change a ◁ f ≫ θ.inv.app _ ≫ _ = (θ.inv.app _ ≫ _) ≫ a ◁ f
    rw [reassoc_of% h, Category.assoc]
    simp only [← MonoidalCategory.whiskerLeft_comp, h']
  δₗ_associativity a a' m := by
    have h : θ.inv.app ((a ⊗ a') ⊗ m) ≫ (α_ a a' m).hom =
        (α_ a a' m).hom ≫ θ.inv.app (a ⊗ a' ⊗ m) := (θ.inv.naturality (α_ a a' m).hom).symm
    change (θ.inv.app ((a ⊗ a') ⊗ m) ≫ (a ⊗ a') ◁ θ.hom.app m) ≫ (α_ a a' m).hom =
      (α_ a a' m).hom ≫ (θ.inv.app (a ⊗ a' ⊗ m) ≫ a ◁ θ.hom.app (a' ⊗ m)) ≫
        a ◁ (θ.inv.app (a' ⊗ m) ≫ a' ◁ θ.hom.app m)
    rw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      Iso.hom_inv_id_app_assoc, ← reassoc_of% h]
    simp
  δₗ_unitality_inv m := by
    have h : (λ_ m).inv ≫ θ.inv.app (𝟙_ C ⊗ m) = θ.inv.app m ≫ (λ_ m).inv :=
      θ.inv.naturality (λ_ m).inv
    change (λ_ m).inv = (λ_ m).inv ≫ θ.inv.app (𝟙_ C ⊗ m) ≫ 𝟙_ C ◁ θ.hom.app m
    rw [reassoc_of% h, ← leftUnitor_inv_naturality, Iso.inv_hom_id_app_assoc]
    rfl

variable (C) in
/-- The right linear structure on the identity functor with identities as lineators. -/
@[reducible]
def idRightLinear : (𝟭 C).RightLinear C where
  μᵣ m b := 𝟙 (m ⊗ b)
  δᵣ m b := 𝟙 (m ⊗ b)
  μᵣ_comp_δᵣ _ _ := Category.id_comp _
  δᵣ_comp_μᵣ _ _ := Category.id_comp _

namespace CyclicRep

/-- The sum of the identity and the action of the generator, an automorphism of every
representation: the cube of the action is the identity, and two is invertible modulo seven. -/
def oneAddAct (X : Obj) : X ≅ X where
  hom := 𝟙 X + (generatorAct X).hom
  inv := (4 : ZMod 7) • (𝟙 X - (generatorAct X).hom + (generatorAct X).hom ≫ (generatorAct X).hom)
  hom_inv_id := by
    have h : (generatorAct X).hom ≫ (generatorAct X).hom ≫ (generatorAct X).hom = 𝟙 X :=
      Action.hom_ext _ _ <| by
        change X.ρ _ * (X.ρ _ * X.ρ _) = 1
        rw [← map_mul, ← map_mul, ← map_one X.ρ]
        rfl
    generalize (generatorAct X).hom = g at h
    simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_sub,
      Linear.comp_smul, Category.id_comp, Category.comp_id, h]
    match_scalars <;> decide
  inv_hom_id := by
    have h : ((generatorAct X).hom ≫ (generatorAct X).hom) ≫ (generatorAct X).hom = 𝟙 X :=
      Action.hom_ext _ _ <| by
        change X.ρ _ * (X.ρ _ * X.ρ _) = 1
        rw [← map_mul, ← map_mul, ← map_one X.ρ]
        rfl
    generalize (generatorAct X).hom = g at h
    simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sub_comp,
      Linear.smul_comp, Category.id_comp, Category.comp_id, h]
    match_scalars <;> decide

/-- The sum of the identity and the action of the generator, as an automorphism of the
identity functor. -/
def oneAddTwist : 𝟭 Obj ≅ 𝟭 Obj :=
  NatIso.ofComponents oneAddAct fun {X Y} f => by
    have h : f ≫ (generatorAct Y).hom = (generatorAct X).hom ≫ f := twist.hom.naturality f
    change f ≫ (𝟙 Y + (generatorAct Y).hom) = (𝟙 X + (generatorAct X).hom) ≫ f
    rw [Preadditive.comp_add, Preadditive.add_comp, h, Category.comp_id, Category.id_comp]

theorem oneAddTwist_hom_apply {X : Obj} {v : X.V} {c : ZMod 7}
    (h : (X.ρ (Multiplicative.ofAdd 1)).hom v = c • v) :
    (oneAddTwist.hom.app X).hom.hom v = (1 + c) • v := by
  change v + (X.ρ (Multiplicative.ofAdd 1)).hom v = (1 + c) • v
  rw [h, add_smul, one_smul]

theorem oneAddTwist_inv_apply {X : Obj} {v : X.V} {c : ZMod 7}
    (h : (X.ρ (Multiplicative.ofAdd 1)).hom v = c • v) :
    (oneAddTwist.inv.app X).hom.hom v = (4 * (1 - c + c * c)) • v := by
  change (4 : ZMod 7) • (v - (X.ρ (Multiplicative.ofAdd 1)).hom v +
    (X.ρ (Multiplicative.ofAdd 1)).hom ((X.ρ (Multiplicative.ofAdd 1)).hom v)) = _
  rw [h, map_smul, h]
  module

theorem seven_generator (x : ZMod 7) :
    (seven.ρ (Multiplicative.ofAdd 1)).hom x = (2 : ZMod 7) * x :=
  twist_app_seven x

theorem smul_tmul_eq (x y z : ZMod 7) :
    ((2 : ZMod 7) * x) ⊗ₜ[ZMod 7] (((2 : ZMod 7) • y) ⊗ₜ[ZMod 7] z) =
      (4 : ZMod 7) • (x ⊗ₜ[ZMod 7] (y ⊗ₜ[ZMod 7] z)) := by
  rw [← TensorProduct.smul_tmul' (2 : ZMod 7) y, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul', TensorProduct.smul_tmul']
  congr 1
  simp only [smul_eq_mul]
  rw [← mul_assoc]
  rfl

/-- The left lineator given by `oneAddTwist` and the identity right lineator disagree on the
representation `seven ⊗ 𝟙_ ⊗ seven`. -/
theorem twistedLineator_ne :
    (seven ◁ oneAddTwist.inv.app (𝟙_ Obj) ≫ oneAddTwist.hom.app (seven ⊗ 𝟙_ Obj)) ▷ seven ≫
        (α_ seven (𝟙_ Obj) seven).hom ≠
      (α_ seven (𝟙_ Obj) seven).hom ≫
        seven ◁ oneAddTwist.inv.app (𝟙_ Obj ⊗ seven) ≫
          oneAddTwist.hom.app (seven ⊗ 𝟙_ Obj ⊗ seven) := by
  intro h
  have h' := congrArg (fun f : (seven ⊗ 𝟙_ Obj) ⊗ seven ⟶ seven ⊗ 𝟙_ Obj ⊗ seven =>
    f.hom.hom (((1 : ZMod 7) ⊗ₜ[ZMod 7] (1 : ZMod 7)) ⊗ₜ[ZMod 7] (1 : ZMod 7))) h
  have h₁ : (oneAddTwist.inv.app (𝟙_ Obj)).hom.hom (1 : ZMod 7) = (4 : ZMod 7) :=
    (oneAddTwist_inv_apply (X := 𝟙_ Obj) (v := (1 : ZMod 7)) (c := 1) rfl).trans (by rfl)
  change (α_ seven.V (𝟙_ Obj).V seven.V).hom.hom
      ((oneAddTwist.hom.app (seven ⊗ 𝟙_ Obj)).hom.hom
        ((1 : ZMod 7) ⊗ₜ[ZMod 7] (oneAddTwist.inv.app (𝟙_ Obj)).hom.hom (1 : ZMod 7)) ⊗ₜ[ZMod 7]
          (1 : ZMod 7)) =
    (oneAddTwist.hom.app (seven ⊗ 𝟙_ Obj ⊗ seven)).hom.hom
      ((1 : ZMod 7) ⊗ₜ[ZMod 7] (oneAddTwist.inv.app (𝟙_ Obj ⊗ seven)).hom.hom
        ((1 : ZMod 7) ⊗ₜ[ZMod 7] (1 : ZMod 7))) at h'
  have e₂ : ∀ x y : ZMod 7, ((seven ⊗ 𝟙_ Obj).ρ (Multiplicative.ofAdd 1)).hom
      (x ⊗ₜ[ZMod 7] y) = (2 : ZMod 7) • (x ⊗ₜ[ZMod 7] y) := fun x y => by
    change (seven.ρ (Multiplicative.ofAdd 1)).hom x ⊗ₜ[ZMod 7] y = _
    rw [seven_generator, TensorProduct.smul_tmul']
    rfl
  have e₃ : ∀ x y : ZMod 7, ((𝟙_ Obj ⊗ seven).ρ (Multiplicative.ofAdd 1)).hom
      (x ⊗ₜ[ZMod 7] y) = (2 : ZMod 7) • (x ⊗ₜ[ZMod 7] y) := fun x y => by
    change x ⊗ₜ[ZMod 7] (seven.ρ (Multiplicative.ofAdd 1)).hom y = _
    rw [seven_generator, TensorProduct.smul_tmul', TensorProduct.smul_tmul]
    rfl
  have e₄ : ∀ x y z : ZMod 7, ((seven ⊗ 𝟙_ Obj ⊗ seven).ρ (Multiplicative.ofAdd 1)).hom
      (x ⊗ₜ[ZMod 7] (y ⊗ₜ[ZMod 7] z)) = (4 : ZMod 7) • (x ⊗ₜ[ZMod 7] (y ⊗ₜ[ZMod 7] z)) :=
    fun x y z => by
      change (seven.ρ (Multiplicative.ofAdd 1)).hom x ⊗ₜ[ZMod 7]
        ((𝟙_ Obj ⊗ seven).ρ (Multiplicative.ofAdd 1)).hom (y ⊗ₜ[ZMod 7] z) = _
      rw [e₃, seven_generator]
      exact smul_tmul_eq x y z
  rw [h₁, oneAddTwist_hom_apply (e₂ _ _), oneAddTwist_inv_apply (e₃ _ _)] at h'
  have h'' := h'.trans (oneAddTwist_hom_apply (e₄ (1 : ZMod 7)
    ((4 * (1 - 2 + 2 * 2) : ZMod 7) • (1 : ZMod 7)) (1 : ZMod 7)))
  have h''' := congrArg (fun v => TensorProduct.lid (ZMod 7) (ZMod 7)
    (TensorProduct.map LinearMap.id (TensorProduct.lid (ZMod 7) (ZMod 7)).toLinearMap v)) h''
  revert h'''
  change ¬ _
  decide

end CyclicRep

end

end PrTensor
