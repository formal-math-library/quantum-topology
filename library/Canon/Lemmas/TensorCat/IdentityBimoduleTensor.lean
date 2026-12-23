import Canon.TensorCat.Balanced
import Canon.TensorCat.CentralBimoduleAction
import Canon.TensorCat.CentralBimoduleIdentity
import Mathlib.CategoryTheory.Functor.Currying

/-!
# The identity bimodule and the tensor product

For a linear braided monoidal category `B` the tensor product is balanced between the two
actions on the identity bimodule, and the braiding makes it monoidal.
-/

noncomputable section

namespace TensorCat.CentralBimodule

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

attribute [local instance] sectLUnitMonoidal sectRUnitMonoidal endofunctorMonoidalCategory
  leftAction rightAction


variable {k : Type w} [Field k] (B : LinearMonoidalCat.{w, v, u} k) [BraidedCategory B]
  [∀ X : B, Limits.PreservesFiniteColimits (tensorLeft X)]

omit [BraidedCategory B] [∀ X : B, Limits.PreservesFiniteColimits (tensorLeft X)] in
/-- The forgetful functor of the centre preserves inverse associators. -/
theorem forget_map_associator_inv (X Y Z : DrinfeldCenter B.carrier) :
    (DrinfeldCenter.forget B.carrier).map (α_ X Y Z).inv =
      (α_ ((DrinfeldCenter.forget B.carrier).obj X) ((DrinfeldCenter.forget B.carrier).obj Y)
        ((DrinfeldCenter.forget B.carrier).obj Z)).inv := by
  change ((DrinfeldCenter.forget B.carrier).mapIso (α_ X Y Z)).inv = _
  exact congrArg Iso.inv (Iso.ext rfl)

omit [BraidedCategory B] [∀ X : B, Limits.PreservesFiniteColimits (tensorLeft X)] in
/-- The forgetful functor of the centre preserves left whiskering. -/
theorem forget_map_whiskerLeft (X : DrinfeldCenter B.carrier) {Y Z : DrinfeldCenter B.carrier}
    (f : Y ⟶ Z) : (DrinfeldCenter.forget B.carrier).map (X ◁ f) =
      (DrinfeldCenter.forget B.carrier).obj X ◁ (DrinfeldCenter.forget B.carrier).map f :=
  rfl

/-- The tensorator of the functor of the identity bimodule is `tensorμ`. -/
theorem μ_functor_identity (a a' c c' : B.carrier) :
    (DrinfeldCenter.forget (identity B).carrier).map (μ (identity B).functor (a, c) (a', c')) =
      tensorμ a c a' c' := by
  change (DrinfeldCenter.forget B.carrier).map
    (tensorμ ((DrinfeldCenter.ofReverseBraided B.carrier).obj a)
        ((DrinfeldCenter.ofBraided B.carrier).obj c)
        ((DrinfeldCenter.ofReverseBraided B.carrier).obj a')
        ((DrinfeldCenter.ofBraided B.carrier).obj c') ≫
      (μ (DrinfeldCenter.ofReverseBraided B.carrier) _ _ ⊗ₘ
        μ (DrinfeldCenter.ofBraided B.carrier) _ _)) = _
  simp only [tensorμ, Functor.map_comp, forget_map_whiskerLeft,
    forget_map_associator_inv]
  change ((α_ a c (a' ⊗ c')).hom ≫ a ◁ (α_ c a' c').inv ≫ a ◁ (β_ c a').hom ▷ c' ≫
    a ◁ (α_ a' c c').hom ≫ (α_ a a' (c ⊗ c')).inv) ≫ (𝟙 _ ⊗ₘ 𝟙 _) = _
  simp

/-- The tensorator of the right restriction is a coherence isomorphism. -/
theorem μ_right_identity (b b' : B.carrier) :
    μ ((identity B).right ⋙ DrinfeldCenter.forget (identity B).carrier) b b' =
      (show (𝟙_ B.carrier ⊗ b) ⊗ (𝟙_ B.carrier ⊗ b') ⟶ 𝟙_ B.carrier ⊗ (b ⊗ b') from
        ((λ_ b).hom ⊗ₘ (λ_ b').hom) ≫ (λ_ (b ⊗ b')).inv) := by
  change 𝟙 _ ≫ ((DrinfeldCenter.forget (identity B).carrier).map
    (μ (identity B).functor (𝟙_ B.carrier, b) (𝟙_ B.carrier, b')) ≫ _) = _
  erw [μ_functor_identity B (𝟙_ B.carrier) (𝟙_ B.carrier) b b', Category.id_comp]
  change tensorμ (𝟙_ B.carrier) b (𝟙_ B.carrier) b' ≫
    ((λ_ (𝟙_ B.carrier)).hom ⊗ₘ 𝟙 (b ⊗ b')) = _
  simp [tensorμ, tensorHom_def]

/-- The tensorator of the left restriction is a coherence isomorphism. -/
theorem μ_left_identity (b b' : B.carrier) :
    μ ((identity B).left ⋙ DrinfeldCenter.forget (identity B).carrier) b b' =
      (show (b ⊗ 𝟙_ B.carrier) ⊗ (b' ⊗ 𝟙_ B.carrier) ⟶ (b ⊗ b') ⊗ 𝟙_ B.carrier from
        ((ρ_ b).hom ⊗ₘ (ρ_ b').hom) ≫ (ρ_ (b ⊗ b')).inv) := by
  change 𝟙 _ ≫ ((DrinfeldCenter.forget (identity B).carrier).map
    (μ (identity B).functor (b, 𝟙_ B.carrier) (b', 𝟙_ B.carrier)) ≫ _) = _
  erw [μ_functor_identity B b b' (𝟙_ B.carrier) (𝟙_ B.carrier), Category.id_comp]
  change tensorμ b (𝟙_ B.carrier) b' (𝟙_ B.carrier) ≫
    (𝟙 (b ⊗ b') ⊗ₘ (λ_ (𝟙_ B.carrier)).hom) = _
  simp [tensorμ, tensorHom_def]
  monoidal

/-- The unit comparison of the functor of the identity bimodule. -/
theorem forget_map_ε_identity :
    (DrinfeldCenter.forget (identity B).carrier).map (ε (identity B).functor) =
      (show 𝟙_ B.carrier ⟶ 𝟙_ B.carrier ⊗ 𝟙_ B.carrier from (λ_ (𝟙_ B.carrier)).inv) := by
  change (((DrinfeldCenter.forget B.carrier).mapIso (λ_ (𝟙_ (DrinfeldCenter B.carrier)))).inv ≫
    (𝟙 _ ⊗ₘ 𝟙 _)) = _
  rw [show (DrinfeldCenter.forget B.carrier).mapIso (λ_ (𝟙_ (DrinfeldCenter B.carrier))) =
    λ_ (𝟙_ B.carrier) from Iso.ext rfl]
  change (λ_ (𝟙_ B.carrier)).inv ≫ (𝟙 (𝟙_ B.carrier) ⊗ₘ 𝟙 (𝟙_ B.carrier)) = _
  simp

/-- The unit comparison of the left restriction. -/
theorem ε_left_identity :
    ε ((identity B).left ⋙ DrinfeldCenter.forget (identity B).carrier) =
      (show 𝟙_ B.carrier ⟶ 𝟙_ B.carrier ⊗ 𝟙_ B.carrier from (λ_ (𝟙_ B.carrier)).inv) := by
  change 𝟙 (𝟙_ B.carrier) ≫ ((DrinfeldCenter.forget (identity B).carrier).map
    (ε (identity B).functor) ≫ (𝟙 _ ⊗ₘ 𝟙 _)) = _
  erw [forget_map_ε_identity]
  change 𝟙 (𝟙_ B.carrier) ≫ (λ_ (𝟙_ B.carrier)).inv ≫
    (𝟙 (𝟙_ B.carrier) ⊗ₘ 𝟙 (𝟙_ B.carrier)) = _
  simp

/-- The inverse tensorator of the right restriction. -/
theorem δ_right_identity (b b' : B.carrier) :
    δ ((identity B).right ⋙ DrinfeldCenter.forget (identity B).carrier) b b' =
      (show 𝟙_ B.carrier ⊗ (b ⊗ b') ⟶ (𝟙_ B.carrier ⊗ b) ⊗ (𝟙_ B.carrier ⊗ b') from
        (λ_ (b ⊗ b')).hom ≫ ((λ_ b).inv ⊗ₘ (λ_ b').inv)) := by
  refine (cancel_mono (μ ((identity B).right ⋙ DrinfeldCenter.forget (identity B).carrier) b b')).mp ?_
  rw [Functor.Monoidal.δ_μ]
  erw [μ_right_identity]
  change 𝟙 (𝟙_ B.carrier ⊗ (b ⊗ b')) =
    ((λ_ (b ⊗ b')).hom ≫ ((λ_ b).inv ⊗ₘ (λ_ b').inv)) ≫
      ((λ_ b).hom ⊗ₘ (λ_ b').hom) ≫ (λ_ (b ⊗ b')).inv
  monoidal

/-- The inverse tensorator of the left restriction. -/
theorem δ_left_identity (b b' : B.carrier) :
    δ ((identity B).left ⋙ DrinfeldCenter.forget (identity B).carrier) b b' =
      (show (b ⊗ b') ⊗ 𝟙_ B.carrier ⟶ (b ⊗ 𝟙_ B.carrier) ⊗ (b' ⊗ 𝟙_ B.carrier) from
        (ρ_ (b ⊗ b')).hom ≫ ((ρ_ b).inv ⊗ₘ (ρ_ b').inv)) := by
  refine (cancel_mono (μ ((identity B).left ⋙ DrinfeldCenter.forget (identity B).carrier) b b')).mp ?_
  rw [Functor.Monoidal.δ_μ]
  erw [μ_left_identity]
  change 𝟙 ((b ⊗ b') ⊗ 𝟙_ B.carrier) =
    ((ρ_ (b ⊗ b')).hom ≫ ((ρ_ b).inv ⊗ₘ (ρ_ b').inv)) ≫
      ((ρ_ b).hom ⊗ₘ (ρ_ b').hom) ≫ (ρ_ (b ⊗ b')).inv
  monoidal

/-- The associator of the right action on the identity bimodule. -/
theorem αᵣ_identity (x b b' : B.carrier) :
    (αᵣ (show (identity B).carrier from x) b b').hom =
      (show x ⊗ (𝟙_ B.carrier ⊗ (b ⊗ b')) ⟶ (x ⊗ (𝟙_ B.carrier ⊗ b)) ⊗ (𝟙_ B.carrier ⊗ b') from
        x ◁ ((λ_ (b ⊗ b')).hom ≫ ((λ_ b).inv ⊗ₘ (λ_ b').inv)) ≫ (α_ _ _ _).inv) := by
  change x ◁ (δ ((identity B).right ⋙ DrinfeldCenter.forget (identity B).carrier) b b') ≫
    (α_ x (𝟙_ B.carrier ⊗ b) (𝟙_ B.carrier ⊗ b')).inv = _
  erw [δ_right_identity]
  rfl

/-- The associator of the left action on the identity bimodule. -/
theorem αₗ_identity (y b b' : B.carrier) :
    (αₗ b b' (show (identity B).carrier from y)).hom =
      (show ((b ⊗ b') ⊗ 𝟙_ B.carrier) ⊗ y ⟶ (b ⊗ 𝟙_ B.carrier) ⊗ ((b' ⊗ 𝟙_ B.carrier) ⊗ y) from
        ((ρ_ (b ⊗ b')).hom ≫ ((ρ_ b).inv ⊗ₘ (ρ_ b').inv)) ▷ y ≫ (α_ _ _ _).hom) := by
  change (δ ((identity B).left ⋙ DrinfeldCenter.forget (identity B).carrier) b b') ▷ y ≫
    (α_ (b ⊗ 𝟙_ B.carrier) (b' ⊗ 𝟙_ B.carrier) y).hom = _
  erw [δ_left_identity]
  rfl

/-- The inverse unit comparison of the left restriction. -/
theorem η_left_identity :
    η ((identity B).left ⋙ DrinfeldCenter.forget (identity B).carrier) =
      (show 𝟙_ B.carrier ⊗ 𝟙_ B.carrier ⟶ 𝟙_ B.carrier from (λ_ (𝟙_ B.carrier)).hom) := by
  refine (cancel_epi (ε ((identity B).left ⋙ DrinfeldCenter.forget (identity B).carrier))).mp ?_
  rw [Functor.Monoidal.ε_η]
  change 𝟙 (𝟙_ B.carrier) = (𝟙 _ ≫
    ((((DrinfeldCenter.forget B.carrier).mapIso (λ_ (𝟙_ (DrinfeldCenter B.carrier)))).inv ≫
      (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (𝟙 _ ⊗ₘ 𝟙 _))) ≫ (λ_ (𝟙_ B.carrier)).hom
  rw [show (DrinfeldCenter.forget B.carrier).mapIso (λ_ (𝟙_ (DrinfeldCenter B.carrier))) =
    λ_ (𝟙_ B.carrier) from Iso.ext rfl]
  change 𝟙 (𝟙_ B.carrier) = (𝟙 (𝟙_ B.carrier) ≫ ((λ_ (𝟙_ B.carrier)).inv ≫
    (𝟙 (𝟙_ B.carrier) ⊗ₘ 𝟙 (𝟙_ B.carrier))) ≫ (𝟙 (𝟙_ B.carrier) ⊗ₘ 𝟙 (𝟙_ B.carrier))) ≫
      (λ_ (𝟙_ B.carrier)).hom
  simp

/-- The balancing isomorphism of the tensor product of `B`. -/
def balancingIso (x b y : B.carrier) :
    (x ⊗ (𝟙_ B.carrier ⊗ b)) ⊗ y ≅ x ⊗ ((b ⊗ 𝟙_ B.carrier) ⊗ y) :=
  α_ _ _ _ ≪≫ whiskerLeftIso x (whiskerRightIso (λ_ b ≪≫ (ρ_ b).symm) y)

/-- The tensor product of `B`, balanced between the identity bimodule and itself. -/
def identityBalanced (h : IsRightExactBilinear k (curriedTensor B.carrier)) :
    BalancedFunctor k B.carrier (identity B).carrier (identity B).carrier
      (identity B).carrier where
  functor := curriedTensor B.carrier
  isRightExactBilinear := h
  balancing x b y := balancingIso B x b y
  balancing_naturality {x x' : B.carrier} {b b' : B.carrier} {y y' : B.carrier} (f : x ⟶ x')
      (g : b ⟶ b') (e : y ⟶ y') := by
    erw [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def]
    change (f ▷ (𝟙_ B.carrier ⊗ b) ≫ x' ◁ (𝟙 (𝟙_ B.carrier) ⊗ₘ g)) ▷ y ≫
        (x' ⊗ (𝟙_ B.carrier ⊗ b')) ◁ e ≫ (balancingIso B x' b' y').hom =
      (balancingIso B x b y).hom ≫ f ▷ ((b ⊗ 𝟙_ B.carrier) ⊗ y) ≫
        x' ◁ ((g ⊗ₘ 𝟙 (𝟙_ B.carrier)) ▷ y ≫ (b' ⊗ 𝟙_ B.carrier) ◁ e)
    simp [balancingIso]
    monoidal
  pentagon (x : B.carrier) b b' (y : B.carrier) := by
    have e1 := αᵣ_identity B x b b'
    have e2 := αₗ_identity B y b b'
    erw [e1, e2]
    change (x ◁ ((λ_ (b ⊗ b')).hom ≫ ((λ_ b).inv ⊗ₘ (λ_ b').inv)) ≫ (α_ _ _ _).inv) ▷ y ≫
        (balancingIso B _ _ _).hom ≫ (balancingIso B x b _).hom =
      (balancingIso B x (b ⊗ b') y).hom ≫
        x ◁ (((ρ_ (b ⊗ b')).hom ≫ ((ρ_ b).inv ⊗ₘ (ρ_ b').inv)) ▷ y ≫ (α_ _ _ _).hom)
    simp [balancingIso]
    monoidal
  triangle (x : B.carrier) (y : B.carrier) := by
    change (balancingIso B x (𝟙_ B.carrier) y).hom ≫
        x ◁ ((η ((identity B).left ⋙ DrinfeldCenter.forget (identity B).carrier)) ▷ y ≫
          (λ_ y).hom) =
      (x ◁ (η ((identity B).right ⋙ DrinfeldCenter.forget (identity B).carrier)) ≫
        (ρ_ x).hom) ▷ y
    erw [η_left_identity]
    change (balancingIso B x (𝟙_ B.carrier) y).hom ≫
        x ◁ ((λ_ (𝟙_ B.carrier)).hom ▷ y ≫ (λ_ y).hom) =
      (x ◁ (λ_ (𝟙_ B.carrier)).hom ≫ (ρ_ x).hom) ▷ y
    simp [balancingIso]
    monoidal

/-- The functor `(x, y) ↦ x ⊗ y` in curried form is the tensor functor. -/
def tensorIsoUncurry : tensor B.carrier ≅ Functor.uncurry.obj (curriedTensor B.carrier) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
    change (f.1 ⊗ₘ f.2) ≫ 𝟙 _ = 𝟙 _ ≫ f.1 ▷ _ ≫ _ ◁ f.2
    rw [Category.comp_id, Category.id_comp]
    exact MonoidalCategory.tensorHom_def _ _)

/-- The monoidal structure of `(x, y) ↦ x ⊗ y` by the braiding. -/
@[instance_reducible]
def uncurryMonoidal : (Functor.uncurry.obj (curriedTensor B.carrier)).Monoidal :=
  Functor.Monoidal.transport (tensorIsoUncurry B)

attribute [local instance] uncurryMonoidal

omit [∀ X : B, Limits.PreservesFiniteColimits (tensorLeft X)] in
/-- The tensorator of `(x, y) ↦ x ⊗ y` is `tensorμ`. -/
theorem μ_uncurry (X Y : B.carrier × B.carrier) :
    μ (Functor.uncurry.obj (curriedTensor B.carrier)) X Y = tensorμ X.1 X.2 Y.1 Y.2 := by
  change (𝟙 _ ⊗ₘ 𝟙 _) ≫ tensorμ X.1 X.2 Y.1 Y.2 ≫ 𝟙 _ = _
  simp

omit [∀ X : B, Limits.PreservesFiniteColimits (tensorLeft X)] in
/-- The inverse tensorator of `(x, y) ↦ x ⊗ y` is `tensorδ`. -/
theorem δ_uncurry (X Y : B.carrier × B.carrier) :
    δ (Functor.uncurry.obj (curriedTensor B.carrier)) X Y = tensorδ X.1 X.2 Y.1 Y.2 := by
  refine (cancel_mono (μ (Functor.uncurry.obj (curriedTensor B.carrier)) X Y)).mp ?_
  rw [Functor.Monoidal.δ_μ, μ_uncurry]
  exact (Functor.Monoidal.δ_μ (tensor B.carrier) X Y).symm

omit [∀ X : B, Limits.PreservesFiniteColimits (tensorLeft X)] in
/-- The balancing in the second factor passes through the braiding. -/
theorem tensor_right_law (x₁ x₂ b y₁ y₂ : B.carrier) :
    (x₁ ⊗ y₁) ◁ (balancingIso B x₂ b y₂).hom ≫ tensorμ x₁ y₁ x₂ ((b ⊗ 𝟙_ B.carrier) ⊗ y₂) =
      tensorμ x₁ y₁ (x₂ ⊗ (𝟙_ B.carrier ⊗ b)) y₂ ≫
        ((α_ x₁ x₂ (𝟙_ B.carrier ⊗ b)).inv ▷ (y₁ ⊗ y₂) ≫
          ((x₁ ⊗ x₂) ⊗ (𝟙_ B.carrier ⊗ b)) ◁ 𝟙 (y₁ ⊗ y₂)) ≫
        (balancingIso B (x₁ ⊗ x₂) b (y₁ ⊗ y₂)).hom ≫
          (𝟙 (x₁ ⊗ x₂) ▷ ((b ⊗ 𝟙_ B.carrier) ⊗ (y₁ ⊗ y₂)) ≫
            (x₁ ⊗ x₂) ◁ ((α_ (b ⊗ 𝟙_ B.carrier) y₁ y₂).inv ≫
            ((α_ b (𝟙_ B.carrier) y₁).hom ≫ b ◁ (β_ (𝟙_ B.carrier) y₁).hom ≫
              (α_ b y₁ (𝟙_ B.carrier)).inv ≫ (β_ y₁ b).inv ▷ 𝟙_ B.carrier ≫
              (α_ y₁ b (𝟙_ B.carrier)).hom) ▷ y₂ ≫
            (α_ y₁ (b ⊗ 𝟙_ B.carrier) y₂).hom)) := by
  simp only [balancingIso, tensorμ, BraidedCategory.braiding_tensor_right_hom,
    braiding_tensorUnit_left, braiding_tensorUnit_right, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom]
  symm
  calc _ = 𝟙 _ ⊗≫ x₁ ◁ (β_ y₁ x₂).hom ▷ (b ⊗ y₂) ⊗≫
        x₁ ◁ x₂ ◁ ((β_ y₁ b).hom ≫ (β_ y₁ b).inv) ▷ y₂ ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [Iso.hom_inv_id]; monoidal

end TensorCat.CentralBimodule

end
