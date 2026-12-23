/-
The identity functor of a central algebra with its left lineator twisted by a monoidal
automorphism of the identity functor, as a centered bimodule functor.
-/
import Canon.Lemmas.TensorCat.LineatorComp
import Canon.PrTensor.Centered
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The identity functor with a twisted lineator

A monoidal natural automorphism `τ` of the identity functor of a monoidal category `C` gives
a second way in which the identity functor commutes with the left action of `C` on itself:
through `τ_c ▷ m` instead of the identity. With the identity as right lineator this is a
bimodule functor of the regular bimodule category, and a centered bimodule functor of the
identity centered bimodule of a central algebra when `τ` is the identity on the values of
the central functor.

* `PrTensorLemmas.leftLinearIdTwist τ`, `PrTensorLemmas.rightLinearIdTwist τ`: the twisted
  left lineator and the twisted right lineator `m ◁ τ_d` of the identity functor.
* `PrTensorLemmas.bimoduleFunctorIdTwist k τ`, `PrTensorLemmas.bimoduleFunctorIdTwistRight k τ`:
  the identity functor as a bimodule functor with twisted left or right lineator.
* `PrTensorLemmas.twistedIdHom C τ hτ`, `PrTensorLemmas.twistedIdHomRight C τ hτ`: the same as
  centered bimodule functors of the identity centered bimodule of a central algebra `C`.
-/

universe w v u

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction TensorCat
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

section Twist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A monoidal natural transformation of the identity functor is the tensor product of its
components on a tensor product. -/
theorem app_tensorObj_of_isMonoidal_id (τ : 𝟭 C ⟶ 𝟭 C) [NatTrans.IsMonoidal τ] (X Y : C) :
    τ.app (X ⊗ Y) = τ.app X ⊗ₘ τ.app Y := by
  simpa using NatTrans.IsMonoidal.tensor (τ := τ) X Y

/-- A monoidal natural transformation of the identity functor is the identity on the unit
object. -/
theorem app_tensorUnit_of_isMonoidal_id (τ : 𝟭 C ⟶ 𝟭 C) [NatTrans.IsMonoidal τ] :
    τ.app (𝟙_ C) = 𝟙 (𝟙_ C) := by
  simpa using NatTrans.IsMonoidal.unit (τ := τ)

/-- The identity functor of a monoidal category `C`, acting on itself from the left by the
tensor product, with the lineators twisted by a monoidal natural automorphism `τ` of the
identity functor: `δₗ c m = τ_c ▷ m`. -/
@[instance_reducible]
def leftLinearIdTwist (τ : 𝟭 C ≅ 𝟭 C) [NatTrans.IsMonoidal τ.hom] : (𝟭 C).LeftLinear C where
  μₗ c m := τ.inv.app c ▷ m
  δₗ c m := τ.hom.app c ▷ m
  μₗ_naturality_left f m := by
    change f ▷ m ≫ τ.inv.app _ ▷ m = τ.inv.app _ ▷ m ≫ f ▷ m
    rw [← comp_whiskerRight, ← comp_whiskerRight]
    congr 1
    exact τ.inv.naturality f
  μₗ_naturality_right c _ _ f := by
    change c ◁ f ≫ τ.inv.app c ▷ _ = τ.inv.app c ▷ _ ≫ c ◁ f
    exact whisker_exchange _ _
  μₗ_associativity c c' m := by
    have h : τ.inv.app (c ⊗ c') = τ.inv.app c ⊗ₘ τ.inv.app c' := by
      rw [← cancel_epi (τ.hom.app (c ⊗ c'))]
      conv_rhs => rw [app_tensorObj_of_isMonoidal_id τ.hom]
      rw [← NatTrans.comp_app, τ.hom_inv_id, tensorHom_comp_tensorHom, ← NatTrans.comp_app,
        ← NatTrans.comp_app, τ.hom_inv_id]
      simp
    change τ.inv.app (c ⊗ c') ▷ m ≫ (α_ c c' m).hom =
      (α_ c c' m).hom ≫ c ◁ (τ.inv.app c' ▷ m) ≫ τ.inv.app c ▷ (c' ⊗ m)
    rw [h]
    simp [tensorHom_def']
  μₗ_unitality m := by
    have h : τ.inv.app (𝟙_ C) = 𝟙 (𝟙_ C) := by
      rw [← cancel_epi (τ.hom.app (𝟙_ C)), ← NatTrans.comp_app, τ.hom_inv_id,
        app_tensorUnit_of_isMonoidal_id τ.hom]
      simp
    change (λ_ m).hom = τ.inv.app (𝟙_ C) ▷ m ≫ (λ_ m).hom
    rw [h]
    simp
  δₗ_naturality_left f m := by
    change f ▷ m ≫ τ.hom.app _ ▷ m = τ.hom.app _ ▷ m ≫ f ▷ m
    rw [← comp_whiskerRight, ← comp_whiskerRight]
    congr 1
    exact τ.hom.naturality f
  δₗ_naturality_right c _ _ f := by
    change c ◁ f ≫ τ.hom.app c ▷ _ = τ.hom.app c ▷ _ ≫ c ◁ f
    exact whisker_exchange _ _
  δₗ_associativity c c' m := by
    change τ.hom.app (c ⊗ c') ▷ m ≫ (α_ c c' m).hom =
      (α_ c c' m).hom ≫ τ.hom.app c ▷ (c' ⊗ m) ≫ c ◁ (τ.hom.app c' ▷ m)
    rw [app_tensorObj_of_isMonoidal_id τ.hom]
    simp [tensorHom_def]
  δₗ_unitality_inv m := by
    change (λ_ m).inv = (λ_ m).inv ≫ τ.hom.app (𝟙_ C) ▷ m
    rw [app_tensorUnit_of_isMonoidal_id τ.hom]
    simp
  μₗ_comp_δₗ c m := by
    change τ.inv.app c ▷ m ≫ τ.hom.app c ▷ m = 𝟙 _
    rw [← comp_whiskerRight, ← NatTrans.comp_app, τ.inv_hom_id]
    simp
  δₗ_comp_μₗ c m := by
    change τ.hom.app c ▷ m ≫ τ.inv.app c ▷ m = 𝟙 _
    rw [← comp_whiskerRight, ← NatTrans.comp_app, τ.hom_inv_id]
    simp

/-- The identity functor of a monoidal category `C`, acting on itself from the right by the
tensor product, with the lineators twisted by a monoidal natural automorphism `τ` of the
identity functor: `δᵣ m d = m ◁ τ_d`. -/
@[instance_reducible]
def rightLinearIdTwist (τ : 𝟭 C ≅ 𝟭 C) [NatTrans.IsMonoidal τ.hom] : (𝟭 C).RightLinear C where
  μᵣ m d := m ◁ τ.inv.app d
  δᵣ m d := m ◁ τ.hom.app d
  μᵣ_naturality_right m _ _ f := by
    change m ◁ f ≫ m ◁ τ.inv.app _ = m ◁ τ.inv.app _ ≫ m ◁ f
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
    congr 1
    exact τ.inv.naturality f
  μᵣ_naturality_left f d := by
    change f ▷ d ≫ _ ◁ τ.inv.app d = _ ◁ τ.inv.app d ≫ f ▷ d
    exact (whisker_exchange _ _).symm
  μᵣ_associativity m d d' := by
    have h : τ.inv.app (d ⊗ d') = τ.inv.app d ⊗ₘ τ.inv.app d' := by
      rw [← cancel_epi (τ.hom.app (d ⊗ d'))]
      conv_rhs => rw [app_tensorObj_of_isMonoidal_id τ.hom]
      rw [← NatTrans.comp_app, τ.hom_inv_id, tensorHom_comp_tensorHom, ← NatTrans.comp_app,
        ← NatTrans.comp_app, τ.hom_inv_id]
      simp
    change m ◁ τ.inv.app (d ⊗ d') ≫ (α_ m d d').inv =
      (α_ m d d').inv ≫ (m ◁ τ.inv.app d) ▷ d' ≫ (m ⊗ d) ◁ τ.inv.app d'
    rw [h]
    simp [tensorHom_def]
  μᵣ_unitality m := by
    have h : τ.inv.app (𝟙_ C) = 𝟙 (𝟙_ C) := by
      rw [← cancel_epi (τ.hom.app (𝟙_ C)), ← NatTrans.comp_app, τ.hom_inv_id,
        app_tensorUnit_of_isMonoidal_id τ.hom]
      simp
    change (ρ_ m).hom = m ◁ τ.inv.app (𝟙_ C) ≫ (ρ_ m).hom
    rw [h]
    simp
  δᵣ_naturality_right m _ _ f := by
    change m ◁ f ≫ m ◁ τ.hom.app _ = m ◁ τ.hom.app _ ≫ m ◁ f
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
    congr 1
    exact τ.hom.naturality f
  δᵣ_naturality_left f d := by
    change f ▷ d ≫ _ ◁ τ.hom.app d = _ ◁ τ.hom.app d ≫ f ▷ d
    exact (whisker_exchange _ _).symm
  δᵣ_associativity m d d' := by
    change m ◁ τ.hom.app (d ⊗ d') ≫ (α_ m d d').inv =
      (α_ m d d').inv ≫ (m ⊗ d) ◁ τ.hom.app d' ≫ (m ◁ τ.hom.app d) ▷ d'
    rw [app_tensorObj_of_isMonoidal_id τ.hom]
    simp [tensorHom_def']
  δᵣ_unitality_inv m := by
    change (ρ_ m).inv = (ρ_ m).inv ≫ m ◁ τ.hom.app (𝟙_ C)
    rw [app_tensorUnit_of_isMonoidal_id τ.hom]
    simp
  μᵣ_comp_δᵣ m d := by
    change m ◁ τ.inv.app d ≫ m ◁ τ.hom.app d = 𝟙 _
    rw [← MonoidalCategory.whiskerLeft_comp, ← NatTrans.comp_app, τ.inv_hom_id]
    simp
  δᵣ_comp_μᵣ m d := by
    change m ◁ τ.hom.app d ≫ m ◁ τ.inv.app d = 𝟙 _
    rw [← MonoidalCategory.whiskerLeft_comp, ← NatTrans.comp_app, τ.hom_inv_id]
    simp

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- The identity functor of a `k`-linear monoidal category, as a bimodule functor of the
regular bimodule category with the left lineator twisted by a monoidal natural automorphism
`τ` of the identity functor and the identity as right lineator. -/
def bimoduleFunctorIdTwist (τ : 𝟭 C ≅ 𝟭 C) [NatTrans.IsMonoidal τ.hom] :
    BimoduleFunctor k C C C C where
  toFunctor := 𝟭 C
  leftLinear := leftLinearIdTwist τ
  rightLinear := rightLinearId
  isRightExactLinear := ⟨inferInstance, inferInstance, inferInstance⟩
  middle c m d := by
    change (α_ c m d).hom ≫ τ.hom.app c ▷ (m ⊗ d) ≫ c ◁ 𝟙 (m ⊗ d) =
      𝟙 ((c ⊗ m) ⊗ d) ≫ (τ.hom.app c ▷ m) ▷ d ≫ (α_ c m d).hom
    simp

/-- The identity functor of a `k`-linear monoidal category, as a bimodule functor of the
regular bimodule category with the right lineator twisted by a monoidal natural automorphism
`τ` of the identity functor and the identity as left lineator. -/
def bimoduleFunctorIdTwistRight (τ : 𝟭 C ≅ 𝟭 C) [NatTrans.IsMonoidal τ.hom] :
    BimoduleFunctor k C C C C where
  toFunctor := 𝟭 C
  leftLinear := leftLinearId
  rightLinear := rightLinearIdTwist τ
  isRightExactLinear := ⟨inferInstance, inferInstance, inferInstance⟩
  middle c m d := by
    change (α_ c m d).hom ≫ 𝟙 (c ⊗ (m ⊗ d)) ≫ c ◁ (m ◁ τ.hom.app d) =
      (c ⊗ m) ◁ τ.hom.app d ≫ (𝟙 (c ⊗ m)) ▷ d ≫ (α_ c m d).hom
    simp

end Twist

section Centered

open PrTensor

variable {k : Type u} [Field k] {A B : BrTensCat k}

/-- The identity functor of an `A`–`B`-central algebra `C`, as a centered bimodule functor of
the identity centered bimodule of `C` with the left lineator twisted by a monoidal natural
automorphism `τ` of the identity functor of `C` that is the identity on the values of the
central functor: `δₗ c m = τ_c ▷ m`, and the right lineator is the identity. -/
def twistedIdHom (C : CentralAlg A B) (τ : 𝟭 C.carrier ≅ 𝟭 C.carrier)
    [NatTrans.IsMonoidal τ.hom]
    (hτ : ∀ p : A.carrier × B.bop.carrier, τ.hom.app (C.functor.obj p).1 = 𝟙 _) :
    CenteredBimod.regular C ⟶ CenteredBimod.regular C where
  toHom :=
    { toBimoduleFunctor := bimoduleFunctorIdTwist (C := C.carrier) k τ
      preservesColimits :=
        (inferInstance : Limits.PreservesColimitsOfSize.{u, u} (𝟭 C.carrier)) }
  centering_comm p m := by
    change ((C.functor.obj p).2.β m).hom ≫ 𝟙 _ =
      τ.hom.app (C.functor.obj p).1 ▷ m ≫ ((C.functor.obj p).2.β m).hom
    rw [hτ p, Category.comp_id]
    exact ((congrArg (· ≫ ((C.functor.obj p).2.β m).hom)
      (id_whiskerRight (C.functor.obj p).1 (m : C.carrier))).trans (Category.id_comp _)).symm

/-- The identity functor of an `A`–`B`-central algebra `C`, as a centered bimodule functor of
the identity centered bimodule of `C` with the right lineator twisted by a monoidal natural
automorphism `τ` of the identity functor of `C` that is the identity on the values of the
central functor: `δᵣ m d = m ◁ τ_d`, and the left lineator is the identity. -/
def twistedIdHomRight (C : CentralAlg A B) (τ : 𝟭 C.carrier ≅ 𝟭 C.carrier)
    [NatTrans.IsMonoidal τ.hom]
    (hτ : ∀ p : A.carrier × B.bop.carrier, τ.hom.app (C.functor.obj p).1 = 𝟙 _) :
    CenteredBimod.regular C ⟶ CenteredBimod.regular C where
  toHom :=
    { toBimoduleFunctor := bimoduleFunctorIdTwistRight (C := C.carrier) k τ
      preservesColimits :=
        (inferInstance : Limits.PreservesColimitsOfSize.{u, u} (𝟭 C.carrier)) }
  centering_comm := fun p (m : C.carrier) => by
    change ((C.functor.obj p).2.β m).hom ≫ (m ◁ τ.hom.app (C.functor.obj p).1) =
      𝟙 _ ≫ ((C.functor.obj p).2.β m).hom
    rw [hτ p, Category.id_comp]
    exact (congrArg (((C.functor.obj p).2.β m).hom ≫ ·)
      (MonoidalCategory.whiskerLeft_id m (C.functor.obj p).1)).trans (Category.comp_id _)

end Centered

end PrTensorLemmas
