/-
The half-braiding of a central object as a 2-isomorphism between its left and its right action
on the identity bimodule category.
-/
import Canon.Lemmas.TensorCat.TCSep.ActCenter

/-!
# The half-braiding as a 2-isomorphism of the identity bimodule category

An object `X` of the Drinfeld centre of a finite tensor category `C` gives two 2-endomorphisms
of the identity bimodule category of `C`, `X ⊗ -` (`TensorCat.FinBimodCat.actCenter`) and
`- ⊗ X` (`TensorCat.FinBimodCat.actCenterRight`). The half-braiding of `X` is an isomorphism
between them in the category of 2-endomorphisms, natural in `X`.

* `TensorCat.IsBimoduleTransformation.of_hom_inv_id`: a natural transformation inverse to a
  bimodule transformation is a bimodule transformation.
* `TensorCat.FinBimodCat.regularActCenterIso C X`: the isomorphism `X ⊗ - ≅ - ⊗ X`.
* `TensorCat.FinBimodCat.regularActCenterIso_hom_naturality`: its naturality in `X`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

section Inverse

variable {C D : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D]
variable {M N : Type u} [Category.{v} M] [Category.{v} N]
  [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [MonoidalLeftAction C N] [MonoidalRightAction D N]
variable {F G : M ⥤ N} [F.LeftLinear C] [F.RightLinear D] [G.LeftLinear C] [G.RightLinear D]

/-- A natural transformation inverse to a bimodule transformation is a bimodule
transformation. -/
theorem IsBimoduleTransformation.of_hom_inv_id {η : F ⟶ G}
    (hη : IsBimoduleTransformation C D η) {θ : G ⟶ F} (h₁ : η ≫ θ = 𝟙 F) (h₂ : θ ≫ η = 𝟙 G) :
    IsBimoduleTransformation C D θ := by
  have e₁ : ∀ m, η.app m ≫ θ.app m = 𝟙 _ := fun m => congrArg (fun t => t.app m) h₁
  have e₂ : ∀ m, θ.app m ≫ η.app m = 𝟙 _ := fun m => congrArg (fun t => t.app m) h₂
  constructor
  · intro c m
    have h := hη.1 c m
    calc δₗ G c m ≫ c ⊴ₗ θ.app m
        = (θ.app (c ⊙ₗ m) ≫ η.app (c ⊙ₗ m)) ≫ δₗ G c m ≫ c ⊴ₗ θ.app m := by
          rw [e₂, Category.id_comp]
      _ = θ.app (c ⊙ₗ m) ≫ δₗ F c m ≫ c ⊴ₗ (η.app m ≫ θ.app m) := by
          rw [MonoidalLeftAction.actionHomRight_comp, reassoc_of% h, Category.assoc]
      _ = θ.app (c ⊙ₗ m) ≫ δₗ F c m := by
          rw [e₁, MonoidalLeftAction.actionHomRight_id, Category.comp_id]
  · intro m d
    have h := hη.2 m d
    calc δᵣ G m d ≫ θ.app m ⊵ᵣ d
        = (θ.app (m ⊙ᵣ d) ≫ η.app (m ⊙ᵣ d)) ≫ δᵣ G m d ≫ θ.app m ⊵ᵣ d := by
          rw [e₂, Category.id_comp]
      _ = θ.app (m ⊙ᵣ d) ≫ δᵣ F m d ≫ (η.app m ≫ θ.app m) ⊵ᵣ d := by
          rw [MonoidalRightAction.comp_actionHomLeft, reassoc_of% h, Category.assoc]
      _ = θ.app (m ⊙ᵣ d) ≫ δᵣ F m d := by
          rw [e₁, MonoidalRightAction.id_actionHomLeft, Category.comp_id]

end Inverse

namespace DrinfeldCenter

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The half-braiding at a tensor product, with the last associator moved to the other side. -/
theorem halfBraiding_tensor_comp_associator_hom (X : DrinfeldCenter C) (U U' : C) :
    (halfBraiding X (U ⊗ U')).hom ≫ (α_ U U' ((forget C).obj X)).hom =
      ((α_ ((forget C).obj X) U U').inv ≫ (halfBraiding X U).hom ▷ U' ≫
        (α_ U ((forget C).obj X) U').hom) ≫ U ◁ (halfBraiding X U').hom := by
  rw [halfBraiding_tensor]
  simp

/-- The half-braiding at a tensor product, with the half-braiding at the second factor moved to
the other side. -/
theorem halfBraiding_tensor_comp_whiskerLeft_inv (X : DrinfeldCenter C) (U U' : C) :
    (halfBraiding X (U ⊗ U')).hom ≫ (α_ U U' ((forget C).obj X)).hom ≫
        U ◁ (halfBraiding X U').inv ≫ (α_ U ((forget C).obj X) U').inv =
      (α_ ((forget C).obj X) U U').inv ≫ (halfBraiding X U).hom ▷ U' := by
  rw [halfBraiding_tensor]
  simp

end DrinfeldCenter

namespace FinBimodCat

variable {k : Type w} [Field k] (C : FinTensorCat.{w, v, u} k)

/-- The 2-isomorphism `X ⊗ - ≅ - ⊗ X` between the two 2-endomorphisms of the identity bimodule
category of `C` given by an object `X` of the Drinfeld centre of `C`: its components are the
half-braidings of `X`. -/
noncomputable def regularActCenterIso (X : DrinfeldCenter C.carrier) :
    (regular C).actCenter.obj X ≅ (regular C).actCenterRight.obj X :=
  have h : IsBimoduleTransformation C.carrier C.carrier
      (NatIso.ofComponents (F := ((regular C).actCenter.obj X).toFunctor)
        (G := ((regular C).actCenterRight.obj X).toFunctor)
        (fun m => DrinfeldCenter.halfBraiding X m)
        (fun f => DrinfeldCenter.halfBraiding_naturality X f)).hom :=
    ⟨fun c m => by
      rw [δₗ_actCenter, δₗ_actCenterRight]
      exact (DrinfeldCenter.halfBraiding_tensor_comp_associator_hom X c m).symm,
    fun m d => by
      rw [δᵣ_actCenter, δᵣ_actCenterRight]
      exact (DrinfeldCenter.halfBraiding_tensor_comp_whiskerLeft_inv X m d).symm⟩
  { hom := ⟨_, h⟩
    inv := ⟨_, h.of_hom_inv_id (Iso.hom_inv_id _) (Iso.inv_hom_id _)⟩
    hom_inv_id := BimoduleFunctor.hom_ext (Iso.hom_inv_id _)
    inv_hom_id := BimoduleFunctor.hom_ext (Iso.inv_hom_id _) }

/-- The 2-isomorphisms of the half-braidings are natural in the object of the centre. -/
theorem regularActCenterIso_hom_naturality {X Y : DrinfeldCenter C.carrier} (f : X ⟶ Y) :
    (regular C).actCenter.map f ≫ (regularActCenterIso C Y).hom =
      (regularActCenterIso C X).hom ≫ (regular C).actCenterRight.map f :=
  BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m =>
    DrinfeldCenter.halfBraiding_comm f m))

end FinBimodCat

end TensorCat
