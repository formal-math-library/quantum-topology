/-
Monoidal automorphisms of the central functor of a central algebra, and the action of the
elements of a commutative group on all its representations.
-/
import Canon.PrTensor.Central
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal automorphisms of central functors

A monoidal natural automorphism `τ` of the identity functor of a braided tensor category
`A` gives the monoidal natural automorphism `F_C (τ_a, 𝟙_b)` of the central functor of every
`A`–`B`-central algebra `C`. Examples of such `τ` are the actions of the elements of a
commutative group on all its representations.

The file also has two lemmas on the action of endomorphisms in a bimodule category, used to
twist centered structures by such automorphisms.

## Main results

* `PrTensorLemmas.actionCentralAut`, `PrTensorLemmas.isMonoidal_actionCentralAut`: the
  monoidal automorphism of the identity functor of the category of representations of a
  commutative group given by an element of the group.
* `PrTensor.CentralAlg.functorAutOfLeft`, `PrTensor.CentralAlg.isMonoidal_functorAutOfLeft`:
  the automorphism of the central functor given by an automorphism of the identity of `A`.
* `PrTensorLemmas.actionHomLeft_middleAssocIso_inv`,
  `PrTensorLemmas.actionHomLeft_comp_tensor_composite`: naturality of the middle associator
  and of a two-step composite in a bimodule category.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe v₁ u₁

section Bimodule

variable {C D M : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Category.{v₁} D]
  [MonoidalCategory D] [Category.{v₁} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [TensorCat.BimoduleCategory C D M]

/-- The inverse of the middle associator of a bimodule category is natural in the object
acting on the left. -/
theorem actionHomLeft_middleAssocIso_inv {c c' : C} (f : c ⟶ c') (m : M) (d : D) :
    (f ⊵ₗ (m ⊙ᵣ d)) ≫ (TensorCat.BimoduleCategory.middleAssocIso c' m d).inv =
      (TensorCat.BimoduleCategory.middleAssocIso c m d).inv ≫ ((f ⊵ₗ m) ⊵ᵣ d) := by
  have h := TensorCat.BimoduleCategory.middleAssocIso_hom_naturality f (𝟙 m) (𝟙 d)
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  simpa using h.symm

/-- In a bimodule category, let `d : x ⟶ y₁ ⊗ y₂` intertwine an endomorphism `θ₁₂` of `x`
with the tensor product of endomorphisms `θ₁` of `y₁` and `θ₂` of `y₂`. Then the composite
of `d`, the associator of the left action, a morphism `e₂` out of `y₂ ⊙ₗ m`, the middle
associator and a morphism `e₁` out of `y₁ ⊙ₗ m`, precomposed with the action of `θ₁₂`, is
the same composite with `e₁` and `e₂` precomposed with the actions of `θ₁` and `θ₂`. -/
theorem actionHomLeft_comp_tensor_composite {x y₁ y₂ : C} {z : D} {m n₁ n₂ : M}
    (d : x ⟶ y₁ ⊗ y₂) (θ₁₂ : x ⟶ x) (θ₁ : y₁ ⟶ y₁) (θ₂ : y₂ ⟶ y₂)
    (h : θ₁₂ ≫ d = d ≫ (θ₁ ⊗ₘ θ₂)) (e₂ : y₂ ⊙ₗ m ⟶ m ⊙ᵣ z) (e₁ : y₁ ⊙ₗ m ⟶ n₁)
    (r : n₁ ⊙ᵣ z ⟶ n₂) :
    (θ₁₂ ⊵ₗ m) ≫ (d ⊵ₗ m) ≫ (αₗ y₁ y₂ m).hom ≫ (y₁ ⊴ₗ e₂) ≫
        (TensorCat.BimoduleCategory.middleAssocIso y₁ m z).inv ≫ (e₁ ⊵ᵣ z) ≫ r =
      (d ⊵ₗ m) ≫ (αₗ y₁ y₂ m).hom ≫ (y₁ ⊴ₗ ((θ₂ ⊵ₗ m) ≫ e₂)) ≫
        (TensorCat.BimoduleCategory.middleAssocIso y₁ m z).inv ≫
          (((θ₁ ⊵ₗ m) ≫ e₁) ⊵ᵣ z) ≫ r := by
  have h1 := MonoidalLeftAction.actionAssocIso_hom_naturality θ₁ θ₂ (𝟙 m)
  simp only [MonoidalLeftAction.actionHom_id] at h1
  rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, h,
    MonoidalLeftAction.comp_actionHomLeft_assoc, reassoc_of% h1,
    MonoidalLeftAction.actionHom_def', Category.assoc, MonoidalLeftAction.actionHomRight_comp,
    MonoidalRightAction.comp_actionHomLeft]
  simp only [Category.assoc]
  rw [← MonoidalLeftAction.action_exchange_assoc,
    reassoc_of% (actionHomLeft_middleAssocIso_inv θ₁ m z)]

end Bimodule

section Action

variable {V : Type*} [Category V] {G : Type*} [CommGroup G]

variable (V) in
/-- The action of an element `z` of a commutative group `G` on all representations of `G`,
as a natural automorphism of the identity functor. -/
def actionCentralAut (z : G) : 𝟭 (Action V G) ≅ 𝟭 (Action V G) :=
  NatIso.ofComponents
    (fun X => Action.mkIso (X.ρAut z) (fun g => by
      have h1 : X.ρ (z * g) = X.ρ g ≫ X.ρ z := by rw [map_mul]; rfl
      have h2 : X.ρ (g * z) = X.ρ z ≫ X.ρ g := by rw [map_mul]; rfl
      change X.ρ g ≫ X.ρ z = X.ρ z ≫ X.ρ g
      rw [← h1, ← h2, mul_comm]))
    (fun {X Y} f => by
      ext
      exact (f.comm z).symm)

/-- The component of the automorphism given by `z` at a representation is the action of
`z`. -/
@[simp]
theorem actionCentralAut_hom_app_hom (z : G) (X : Action V G) :
    ((actionCentralAut V z).hom.app X).hom = X.ρ z :=
  rfl

/-- The action of an element of a commutative group on all representations is a monoidal
natural transformation: on a tensor product it is the tensor product of the actions, and on
the unit it is the identity. -/
instance isMonoidal_actionCentralAut [MonoidalCategory V] (z : G) :
    NatTrans.IsMonoidal (actionCentralAut V z).hom where
  unit := by
    ext
    simp
  tensor X Y := by
    ext
    simp

end Action

end PrTensorLemmas

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k}

namespace CentralAlg

/-- The natural automorphism `F_C (τ_a, 𝟙_b)` of the central functor of an `A`–`B`-central
algebra given by a natural automorphism `τ` of the identity functor of `A`. -/
def functorAutOfLeft (C : CentralAlg A B) (τ : 𝟭 A.carrier ≅ 𝟭 A.carrier) :
    C.functor ≅ C.functor :=
  NatIso.ofComponents (fun p => C.functor.mapIso (Iso.prod (τ.app p.1) (Iso.refl p.2)))
    (fun {p q} f => by
      simp only [Functor.mapIso_hom, ← Functor.map_comp]
      congr 1
      ext
      · exact τ.hom.naturality f.1
      · simp)

/-- The component at `(a, b)` of the automorphism of the central functor given by `τ` is
the image of `(τ_a, 𝟙_b)`. -/
theorem functorAutOfLeft_hom_app (C : CentralAlg A B) (τ : 𝟭 A.carrier ≅ 𝟭 A.carrier)
    (p : A.carrier × B.bop.carrier) :
    (C.functorAutOfLeft τ).hom.app p = C.functor.map (Prod.mkHom (τ.hom.app p.1) (𝟙 p.2)) :=
  rfl

/-- The automorphism of the central functor given by a monoidal automorphism of the
identity functor of `A` is monoidal. -/
instance isMonoidal_functorAutOfLeft (C : CentralAlg A B) (τ : 𝟭 A.carrier ≅ 𝟭 A.carrier)
    [NatTrans.IsMonoidal τ.hom] : NatTrans.IsMonoidal (C.functorAutOfLeft τ).hom where
  unit := by
    have h : τ.hom.app (𝟙_ A.carrier) = 𝟙 _ := by
      simpa using NatTrans.IsMonoidal.unit (τ := τ.hom)
    have h' : Prod.mkHom (τ.hom.app (𝟙_ (A.carrier × B.bop.carrier)).1)
        (𝟙 (𝟙_ (A.carrier × B.bop.carrier)).2) = 𝟙 _ :=
      Prod.ext h rfl
    rw [functorAutOfLeft_hom_app, h', CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  tensor p q := by
    have h : τ.hom.app (p.1 ⊗ q.1) = τ.hom.app p.1 ⊗ₘ τ.hom.app q.1 := by
      simpa using NatTrans.IsMonoidal.tensor (τ := τ.hom) p.1 q.1
    have h' : Prod.mkHom (τ.hom.app (p ⊗ q).1) (𝟙 (p ⊗ q).2) =
        (Prod.mkHom (τ.hom.app p.1) (𝟙 p.2) ⊗ₘ Prod.mkHom (τ.hom.app q.1) (𝟙 q.2)) :=
      Prod.ext h (by simp)
    rw [functorAutOfLeft_hom_app, functorAutOfLeft_hom_app, functorAutOfLeft_hom_app, h']
    exact (Functor.LaxMonoidal.μ_natural C.functor _ _).symm

end CentralAlg

end PrTensor
