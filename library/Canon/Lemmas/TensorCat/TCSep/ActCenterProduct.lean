/-
The 2-morphism of a central object of the first factor, on a product of two 1-morphisms of the
3-category of finite tensor categories.
-/
import Canon.Lemmas.TensorCat.TCSep.ActCenter
import Canon.Lemmas.TensorCat.TCSep.CenterLift
import Canon.TensorCat.TC.Subcategory

/-!
# Acting by the centre of the first factor on a product of bimodule categories

Let `e` present the bimodule category `P` as the product of `M`, from `A₁` to `B₁`, and `N`,
from `A₂` to `B₂`, where `TA` presents the tensor category acting on the left of `P` as
`A₁ ⊠ A₂`. An object `x` of the Drinfeld centre of `A₁` gives the object `x ⊠ 𝟙` of the
Drinfeld centre of `A₁ ⊠ A₂` (`TensorCat.FinTensorCat.Product.centerLift`), and acting by it
on `P` is the product of acting by `x` on `M` and of the identity of `N`.

* `TensorCat.FinBimodCat.ExternalProduct.actCenterComparison`: the isomorphisms
  `(x ⊠ 𝟙) ⊙ₗ (m ⊠ n) ≅ (x ⊙ₗ m) ⊠ n`.
* `TensorCat.FinBimodCat.ExternalProduct.isProductVia_actCenter`: they present the
  2-morphism `(x ⊠ 𝟙) ⊙ₗ -` of `P` as a product of the 2-morphism `x ⊙ₗ -` of `M` and of the
  identity of `N`.
* `TensorCat.FinBimodCat.ExternalProduct.actCenterComparison_naturality`: they are natural
  in `x`, so that the 3-morphism of `P` given by a morphism `f` of the centre is the product
  of the 3-morphism of `M` given by `f` and of an identity.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

namespace FinBimodCat.ExternalProduct

section Generators

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, u} k}
  {M : FinBimodCat k A₁ B₁} {N : FinBimodCat k A₂ B₂}
  {TA : FinTensorCat.Product A₁ A₂ A} {TB : FinTensorCat.Product B₁ B₂ B}
  {P : FinBimodCat k A B} (e : ExternalProduct M N TA TB P)

/-- The isomorphisms `(x ⊠ 𝟙) ⊙ₗ (m ⊠ n) ≅ (x ⊙ₗ m) ⊠ n` are natural in `x`. -/
private theorem leftIso_inv_comp_map_actionHomLeft {x x' : A₁.carrier} (f : x ⟶ x')
    (m : M.carrier) (n : N.carrier) :
    TA.functor.map (Prod.mkHom f (𝟙 (𝟙_ A₂.carrier))) ⊵ₗ (e.functor.obj m).obj n ≫
        (e.leftIso x' (𝟙_ A₂.carrier) m n).inv ≫
          (e.functor.obj (x' ⊙ₗ m)).map (λₗ[A₂.carrier] n).hom =
      ((e.leftIso x (𝟙_ A₂.carrier) m n).inv ≫
          (e.functor.obj (x ⊙ₗ m)).map (λₗ[A₂.carrier] n).hom) ≫
        (e.functor.map (f ⊵ₗ m)).app n := by
  have h := e.leftIso_naturality f (𝟙 (𝟙_ A₂.carrier)) (𝟙 m) (𝟙 n)
  simp only [MonoidalLeftAction.actionHom_id, MonoidalLeftAction.id_actionHomLeft,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id, Category.id_comp] at h
  rw [← cancel_epi (e.leftIso x (𝟙_ A₂.carrier) m n).hom, ← reassoc_of% h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, NatTrans.naturality]

/-- The isomorphisms `(x ⊠ 𝟙) ⊙ₗ (m ⊠ n) ≅ (x ⊙ₗ m) ⊠ n` are natural in `m` and `n`. -/
private theorem leftIso_inv_comp_map_actionHomRight (x : A₁.carrier) {m m' : M.carrier}
    {n n' : N.carrier} (f : m ⟶ m') (g : n ⟶ n') :
    TA.functor.obj (x, 𝟙_ A₂.carrier) ⊴ₗ ((e.functor.map f).app n ≫ (e.functor.obj m').map g) ≫
        (e.leftIso x (𝟙_ A₂.carrier) m' n').inv ≫
          (e.functor.obj (x ⊙ₗ m')).map (λₗ[A₂.carrier] n').hom =
      ((e.leftIso x (𝟙_ A₂.carrier) m n).inv ≫
          (e.functor.obj (x ⊙ₗ m)).map (λₗ[A₂.carrier] n).hom) ≫
        (e.functor.map (x ⊴ₗ f)).app n ≫ (e.functor.obj (x ⊙ₗ m')).map g := by
  have h := e.leftIso_naturality (𝟙 x) (𝟙 (𝟙_ A₂.carrier)) f g
  have h₀ : TA.functor.map (Prod.mkHom (𝟙 x) (𝟙 (𝟙_ A₂.carrier))) = 𝟙 _ := TA.functor.map_id _
  rw [h₀] at h
  simp only [MonoidalLeftAction.id_actionHom] at h
  rw [← cancel_epi (e.leftIso x (𝟙_ A₂.carrier) m n).hom, ← reassoc_of% h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp]
  rw [← MonoidalLeftAction.actionUnitIso_hom_naturality, Functor.map_comp,
    NatTrans.naturality_assoc]

/-- The isomorphisms `(x ⊠ 𝟙) ⊙ₗ (m ⊠ n) ≅ (x ⊙ₗ m) ⊠ n` take the half-braiding of `x ⊠ 𝟙`
at `a₁ ⊠ a₂`, given by a morphism `b : x ⊗ a₁ ⟶ a₁ ⊗ x` and the unit constraints of `a₂`, to
`b`, through the isomorphisms `(a₁ ⊙ₗ m) ⊠ (a₂ ⊙ₗ n) ≅ (a₁ ⊠ a₂) ⊙ₗ (m ⊠ n)`. -/
private theorem leftIso_comp_actionHomLeft_map (x a₁ : A₁.carrier) (a₂ : A₂.carrier)
    (m : M.carrier) (n : N.carrier) (b : x ⊗ a₁ ⟶ a₁ ⊗ x) :
    TA.functor.obj (x, 𝟙_ A₂.carrier) ⊴ₗ (e.leftIso a₁ a₂ m n).hom ≫
        ((αₗ (TA.functor.obj (x, 𝟙_ A₂.carrier)) (TA.functor.obj (a₁, a₂))
            ((e.functor.obj m).obj n)).inv ≫
          (μ TA.functor (x, 𝟙_ A₂.carrier) (a₁, a₂) ≫
            TA.functor.map (Prod.mkHom b ((λ_ a₂).hom ≫ (ρ_ a₂).inv)) ≫
              δ TA.functor (a₁, a₂) (x, 𝟙_ A₂.carrier)) ⊵ₗ (e.functor.obj m).obj n ≫
            (αₗ (TA.functor.obj (a₁, a₂)) (TA.functor.obj (x, 𝟙_ A₂.carrier))
              ((e.functor.obj m).obj n)).hom) ≫
          TA.functor.obj (a₁, a₂) ⊴ₗ ((e.leftIso x (𝟙_ A₂.carrier) m n).inv ≫
            (e.functor.obj (x ⊙ₗ m)).map (λₗ[A₂.carrier] n).hom) =
      ((e.leftIso x (𝟙_ A₂.carrier) (a₁ ⊙ₗ m) (a₂ ⊙ₗ n)).inv ≫
          (e.functor.obj (x ⊙ₗ a₁ ⊙ₗ m)).map (λₗ[A₂.carrier] (a₂ ⊙ₗ n)).hom) ≫
        (e.functor.map ((αₗ x a₁ m).inv ≫ b ⊵ₗ m ≫ (αₗ a₁ x m).hom)).app (a₂ ⊙ₗ n) ≫
          (e.leftIso a₁ a₂ (x ⊙ₗ m) n).hom := by
  have assoc₁ := e.leftIso_associativity x a₁ (𝟙_ A₂.carrier) a₂ m n
  have assoc₂ := e.leftIso_associativity a₁ x a₂ (𝟙_ A₂.carrier) m n
  have nat₁ := e.leftIso_naturality b ((λ_ a₂).hom ≫ (ρ_ a₂).inv) (𝟙 m) (𝟙 n)
  have nat₂ := e.leftIso_naturality (𝟙 a₁) (𝟙 a₂) (𝟙 (x ⊙ₗ m)) (λₗ[A₂.carrier] n).hom
  have h₀ : TA.functor.map (Prod.mkHom (𝟙 a₁) (𝟙 a₂)) = 𝟙 _ := TA.functor.map_id _
  rw [h₀] at nat₂
  simp only [MonoidalLeftAction.actionHom_id, MonoidalLeftAction.id_actionHom,
    MonoidalLeftAction.id_actionHomLeft, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.comp_id, Category.id_comp] at nat₁ nat₂
  have hunit : ((λ_ a₂).hom ≫ (ρ_ a₂).inv) ⊵ₗ n ≫ (αₗ a₂ (𝟙_ A₂.carrier) n).hom ≫
      a₂ ⊴ₗ (λₗ[A₂.carrier] n).hom =
        (αₗ (𝟙_ A₂.carrier) a₂ n).hom ≫ (λₗ[A₂.carrier] (a₂ ⊙ₗ n)).hom := by
    rw [MonoidalLeftAction.comp_actionHomLeft, Category.assoc,
      ← MonoidalLeftAction.rightUnitor_actionHom, ← MonoidalLeftAction.comp_actionHomLeft,
      Iso.inv_hom_id, MonoidalLeftAction.id_actionHomLeft, Category.comp_id,
      MonoidalLeftAction.leftUnitor_actionHom]
  rw [← cancel_epi ((e.functor.map (αₗ x a₁ m).hom).app ((𝟙_ A₂.carrier ⊗ a₂) ⊙ₗ n) ≫
      (e.functor.obj (x ⊙ₗ a₁ ⊙ₗ m)).map (αₗ (𝟙_ A₂.carrier) a₂ n).hom ≫
        (e.leftIso x (𝟙_ A₂.carrier) (a₁ ⊙ₗ m) (a₂ ⊙ₗ n)).hom)]
  simp only [Category.assoc]
  rw [reassoc_of% assoc₁, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc,
    MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.comp_actionHomLeft]
  simp only [Category.assoc]
  rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, Functor.Monoidal.δ_μ,
    MonoidalLeftAction.id_actionHomLeft, Category.id_comp, ← reassoc_of% nat₁,
    ← reassoc_of% assoc₂, ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id_assoc,
    ← nat₂]
  simp only [NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
    ← Functor.map_comp_assoc, hunit, Iso.hom_inv_id_assoc]

/-- The isomorphisms `(x ⊠ 𝟙) ⊙ₗ (m ⊠ n) ≅ (x ⊙ₗ m) ⊠ n` take the middle associator of the
product to the middle associator of the first factor, through the isomorphisms
`(m ⊙ᵣ b₁) ⊠ (n ⊙ᵣ b₂) ≅ (m ⊠ n) ⊙ᵣ (b₁ ⊠ b₂)`. -/
private theorem rightIso_comp_middleAssocIso_inv (x : A₁.carrier) (m : M.carrier)
    (n : N.carrier) (b₁ : B₁.carrier) (b₂ : B₂.carrier) :
    TA.functor.obj (x, 𝟙_ A₂.carrier) ⊴ₗ (e.rightIso m n b₁ b₂).hom ≫
        (BimoduleCategory.middleAssocIso (TA.functor.obj (x, 𝟙_ A₂.carrier))
          ((e.functor.obj m).obj n) (TB.functor.obj (b₁, b₂))).inv ≫
          ((e.leftIso x (𝟙_ A₂.carrier) m n).inv ≫
            (e.functor.obj (x ⊙ₗ m)).map (λₗ[A₂.carrier] n).hom) ⊵ᵣ TB.functor.obj (b₁, b₂) =
      ((e.leftIso x (𝟙_ A₂.carrier) (m ⊙ᵣ b₁) (n ⊙ᵣ b₂)).inv ≫
          (e.functor.obj (x ⊙ₗ m ⊙ᵣ b₁)).map (λₗ[A₂.carrier] (n ⊙ᵣ b₂)).hom) ≫
        (e.functor.map (BimoduleCategory.middleAssocIso x m b₁).inv).app (n ⊙ᵣ b₂) ≫
          (e.rightIso (x ⊙ₗ m) n b₁ b₂).hom := by
  have mid := e.middle x (𝟙_ A₂.carrier) m n b₁ b₂
  have nat := e.rightIso_naturality (𝟙 (x ⊙ₗ m)) (λₗ[A₂.carrier] n).hom (𝟙 b₁) (𝟙 b₂)
  have h₀ : TB.functor.map (Prod.mkHom (𝟙 b₁) (𝟙 b₂)) = 𝟙 _ := TB.functor.map_id _
  rw [h₀] at nat
  simp only [MonoidalRightAction.actionHom_id, MonoidalRightAction.id_actionHomLeft,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at nat
  have hunit := BimoduleCategory.triangle_left (C := A₂.carrier) n b₂
  rw [← cancel_epi ((e.functor.map (BimoduleCategory.middleAssocIso x m b₁).hom).app
      ((𝟙_ A₂.carrier ⊙ₗ n) ⊙ᵣ b₂) ≫
    (e.functor.obj (x ⊙ₗ m ⊙ᵣ b₁)).map
      (BimoduleCategory.middleAssocIso (𝟙_ A₂.carrier) n b₂).hom ≫
        (e.leftIso x (𝟙_ A₂.carrier) (m ⊙ᵣ b₁) (n ⊙ᵣ b₂)).hom)]
  simp only [Category.assoc]
  rw [reassoc_of% mid, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc,
    ← MonoidalRightAction.comp_actionHomLeft, Iso.hom_inv_id_assoc, ← nat]
  simp only [NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
    ← Functor.map_comp_assoc, hunit, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    NatTrans.id_app, Category.id_comp]

end Generators

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, w, w + 1} k}
  {M : FinBimodCat k A₁ B₁} {N : FinBimodCat k A₂ B₂}
  {TA : FinTensorCat.Product A₁ A₂ A} {TB : FinTensorCat.Product B₁ B₂ B}
  {P : FinBimodCat k A B}

/-- The comparison of the 2-morphism `(x ⊠ 𝟙) ⊙ₗ -` of a product `P` of `M` and `N` with the
2-morphism `x ⊙ₗ -` of `M` and the identity of `N`, for an object `x` of the Drinfeld centre
of the tensor category acting on the left of `M`: the isomorphisms
`(x ⊠ 𝟙) ⊙ₗ (m ⊠ n) ≅ (x ⊙ₗ m) ⊠ (𝟙 ⊙ₗ n) ≅ (x ⊙ₗ m) ⊠ n` given by the product and by the
unit isomorphism of the action on `N`. -/
noncomputable def actCenterComparison (e : ExternalProduct M N TA TB P)
    (x : DrinfeldCenter A₁.carrier) :
    SubThreeCat.ProductComparison e e (M.actCenter.obj x) (𝟙 N)
      (P.actCenter.obj (TA.centerLift.obj x)) :=
  fun m n => (e.leftIso ((DrinfeldCenter.forget A₁.carrier).obj x) (𝟙_ A₂.carrier) m n).symm ≪≫
    (e.functor.obj ((DrinfeldCenter.forget A₁.carrier).obj x ⊙ₗ m)).mapIso (λₗ n)

/-- The comparison is natural in the central object: through it, the 3-morphism of `P` given
by the morphism `f ⊠ 𝟙` of the centre has the components of the 3-morphism of `M` given by
`f`. -/
theorem actCenterComparison_naturality (e : ExternalProduct M N TA TB P)
    {x x' : DrinfeldCenter A₁.carrier} (f : x ⟶ x') (m : M.carrier) (n : N.carrier) :
    (P.actCenter.map (TA.centerLift.map f)).1.app ((e.functor.obj m).obj n) ≫
        (e.actCenterComparison x' m n).hom =
      (e.actCenterComparison x m n).hom ≫
        (e.functor.map ((M.actCenter.map f).1.app m)).app n :=
  e.leftIso_inv_comp_map_actionHomLeft ((DrinfeldCenter.forget A₁.carrier).map f) m n

/-- For an object `x` of the Drinfeld centre of the tensor category acting on the left of
`M`, the 2-morphism `(x ⊠ 𝟙) ⊙ₗ -` of a product `P` of `M` and `N` is a product of the
2-morphism `x ⊙ₗ -` of `M` and of the identity of `N`, through the isomorphisms
`(x ⊠ 𝟙) ⊙ₗ (m ⊠ n) ≅ (x ⊙ₗ m) ⊠ n`. -/
theorem isProductVia_actCenter (e : ExternalProduct M N TA TB P)
    (x : DrinfeldCenter A₁.carrier) :
    SubThreeCat.IsProductVia e e (M.actCenter.obj x) (𝟙 N)
      (P.actCenter.obj (TA.centerLift.obj x)) (e.actCenterComparison x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m m' n n' f g
    exact e.leftIso_inv_comp_map_actionHomRight ((DrinfeldCenter.forget A₁.carrier).obj x) f g
  · intro a₁ a₂ m n
    have h := e.leftIso_comp_actionHomLeft_map ((DrinfeldCenter.forget A₁.carrier).obj x) a₁ a₂
      m n (DrinfeldCenter.halfBraiding x a₁).hom
    rw [← TA.centerLiftBraiding_β_hom x a₁ a₂] at h
    have hid : δₗ (𝟙 N : N ⟶ N).toFunctor a₂ n = 𝟙 (a₂ ⊙ₗ n) := rfl
    rw [hid]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact h
  · intro m n b₁ b₂
    have h := e.rightIso_comp_middleAssocIso_inv ((DrinfeldCenter.forget A₁.carrier).obj x)
      m n b₁ b₂
    have hid : δᵣ (𝟙 N : N ⟶ N).toFunctor n b₂ = 𝟙 (n ⊙ᵣ b₂) := rfl
    rw [hid]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact h

end FinBimodCat.ExternalProduct

end TensorCat
