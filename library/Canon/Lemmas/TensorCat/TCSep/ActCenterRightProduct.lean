/-
The right action of the centre of a factor on an external product of bimodule categories.
-/
import Canon.Lemmas.TensorCat.TCSep.ActCenter
import Canon.Lemmas.TensorCat.TCSep.CenterLift
import Canon.TensorCat.TC.Subcategory

/-!
# The right action of the centre of a factor on an external product

Let `P` be an external product `M ⊠ N` of an `A₁`-`B₁`-bimodule category `M` and an
`A₂`-`B₂`-bimodule category `N`, over presentations `A = A₁ ⊠ A₂` and `B = B₁ ⊠ B₂`. An object
`y` of the Drinfeld centre of `B₁` gives the central object `y ⊠ 𝟙` of `B`
(`FinTensorCat.Product.centerLift`), and both act on the right as bimodule endofunctors
(`FinBimodCat.actCenterRight`). This file shows that the right action of `y ⊠ 𝟙` on `P` is the
product, in the sense of `SubThreeCat.IsProductVia`, of the right action of `y` on `M` and of
the identity of `N`, naturally in `y`:

* `FinBimodCat.ExternalProduct.actCenterRightComparison`: the comparison
  `(m ⊠ n) ⊙ᵣ (y ⊠ 𝟙) ≅ (m ⊙ᵣ y) ⊠ n`;
* `FinBimodCat.ExternalProduct.isProductVia_actCenterRight`: it exhibits the right action of
  `y ⊠ 𝟙` as the product;
* `FinBimodCat.ExternalProduct.actCenterRightComparison_naturality`: its naturality in `y`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w

namespace FinBimodCat.ExternalProduct

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, w, w + 1} k}
  {M : FinBimodCat k A₁ B₁} {N : FinBimodCat k A₂ B₂}
  {TA : FinTensorCat.Product A₁ A₂ A} {TB : FinTensorCat.Product B₁ B₂ B}
  {P : FinBimodCat k A B}

/-- The isomorphisms `(m ⊠ n) ⊙ᵣ (y ⊠ 𝟙) ≅ (m ⊙ᵣ y) ⊠ n` of an external product are natural
in `m` and `n`. -/
theorem rightIso_inv_comp_map_actionUnitIso_naturality (e : ExternalProduct M N TA TB P)
    (y : B₁.carrier) {m m' : M.carrier} {n n' : N.carrier} (f : m ⟶ m') (g : n ⟶ n') :
    ((e.functor.map f).app n ≫ (e.functor.obj m').map g) ⊵ᵣ
          TB.functor.obj (y, 𝟙_ B₂.carrier) ≫
        (e.rightIso m' n' y (𝟙_ B₂.carrier)).inv ≫
          (e.functor.obj (m' ⊙ᵣ y)).map (ρᵣ n').hom =
      ((e.rightIso m n y (𝟙_ B₂.carrier)).inv ≫ (e.functor.obj (m ⊙ᵣ y)).map (ρᵣ n).hom) ≫
        (e.functor.map (f ⊵ᵣ y)).app n ≫ (e.functor.obj (m' ⊙ᵣ y)).map g := by
  have h := e.rightIso_naturality f g (𝟙 y) (𝟙 (𝟙_ B₂.carrier))
  have hT : TB.functor.map (Prod.mkHom (𝟙 y) (𝟙 (𝟙_ B₂.carrier))) = 𝟙 _ := TB.functor.map_id _
  rw [hT, MonoidalRightAction.actionHom_id, MonoidalRightAction.actionHom_id,
    MonoidalRightAction.actionHom_id] at h
  rw [← cancel_epi (e.rightIso m n y (𝟙_ B₂.carrier)).hom, ← reassoc_of% h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Functor.map_comp, ← MonoidalRightAction.actionUnitIso_hom_naturality, Functor.map_comp,
    ← NatTrans.naturality_assoc]

/-- The isomorphisms `(m ⊠ n) ⊙ᵣ (y ⊠ 𝟙) ≅ (m ⊙ᵣ y) ⊠ n` of an external product are
compatible with the middle associators. -/
theorem middleAssocIso_comp_rightIso_inv (e : ExternalProduct M N TA TB P) (y : B₁.carrier)
    (a₁ : A₁.carrier) (a₂ : A₂.carrier) (m : M.carrier) (n : N.carrier) :
    (e.leftIso a₁ a₂ m n).hom ⊵ᵣ TB.functor.obj (y, 𝟙_ B₂.carrier) ≫
        (BimoduleCategory.middleAssocIso (TA.functor.obj (a₁, a₂)) ((e.functor.obj m).obj n)
          (TB.functor.obj (y, 𝟙_ B₂.carrier))).hom ≫
          TA.functor.obj (a₁, a₂) ⊴ₗ ((e.rightIso m n y (𝟙_ B₂.carrier)).inv ≫
            (e.functor.obj (m ⊙ᵣ y)).map (ρᵣ n).hom) =
      ((e.rightIso (a₁ ⊙ₗ m) (a₂ ⊙ₗ n) y (𝟙_ B₂.carrier)).inv ≫
          (e.functor.obj ((a₁ ⊙ₗ m) ⊙ᵣ y)).map (ρᵣ (a₂ ⊙ₗ n)).hom) ≫
        (e.functor.map (BimoduleCategory.middleAssocIso a₁ m y).hom).app (a₂ ⊙ₗ n) ≫
          (e.functor.obj (a₁ ⊙ₗ m ⊙ᵣ y)).map (𝟙 (a₂ ⊙ₗ n)) ≫
            (e.leftIso a₁ a₂ (m ⊙ᵣ y) n).hom := by
  have h := e.middle a₁ a₂ m n y (𝟙_ B₂.carrier)
  have hn := e.leftIso_naturality (𝟙 a₁) (𝟙 a₂) (𝟙 (m ⊙ᵣ y)) (ρᵣ[B₂.carrier] n).hom
  have hT : TA.functor.map (Prod.mkHom (𝟙 a₁) (𝟙 a₂)) = 𝟙 _ := TA.functor.map_id _
  rw [hT, MonoidalLeftAction.id_actionHom, MonoidalLeftAction.id_actionHom,
    MonoidalLeftAction.id_actionHom, MonoidalLeftAction.actionHomRight_id,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    NatTrans.id_app, Category.id_comp, Category.id_comp] at hn
  rw [← cancel_epi (e.rightIso (a₁ ⊙ₗ m) (a₂ ⊙ₗ n) y (𝟙_ B₂.carrier)).hom, ← reassoc_of% h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, CategoryTheory.Functor.map_id,
    Category.id_comp]
  rw [← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id_assoc, ← hn,
    ← Functor.map_comp_assoc, BimoduleCategory.triangle_right, NatTrans.naturality_assoc]

/-- The isomorphisms `(m ⊠ n) ⊙ᵣ (y ⊠ 𝟙) ≅ (m ⊙ᵣ y) ⊠ n` of an external product carry the
structure for the right action of `- ⊙ᵣ (y ⊠ 𝟙)`, for a half-braiding of `y ⊠ 𝟙` that on the
generators is given by isomorphisms `βy b₁ : y ⊗ b₁ ≅ b₁ ⊗ y` and the unit constraints, to
that of `- ⊙ᵣ y` given by the `βy b₁`. -/
theorem rightIso_comp_braiding (e : ExternalProduct M N TA TB P) {y : B₁.carrier}
    (βy : ∀ b₁ : B₁.carrier, y ⊗ b₁ ≅ b₁ ⊗ y)
    (βz : ∀ w : B.carrier, TB.functor.obj (y, 𝟙_ B₂.carrier) ⊗ w ≅
      w ⊗ TB.functor.obj (y, 𝟙_ B₂.carrier))
    (hz : ∀ (b₁ : B₁.carrier) (b₂ : B₂.carrier), (βz (TB.functor.obj (b₁, b₂))).hom =
      μ TB.functor (y, 𝟙_ B₂.carrier) (b₁, b₂) ≫
        TB.functor.map (Prod.mkHom (βy b₁).hom ((λ_ b₂).hom ≫ (ρ_ b₂).inv)) ≫
          δ TB.functor (b₁, b₂) (y, 𝟙_ B₂.carrier))
    (m : M.carrier) (n : N.carrier) (b₁ : B₁.carrier) (b₂ : B₂.carrier) :
    (e.rightIso m n b₁ b₂).hom ⊵ᵣ TB.functor.obj (y, 𝟙_ B₂.carrier) ≫
        ((αᵣ ((e.functor.obj m).obj n) (TB.functor.obj (b₁, b₂))
            (TB.functor.obj (y, 𝟙_ B₂.carrier))).inv ≫
          (e.functor.obj m).obj n ⊴ᵣ (βz (TB.functor.obj (b₁, b₂))).inv ≫
            (αᵣ ((e.functor.obj m).obj n) (TB.functor.obj (y, 𝟙_ B₂.carrier))
              (TB.functor.obj (b₁, b₂))).hom) ≫
          ((e.rightIso m n y (𝟙_ B₂.carrier)).inv ≫
            (e.functor.obj (m ⊙ᵣ y)).map (ρᵣ n).hom) ⊵ᵣ TB.functor.obj (b₁, b₂) =
      ((e.rightIso (m ⊙ᵣ b₁) (n ⊙ᵣ b₂) y (𝟙_ B₂.carrier)).inv ≫
          (e.functor.obj ((m ⊙ᵣ b₁) ⊙ᵣ y)).map (ρᵣ (n ⊙ᵣ b₂)).hom) ≫
        (e.functor.map ((αᵣ m b₁ y).inv ≫ m ⊴ᵣ (βy b₁).inv ≫ (αᵣ m y b₁).hom)).app
            (n ⊙ᵣ b₂) ≫
          (e.functor.obj ((m ⊙ᵣ y) ⊙ᵣ b₁)).map (𝟙 (n ⊙ᵣ b₂)) ≫
            (e.rightIso (m ⊙ᵣ y) n b₁ b₂).hom := by
  have A1 := e.rightIso_associativity m n b₁ y b₂ (𝟙_ B₂.carrier)
  have A2 := e.rightIso_associativity m n y b₁ (𝟙_ B₂.carrier) b₂
  have N1 := e.rightIso_naturality (𝟙 m) (𝟙 n) (βy b₁).inv ((ρ_ b₂).hom ≫ (λ_ b₂).inv)
  have N2 := e.rightIso_naturality (𝟙 (m ⊙ᵣ y)) (ρᵣ[B₂.carrier] n).hom (𝟙 b₁) (𝟙 b₂)
  have hzinv : (βz (TB.functor.obj (b₁, b₂))).inv =
      μ TB.functor (b₁, b₂) (y, 𝟙_ B₂.carrier) ≫
        TB.functor.map (Prod.mkHom (βy b₁).inv ((ρ_ b₂).hom ≫ (λ_ b₂).inv)) ≫
          δ TB.functor (y, 𝟙_ B₂.carrier) (b₁, b₂) := by
    rw [← cancel_epi (βz (TB.functor.obj (b₁, b₂))).hom, Iso.hom_inv_id, hz]
    simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc]
    have hid : TB.functor.map (Prod.mkHom (βy b₁).hom ((λ_ b₂).hom ≫ (ρ_ b₂).inv)) ≫
        TB.functor.map (Prod.mkHom (βy b₁).inv ((ρ_ b₂).hom ≫ (λ_ b₂).inv)) = 𝟙 _ := by
      rw [← TB.functor.map_comp]
      have h : Prod.mkHom (βy b₁).hom ((λ_ b₂).hom ≫ (ρ_ b₂).inv) ≫
          Prod.mkHom (βy b₁).inv ((ρ_ b₂).hom ≫ (λ_ b₂).inv) = 𝟙 _ := by
        apply CategoryTheory.Prod.hom_ext <;> simp
      rw [h]
      exact TB.functor.map_id _
    rw [reassoc_of% hid, Functor.Monoidal.μ_δ]
  have hT1 : TB.functor.map (Prod.mkHom (𝟙 b₁) (𝟙 b₂)) = 𝟙 _ := TB.functor.map_id _
  simp only [MonoidalRightAction.id_actionHom, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp] at N1
  rw [hT1] at N2
  simp only [MonoidalRightAction.actionHom_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp, MonoidalRightAction.id_actionHomLeft] at N2
  have hm : m ⊴ᵣ (βy b₁).inv ≫ (αᵣ m y b₁).hom =
      (αᵣ m b₁ y).hom ≫ (αᵣ m b₁ y).inv ≫ m ⊴ᵣ (βy b₁).inv ≫ (αᵣ m y b₁).hom := by
    rw [Iso.hom_inv_id_assoc]
  have hn : n ⊴ᵣ ((ρ_ b₂).hom ≫ (λ_ b₂).inv) ≫ (αᵣ n (𝟙_ B₂.carrier) b₂).hom ≫
      (ρᵣ n).hom ⊵ᵣ b₂ = (αᵣ n b₂ (𝟙_ B₂.carrier)).hom ≫ (ρᵣ (n ⊙ᵣ b₂)).hom := by
    rw [← MonoidalRightAction.actionHom_rightUnitor, ← MonoidalRightAction.actionHom_leftUnitor,
      ← MonoidalRightAction.actionHomRight_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hδμ : (e.functor.obj m).obj n ⊴ᵣ δ TB.functor (b₁, b₂) (y, 𝟙_ B₂.carrier) ≫
      (e.functor.obj m).obj n ⊴ᵣ μ TB.functor (b₁, b₂) (y, 𝟙_ B₂.carrier) = 𝟙 _ := by
    rw [← MonoidalRightAction.actionHomRight_comp, Functor.Monoidal.δ_μ]
    exact MonoidalRightAction.actionHomRight_id _ _
  rw [← cancel_epi ((e.functor.map (αᵣ m b₁ y).hom).app (n ⊙ᵣ b₂ ⊗ 𝟙_ B₂.carrier) ≫
      (e.functor.obj ((m ⊙ᵣ b₁) ⊙ᵣ y)).map (αᵣ n b₂ (𝟙_ B₂.carrier)).hom ≫
        (e.rightIso (m ⊙ᵣ b₁) (n ⊙ᵣ b₂) y (𝟙_ B₂.carrier)).hom)]
  simp only [Category.assoc]
  rw [reassoc_of% A1, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, hzinv]
  simp only [MonoidalRightAction.actionHomRight_comp, Category.assoc]
  rw [reassoc_of% hδμ, ← reassoc_of% N1,
    ← reassoc_of% A2, MonoidalRightAction.comp_actionHomLeft,
    ← MonoidalRightAction.comp_actionHomLeft_assoc, Iso.hom_inv_id,
    MonoidalRightAction.id_actionHomLeft, Category.id_comp, ← N2]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, NatTrans.naturality_assoc,
    ← NatTrans.comp_app_assoc, ← Functor.map_comp, ← Functor.map_comp_assoc]
  rw [hn, ← hm]

/-- The isomorphisms `(m ⊠ n) ⊙ᵣ (y ⊠ 𝟙) ≅ (m ⊙ᵣ y) ⊠ n` of an external product are natural
in `y`. -/
theorem actionHomRight_comp_rightIso_inv (e : ExternalProduct M N TA TB P) {y y' : B₁.carrier}
    (f : y ⟶ y') (m : M.carrier) (n : N.carrier) :
    (e.functor.obj m).obj n ⊴ᵣ TB.functor.map (Prod.mkHom f (𝟙 (𝟙_ B₂.carrier))) ≫
        (e.rightIso m n y' (𝟙_ B₂.carrier)).inv ≫
          (e.functor.obj (m ⊙ᵣ y')).map (ρᵣ n).hom =
      ((e.rightIso m n y (𝟙_ B₂.carrier)).inv ≫ (e.functor.obj (m ⊙ᵣ y)).map (ρᵣ n).hom) ≫
        (e.functor.map (m ⊴ᵣ f)).app n := by
  have h := e.rightIso_naturality (𝟙 m) (𝟙 n) f (𝟙 (𝟙_ B₂.carrier))
  simp only [MonoidalRightAction.id_actionHom, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp, MonoidalRightAction.actionHomRight_id] at h
  rw [← cancel_epi (e.rightIso m n y (𝟙_ B₂.carrier)).hom, ← reassoc_of% h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, NatTrans.naturality]

/-- The comparison exhibiting the right action of `y ⊠ 𝟙`, for `y` in the Drinfeld centre of
the first factor `B₁`, on an external product `M ⊠ N` as the product of the right action of
`y` on `M` and of the identity of `N`: at `m`, `n` it is the isomorphism
`(m ⊠ n) ⊙ᵣ (y ⊠ 𝟙) ≅ (m ⊙ᵣ y) ⊠ (n ⊙ᵣ 𝟙) ≅ (m ⊙ᵣ y) ⊠ n`. -/
noncomputable def actCenterRightComparison (e : ExternalProduct M N TA TB P)
    (y : DrinfeldCenter B₁.carrier) :
    SubThreeCat.ProductComparison e e (M.actCenterRight.obj y) (𝟙 N)
      (P.actCenterRight.obj (TB.centerLift.obj y)) :=
  fun m n => (e.rightIso m n ((DrinfeldCenter.forget B₁.carrier).obj y) (𝟙_ B₂.carrier)).symm ≪≫
    (e.functor.obj (m ⊙ᵣ (DrinfeldCenter.forget B₁.carrier).obj y)).mapIso (ρᵣ n)

/-- The right action of `y ⊠ 𝟙` on an external product `M ⊠ N` is the product of the right
action of the central object `y` on `M` and of the identity of `N`. -/
theorem isProductVia_actCenterRight (e : ExternalProduct M N TA TB P)
    (y : DrinfeldCenter B₁.carrier) :
    SubThreeCat.IsProductVia e e (M.actCenterRight.obj y) (𝟙 N)
      (P.actCenterRight.obj (TB.centerLift.obj y)) (e.actCenterRightComparison y) := by
  refine ⟨fun {m m' n n'} f g => ?_, fun a₁ a₂ m n => ?_, fun m n b₁ b₂ => ?_⟩
  · exact e.rightIso_inv_comp_map_actionUnitIso_naturality _ f g
  · exact e.middleAssocIso_comp_rightIso_inv _ a₁ a₂ m n
  · exact e.rightIso_comp_braiding (fun b => DrinfeldCenter.halfBraiding y b)
      (fun w => (TB.centerLiftBraiding y).β w) (TB.centerLiftBraiding_β_hom y) m n b₁ b₂

/-- The comparisons of the right actions of `y ⊠ 𝟙` are natural in the central object `y`:
the right action of `f ⊠ 𝟙` on `M ⊠ N` corresponds to the right action of `f` on `M`. -/
theorem actCenterRightComparison_naturality (e : ExternalProduct M N TA TB P)
    {y y' : DrinfeldCenter B₁.carrier} (f : y ⟶ y') (m : M.carrier) (n : N.carrier) :
    (P.actCenterRight.map (TB.centerLift.map f)).1.app ((e.functor.obj m).obj n) ≫
        (e.actCenterRightComparison y' m n).hom =
      (e.actCenterRightComparison y m n).hom ≫
        (e.functor.map ((M.actCenterRight.map f).1.app m)).app n :=
  e.actionHomRight_comp_rightIso_inv ((DrinfeldCenter.forget B₁.carrier).map f) m n

end FinBimodCat.ExternalProduct

end TensorCat
