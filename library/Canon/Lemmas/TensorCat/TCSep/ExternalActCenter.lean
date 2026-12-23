/-
The action of a central object `x ⊠ 𝟙` on an external product of bimodule categories: its
regularity, and the comparison of the left and right actions on `A ⊠ N`.
-/
import Canon.Lemmas.TensorCat.TCSep.ActCenterProduct
import Canon.Lemmas.TensorCat.TCSep.ActCenterRightProduct
import Canon.Lemmas.TensorCat.TCSep.ProductTransformation
import Canon.Lemmas.TensorCat.TCSep.RegularActCenterIso

/-!
# Central objects acting on an external product of bimodule categories

Let `e` present `P` as the external product of the bimodule categories `M`, from `A₁` to
`B₁`, and `N`, from `A₂` to `B₂`. An object `x` of the Drinfeld centre of `A₁` gives the
object `x ⊠ 𝟙` of the Drinfeld centre of `A₁ ⊠ A₂` (`TensorCat.FinTensorCat.Product.centerLift`),
and the 2-morphism `(x ⊠ 𝟙) ⊙ₗ -` of `P` is the product of the 2-morphism `x ⊙ₗ -` of `M` and
the identity of `N`; likewise on the right.

* `TensorCat.FinBimodCat.ExternalProduct.isProductTransformation_actCenter_map`,
  `TensorCat.FinBimodCat.ExternalProduct.isProductTransformation_actCenterRight_map`: for a
  morphism `f` of the centre, the 3-morphism `(f ⊠ 𝟙) ⊙ₗ -` of `P` is the product of the
  3-morphism `f ⊙ₗ -` of `M` and the identity; likewise on the right.
* `TensorCat.FinBimodCat.ExternalProduct.exists_comp_comp_eq_actCenter`: if the 3-morphism
  `φ ⊙ₗ -` of `M` is von Neumann regular, so is the 3-morphism `(φ ⊠ 𝟙) ⊙ₗ -` of `P`.
* `TensorCat.FinBimodCat.ExternalProduct.nonempty_actCenter_iso_actCenterRight`: when `M` is
  the identity bimodule category of `A₁`, the 2-morphisms `(x ⊠ 𝟙) ⊙ₗ -` and `- ⊙ᵣ (x ⊠ 𝟙)` of
  `P` are isomorphic, naturally in `x`: the isomorphism is the product of the half-braiding
  of `x` and the identity.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w

namespace FinBimodCat.ExternalProduct

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, w, w + 1} k}

section Left

variable {M : FinBimodCat k A₁ B₁} {N : FinBimodCat k A₂ B₂}
  {TA : FinTensorCat.Product A₁ A₂ A} {TB : FinTensorCat.Product B₁ B₂ B}
  {P : FinBimodCat k A B}

/-- The action of `f ⊠ 𝟙` on an external product is the product of the action of the
morphism `f` of the centre on the first factor and of the identity. -/
theorem isProductTransformation_actCenter_map (e : ExternalProduct M N TA TB P)
    {x x' : DrinfeldCenter A₁.carrier} (f : x ⟶ x') :
    SubThreeCat.IsProductTransformation e e (e.actCenterComparison x)
      (e.actCenterComparison x') (M.actCenter.map f) (𝟙 (𝟙 N))
      (P.actCenter.map (TA.centerLift.map f)) :=
  ⟨e.isProductVia_actCenter x, e.isProductVia_actCenter x', fun m n => by
    rw [e.actCenterComparison_naturality f m n]
    exact (congrArg _ ((Category.comp_id _).symm.trans
      (congrArg _ (CategoryTheory.Functor.map_id _ _).symm)))⟩

/-- The right action of `f ⊠ 𝟙` on an external product is the product of the right action of
the morphism `f` of the centre on the first factor and of the identity. -/
theorem isProductTransformation_actCenterRight_map (e : ExternalProduct M N TA TB P)
    {y y' : DrinfeldCenter B₁.carrier} (f : y ⟶ y') :
    SubThreeCat.IsProductTransformation e e (e.actCenterRightComparison y)
      (e.actCenterRightComparison y') (M.actCenterRight.map f) (𝟙 (𝟙 N))
      (P.actCenterRight.map (TB.centerLift.map f)) :=
  ⟨e.isProductVia_actCenterRight y, e.isProductVia_actCenterRight y', fun m n => by
    rw [e.actCenterRightComparison_naturality f m n]
    exact (congrArg _ ((Category.comp_id _).symm.trans
      (congrArg _ (CategoryTheory.Functor.map_id _ _).symm)))⟩

/-- Regularity of the action of a morphism of the centre passes to an external product: if
the 3-morphism of `φ` on `M` has a quasi-inverse, so has the 3-morphism of `φ ⊠ 𝟙` on the
external product of `M` with any `N`. -/
theorem exists_comp_comp_eq_actCenter (e : ExternalProduct M N TA TB P)
    {x y : DrinfeldCenter A₁.carrier} (φ : x ⟶ y)
    (h : ∃ ξ : M.actCenter.obj y ⟶ M.actCenter.obj x,
      M.actCenter.map φ ≫ ξ ≫ M.actCenter.map φ = M.actCenter.map φ) :
    ∃ ξ : P.actCenter.obj (TA.centerLift.obj y) ⟶ P.actCenter.obj (TA.centerLift.obj x),
      P.actCenter.map (TA.centerLift.map φ) ≫ ξ ≫ P.actCenter.map (TA.centerLift.map φ) =
        P.actCenter.map (TA.centerLift.map φ) := by
  obtain ⟨ξ, hξ⟩ := h
  obtain ⟨γ, -, hγ⟩ := SubThreeCat.exists_comp_comp_eq_of_isProductTransformation
    (e.isProductTransformation_actCenter_map φ) (α' := ξ) (β' := 𝟙 (𝟙 N)) hξ (by simp)
  exact ⟨γ, hγ⟩

end Left

section Iso

variable {N : FinBimodCat k A₂ B₂} {TA : FinTensorCat.Product A₁ A₂ A}
  {TB : FinTensorCat.Product A₁ B₂ B} {P : FinBimodCat k A B}

/-- On the external product of the identity bimodule category of `A₁` with `N`, acting on the
left by `x ⊠ 𝟙` is isomorphic to acting on the right by `x ⊠ 𝟙`, naturally in the central
object `x` of `A₁`. -/
theorem nonempty_actCenter_iso_actCenterRight (e : ExternalProduct (regular A₁) N TA TB P) :
    Nonempty (TA.centerLift ⋙ P.actCenter ≅ TB.centerLift ⋙ P.actCenterRight) := by
  have hγ : ∀ x : DrinfeldCenter A₁.carrier,
      ∃ γ : P.actCenter.obj (TA.centerLift.obj x) ⟶ P.actCenterRight.obj (TB.centerLift.obj x),
        SubThreeCat.IsProductTransformation e e (e.actCenterComparison x)
          (e.actCenterRightComparison x) (regularActCenterIso A₁ x).hom (𝟙 (𝟙 N)) γ :=
    fun x => SubThreeCat.exists_isProductTransformation (e.isProductVia_actCenter x)
      (e.isProductVia_actCenterRight x) _ _
  choose γ hγ using hγ
  have hiso : ∀ x, IsIso (γ x) := fun x => SubThreeCat.isIso_of_isProductTransformation (hγ x)
  refine ⟨NatIso.ofComponents (fun x => asIso (γ x)) fun {x y} f => ?_⟩
  have h₁ := SubThreeCat.isProductTransformation_comp
    (e.isProductTransformation_actCenter_map f) (hγ y)
  have h₂ := SubThreeCat.isProductTransformation_comp (hγ x)
    (e.isProductTransformation_actCenterRight_map f)
  rw [regularActCenterIso_hom_naturality] at h₁
  exact SubThreeCat.eq_of_isProductTransformation h₁ h₂

end Iso

end FinBimodCat.ExternalProduct

end TensorCat
