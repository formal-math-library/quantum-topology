/-
Products of 3-morphisms of the 3-category of finite tensor categories: through given
presentations of the source and of the target as products, two 3-morphisms have exactly one
product, and products compose.
-/
import Canon.Lemmas.TensorCat.CurriedMonoidal
import Canon.Lemmas.TensorCat.LineatorGenerators
import Canon.TensorCat.TC.Subcategory

/-!
# Products of 3-morphisms

Let `E` present `P` as the product of the 1-morphisms `M` and `N`, and `E'` present `P'` as
the product of `M'` and `N'`, over the same presentations of the acting tensor categories.
A 3-morphism `γ : H ⟶ H'` between 2-morphisms `P ⟶ P'` is the product of `α : F ⟶ F'` and
`β : G ⟶ G'` through comparisons `e` of `H` with `F`, `G` and `e'` of `H'` with `F'`, `G'`
when it has the components `α m ⊠ β n` at the objects `m ⊠ n`
(`TensorCat.SubThreeCat.IsProductTransformation`).

* `TensorCat.FinBimodCat.ExternalProduct.hom_ext`: a 3-morphism out of a product is
  determined by its components at the objects `m ⊠ n`.
* `TensorCat.SubThreeCat.eq_of_isProductTransformation`: a product of two 3-morphisms
  through given comparisons is unique.
* `TensorCat.SubThreeCat.exists_isProductTransformation`: it exists, by the universal
  property of the Deligne tensor product.
* `TensorCat.SubThreeCat.isProductTransformation_comp`: products compose.
* `TensorCat.SubThreeCat.isIso_of_isProductTransformation`: a product of invertible
  3-morphisms is invertible.
* `TensorCat.SubThreeCat.exists_comp_comp_eq_of_isProductTransformation`: a product of two
  3-morphisms that have generalised inverses has one.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits Bicategory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, u} k}
  {M M' : FinBimodCat k A₁ B₁} {N N' : FinBimodCat k A₂ B₂}
  {TA : FinTensorCat.Product A₁ A₂ A} {TB : FinTensorCat.Product B₁ B₂ B}
  {P P' : FinBimodCat k A B}

/-- A 3-morphism between 2-morphisms out of a product of two 1-morphisms is determined by
its components at the objects `m ⊠ n`. -/
theorem FinBimodCat.ExternalProduct.hom_ext (E : FinBimodCat.ExternalProduct M N TA TB P)
    {H H' : P ⟶ P'} {γ γ' : H ⟶ H'}
    (h : ∀ (m : M.carrier) (n : N.carrier),
      γ.1.app ((E.functor.obj m).obj n) = γ'.1.app ((E.functor.obj m).obj n)) : γ = γ' :=
  Subtype.ext (E.isDeligneTensorProduct.natTrans_ext P'.isFiniteAbelian.abelian
    H.isRightExactLinear H'.isRightExactLinear h)

namespace SubThreeCat

variable {E : FinBimodCat.ExternalProduct M N TA TB P}
  {E' : FinBimodCat.ExternalProduct M' N' TA TB P'}
  {F F' F'' : M ⟶ M'} {G G' G'' : N ⟶ N'} {H H' H'' : P ⟶ P'}
  {e : ProductComparison E E' F G H} {e' : ProductComparison E E' F' G' H'}
  {e'' : ProductComparison E E' F'' G'' H''}

/-- Through given comparisons of the source and of the target, two 3-morphisms have at most
one product. -/
theorem eq_of_isProductTransformation {α : F ⟶ F'} {β : G ⟶ G'} {γ γ' : H ⟶ H'}
    (h : IsProductTransformation E E' e e' α β γ)
    (h' : IsProductTransformation E E' e e' α β γ') : γ = γ' :=
  E.hom_ext fun m n => by rw [← cancel_mono (e' m n).hom, h.2.2 m n, h'.2.2 m n]

/-- Products of 3-morphisms compose: the composite of a product of `α` and `β` with a
product of `α'` and `β'` is a product of `α ≫ α'` and `β ≫ β'`, through the comparisons of
the first source and of the last target. -/
theorem isProductTransformation_comp {α : F ⟶ F'} {β : G ⟶ G'} {γ : H ⟶ H'} {α' : F' ⟶ F''}
    {β' : G' ⟶ G''} {γ' : H' ⟶ H''} (h : IsProductTransformation E E' e e' α β γ)
    (h' : IsProductTransformation E E' e' e'' α' β' γ') :
    IsProductTransformation E E' e e'' (α ≫ α') (β ≫ β') (γ ≫ γ') := by
  refine ⟨h.1, h'.2.1, fun m n => ?_⟩
  change (γ.1.app _ ≫ γ'.1.app _) ≫ _ =
    _ ≫ (E'.functor.map (α.1.app m ≫ α'.1.app m)).app _ ≫
      (E'.functor.obj _).map (β.1.app n ≫ β'.1.app n)
  rw [Category.assoc, h'.2.2 m n, ← Category.assoc, h.2.2 m n, Category.assoc,
    ← curry_map_comp E'.functor (α.1.app m) (α'.1.app m) (β.1.app n) (β'.1.app n)]

/-- The natural transformation with the components `α m ⊠ β n` at the objects `m ⊠ n`,
through comparisons `e` and `e'` that are natural in `m` and `n`. -/
private theorem exists_natTrans_app_product (he : IsProductVia E E' F G H e)
    (he' : IsProductVia E E' F' G' H' e') (α : F ⟶ F') (β : G ⟶ G') :
    ∃ γ : H.toFunctor ⟶ H'.toFunctor, ∀ (m : M.carrier) (n : N.carrier),
      γ.app ((E.functor.obj m).obj n) ≫ (e' m n).hom =
        (e m n).hom ≫ (E'.functor.map (α.1.app m)).app (G.toFunctor.obj n) ≫
          (E'.functor.obj (F'.toFunctor.obj m)).map (β.1.app n) := by
  obtain ⟨γ, hγ⟩ := E.isDeligneTensorProduct.exists_natTrans_app P'.isFiniteAbelian.abelian
    H.isRightExactLinear H'.isRightExactLinear
    (fun m n => (e m n).hom ≫
      ((E'.functor.map (α.1.app m)).app (G.toFunctor.obj n) ≫
        (E'.functor.obj (F'.toFunctor.obj m)).map (β.1.app n)) ≫ (e' m n).inv) (by
      intro m m' n n' f g
      have h₁ := he.1 f g
      have h₂ := he'.1 f g
      have h₃ := curry_map_square E'.functor (α.1.naturality f) (β.1.naturality g)
      rw [← cancel_mono (e' m' n').hom]
      simp only [Category.assoc]
      rw [h₂, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc, reassoc_of% h₁]
      simp only [Category.assoc] at h₃
      rw [h₃])
  exact ⟨γ, fun m n => by rw [hγ m n]; simp⟩

/-- Through comparisons `e` presenting `H` as a product of `F` and `G` and `e'` presenting
`H'` as a product of `F'` and `G'`, every two 3-morphisms `α : F ⟶ F'` and `β : G ⟶ G'`
have a product `H ⟶ H'`. The natural transformation with the components `α m ⊠ β n` at the
objects `m ⊠ n` exists by the universal property of the Deligne tensor product; it commutes
with the lineators of both actions because it does so at the objects
`(a₁ ⊠ a₂) ⊙ (m ⊠ n)`, where `α` and `β` commute with the lineators. -/
theorem exists_isProductTransformation (he : IsProductVia E E' F G H e)
    (he' : IsProductVia E E' F' G' H' e') (α : F ⟶ F') (β : G ⟶ G') :
    ∃ γ : H ⟶ H', IsProductTransformation E E' e e' α β γ := by
  obtain ⟨γ, hγ⟩ := exists_natTrans_app_product he he' α β
  have hleft := δₗ_comp_actionHomRight_eq_of_generators
    (T := Functor.curry.obj TA.functor) TA.isDeligneTensorProduct E.isDeligneTensorProduct
    P'.isFiniteAbelian.abelian P.leftAction_bilinear P'.leftAction_bilinear
    H.isRightExactLinear H'.isRightExactLinear γ (by
      intro a₁ a₂ m n
      change δₗ H.toFunctor (TA.functor.obj (a₁, a₂)) ((E.functor.obj m).obj n) ≫
          (TA.functor.obj (a₁, a₂) ⊴ₗ γ.app ((E.functor.obj m).obj n)) =
        γ.app (TA.functor.obj (a₁, a₂) ⊙ₗ (E.functor.obj m).obj n) ≫
          δₗ H'.toFunctor (TA.functor.obj (a₁, a₂)) ((E.functor.obj m).obj n)
      have h₁ := he.2.1 a₁ a₂ m n
      have h₂ := he'.2.1 a₁ a₂ m n
      have hnat := γ.naturality (E.leftIso a₁ a₂ m n).hom
      have hsq := curry_map_square E'.functor (α.2.1 a₁ m) (β.2.1 a₂ n)
      have h₀ := E'.leftIso_naturality (𝟙 a₁) (𝟙 a₂) (α.1.app m) (β.1.app n)
      rw [show TA.functor.map (Prod.mkHom (𝟙 a₁) (𝟙 a₂)) = 𝟙 (TA.functor.obj (a₁, a₂)) from
        TA.functor.map_id (a₁, a₂), MonoidalLeftAction.id_actionHom,
        MonoidalLeftAction.id_actionHom, MonoidalLeftAction.id_actionHom] at h₀
      simp only [Category.assoc] at hsq
      rw [← cancel_epi (H.toFunctor.map (E.leftIso a₁ a₂ m n).hom),
        ← cancel_mono (TA.functor.obj (a₁, a₂) ⊴ₗ (e' m n).hom), ← Category.assoc _ (γ.app _),
        hnat]
      simp only [Category.assoc]
      rw [h₂, reassoc_of% (hγ (a₁ ⊙ₗ m) (a₂ ⊙ₗ n)), ← MonoidalLeftAction.actionHomRight_comp,
        hγ m n, MonoidalLeftAction.actionHomRight_comp, reassoc_of% h₁, ← h₀,
        reassoc_of% hsq])
  have hright := δᵣ_comp_actionHomLeft_eq_of_generators
    (T := Functor.curry.obj TB.functor) TB.isDeligneTensorProduct E.isDeligneTensorProduct
    P'.isFiniteAbelian.abelian P.rightAction_bilinear P'.rightAction_bilinear
    H.isRightExactLinear H'.isRightExactLinear γ (by
      intro m n b₁ b₂
      change δᵣ H.toFunctor ((E.functor.obj m).obj n) (TB.functor.obj (b₁, b₂)) ≫
          (γ.app ((E.functor.obj m).obj n) ⊵ᵣ TB.functor.obj (b₁, b₂)) =
        γ.app ((E.functor.obj m).obj n ⊙ᵣ TB.functor.obj (b₁, b₂)) ≫
          δᵣ H'.toFunctor ((E.functor.obj m).obj n) (TB.functor.obj (b₁, b₂))
      have h₁ := he.2.2 m n b₁ b₂
      have h₂ := he'.2.2 m n b₁ b₂
      have hnat := γ.naturality (E.rightIso m n b₁ b₂).hom
      have hsq := curry_map_square E'.functor (α.2.2 m b₁) (β.2.2 n b₂)
      have h₀ := E'.rightIso_naturality (α.1.app m) (β.1.app n) (𝟙 b₁) (𝟙 b₂)
      rw [show TB.functor.map (Prod.mkHom (𝟙 b₁) (𝟙 b₂)) = 𝟙 (TB.functor.obj (b₁, b₂)) from
        TB.functor.map_id (b₁, b₂), MonoidalRightAction.actionHom_id,
        MonoidalRightAction.actionHom_id, MonoidalRightAction.actionHom_id] at h₀
      simp only [Category.assoc] at hsq
      rw [← cancel_epi (H.toFunctor.map (E.rightIso m n b₁ b₂).hom),
        ← cancel_mono ((e' m n).hom ⊵ᵣ TB.functor.obj (b₁, b₂)), ← Category.assoc _ (γ.app _),
        hnat]
      simp only [Category.assoc]
      rw [h₂, reassoc_of% (hγ (m ⊙ᵣ b₁) (n ⊙ᵣ b₂)), ← MonoidalRightAction.comp_actionHomLeft,
        hγ m n, MonoidalRightAction.comp_actionHomLeft, reassoc_of% h₁, ← h₀,
        reassoc_of% hsq])
  exact ⟨⟨γ, hleft, hright⟩, he, he', hγ⟩

/-- A product of two invertible 3-morphisms is invertible. -/
theorem isIso_of_isProductTransformation {α : F ⟶ F'} {β : G ⟶ G'} {γ : H ⟶ H'}
    (h : IsProductTransformation E E' e e' α β γ) [IsIso α] [IsIso β] : IsIso γ := by
  obtain ⟨δ, hδ⟩ := exists_isProductTransformation h.2.1 h.1 (inv α) (inv β)
  have h₁ := isProductTransformation_comp h hδ
  have h₂ := isProductTransformation_comp hδ h
  rw [IsIso.hom_inv_id, IsIso.hom_inv_id] at h₁
  rw [IsIso.inv_hom_id, IsIso.inv_hom_id] at h₂
  exact ⟨δ, eq_of_isProductTransformation h₁ ⟨h.1, h.1, fun m n => by simp⟩,
    eq_of_isProductTransformation h₂ ⟨h.2.1, h.2.1, fun m n => by simp⟩⟩

/-- A product of two 3-morphisms with generalised inverses has a generalised inverse: if
`α ≫ α' ≫ α = α` and `β ≫ β' ≫ β = β`, and `γ` is a product of `α` and `β`, then
`γ ≫ γ' ≫ γ = γ` for a product `γ'` of `α'` and `β'`. -/
theorem exists_comp_comp_eq_of_isProductTransformation {α : F ⟶ F'} {β : G ⟶ G'}
    {γ : H ⟶ H'} (h : IsProductTransformation E E' e e' α β γ) {α' : F' ⟶ F} {β' : G' ⟶ G}
    (hα : α ≫ α' ≫ α = α) (hβ : β ≫ β' ≫ β = β) :
    ∃ γ' : H' ⟶ H, IsProductTransformation E E' e' e α' β' γ' ∧ γ ≫ γ' ≫ γ = γ := by
  obtain ⟨γ', hγ'⟩ := exists_isProductTransformation h.2.1 h.1 α' β'
  refine ⟨γ', hγ', eq_of_isProductTransformation ?_ h⟩
  have h₁ := isProductTransformation_comp h (isProductTransformation_comp hγ' h)
  rwa [hα, hβ] at h₁

end SubThreeCat

end TensorCat
