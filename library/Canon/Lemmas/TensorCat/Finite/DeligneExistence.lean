/-
Existence of the Deligne tensor product of finite linear abelian categories.
-/
import Canon.Lemmas.TensorCat.Finite.Morita
import Canon.Lemmas.TensorCat.FiniteModules.Deligne
import Canon.Lemmas.TensorCat.FiniteModules.Semisimple

/-!
# Existence of the Deligne tensor product of finite linear abelian categories

The universal property of a Deligne tensor product `T : M' × N' → P` is invariant under
right exact linear equivalences of the two factors: for equivalences `E₁ : M ⥤ M'` and
`E₂ : N ⥤ N'` the functor `(m, n) ↦ T (E₁ m, E₂ n)` exhibits `P` as a Deligne tensor product
of `M` and `N` (`IsDeligneTensorProduct.precomp_of_isEquivalence`). The reason is that
restriction along `E₁` and `E₂` is an equivalence between the categories of right exact
bilinear functors (`restrictBilinear_isEquivalence`).

A finite linear abelian category is equivalent to the category of finitely generated
modules over a finite-dimensional algebra, and for two such algebras `A` and `B` the modules
over `A ⊗ B` are a Deligne tensor product. Hence any two finite linear abelian categories
have a Deligne tensor product, which is again a finite linear abelian category
(`IsFiniteAbelian.exists_isDeligneTensorProduct`).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

section Restrict

variable {k : Type w} [Field k]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
variable {M' : Type u} [Category.{v} M'] [Preadditive M'] [Linear k M']
variable {N' : Type u} [Category.{v} N'] [Preadditive N'] [Linear k N']
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A right exact bilinear functor restricted along right exact linear functors in its two
variables is right exact bilinear. -/
theorem IsRightExactBilinear.precomp {L : Type u} [Category.{v} L] [Preadditive L]
    [Linear k L] {F : M' ⥤ N' ⥤ L} (hF : IsRightExactBilinear k F) {E₁ : M ⥤ M'}
    (hE₁ : IsRightExactLinear k E₁) {E₂ : N ⥤ N'} (hE₂ : IsRightExactLinear k E₂) :
    IsRightExactBilinear k (E₁ ⋙ F ⋙ (Functor.whiskeringLeft N N' L).obj E₂) :=
  ⟨fun m => hE₂.comp (hF.1 (E₁.obj m)), fun n => hE₁.comp (hF.2 (E₂.obj n))⟩

/-- Restriction of right exact bilinear functors `M' × N' → L` along right exact linear
functors `E₁ : M ⥤ M'` and `E₂ : N ⥤ N'`: the functor `F ↦ F (E₁ –, E₂ –)` between the
categories of right exact bilinear functors. -/
def restrictBilinear (E₁ : M ⥤ M') (hE₁ : IsRightExactLinear k E₁) (E₂ : N ⥤ N')
    (hE₂ : IsRightExactLinear k E₂) (L : Type u) [Category.{v} L] [Preadditive L]
    [Linear k L] :
    (rightExactBilinear k M' N' L).FullSubcategory ⥤
      (rightExactBilinear k M N L).FullSubcategory :=
  (rightExactBilinear k M N L).lift
    ((rightExactBilinear k M' N' L).ι ⋙
      (Functor.whiskeringRight M' (N' ⥤ L) (N ⥤ L)).obj
        ((Functor.whiskeringLeft N N' L).obj E₂) ⋙
      (Functor.whiskeringLeft M M' (N ⥤ L)).obj E₁)
    fun F => F.property.precomp hE₁ hE₂

/-- A functor of two variables is recovered from its restriction along the inverses of two
equivalences by restricting along the equivalences. -/
def restrictInverseIso (e₁ : M ≌ M') (e₂ : N ≌ N') {L : Type u} [Category.{v} L]
    (F : M ⥤ N ⥤ L) :
    e₁.functor ⋙ (e₁.inverse ⋙ F ⋙ (Functor.whiskeringLeft N' N L).obj e₂.inverse) ⋙
      (Functor.whiskeringLeft N N' L).obj e₂.functor ≅ F :=
  NatIso.ofComponents
    (fun m => NatIso.ofComponents
      (fun n => (F.mapIso (e₁.unitIso.symm.app m)).app _ ≪≫
        (F.obj m).mapIso (e₂.unitIso.symm.app n))
      (fun {n n'} g => by
        dsimp
        simp only [Category.assoc, ← Functor.map_comp, NatTrans.naturality_assoc]
        congr 2
        exact e₂.unitIso.inv.naturality g))
    (fun {m m'} f => by
      ext n
      dsimp
      simp only [Category.assoc, NatTrans.naturality]
      rw [← NatTrans.comp_app_assoc, ← NatTrans.comp_app_assoc, ← F.map_comp, ← F.map_comp]
      congr 3
      exact e₁.unitIso.inv.naturality f)

/-- Restriction along right exact linear equivalences in both variables is an equivalence
between the categories of right exact bilinear functors. -/
theorem restrictBilinear_isEquivalence (E₁ : M ⥤ M') [E₁.IsEquivalence]
    (hE₁ : IsRightExactLinear k E₁) (E₂ : N ⥤ N') [E₂.IsEquivalence]
    (hE₂ : IsRightExactLinear k E₂) (L : Type u) [Category.{v} L] [Preadditive L]
    [Linear k L] : (restrictBilinear E₁ hE₁ E₂ hE₂ L).IsEquivalence where
  faithful := Functor.Faithful.of_comp_iso (ObjectProperty.liftCompιIso _ _ _)
  full := Functor.Full.of_comp_faithful_iso (ObjectProperty.liftCompιIso _ _ _)
  essSurj :=
    ⟨fun F => ⟨⟨E₁.inv ⋙ F.obj ⋙ (Functor.whiskeringLeft N' N L).obj E₂.inv,
      F.property.precomp (IsRightExactLinear.inverse E₁.asEquivalence hE₁)
        (IsRightExactLinear.inverse E₂.asEquivalence hE₂)⟩,
      ⟨ObjectProperty.isoMk _ (restrictInverseIso E₁.asEquivalence E₂.asEquivalence F.obj)⟩⟩⟩

/-- Postcomposition with the restriction of `T` along `E₁` and `E₂` is postcomposition with
`T` followed by restriction along `E₁` and `E₂`. -/
def postcompBilinearRestrictIso (T : M' ⥤ N' ⥤ P) (hT : IsRightExactBilinear k T)
    (E₁ : M ⥤ M') (hE₁ : IsRightExactLinear k E₁) (E₂ : N ⥤ N')
    (hE₂ : IsRightExactLinear k E₂) (L : Type u) [Category.{v} L] [Preadditive L]
    [Linear k L] :
    postcompBilinear k L (E₁ ⋙ T ⋙ (Functor.whiskeringLeft N N' P).obj E₂)
        (hT.precomp hE₁ hE₂) ≅
      postcompBilinear k L T hT ⋙ restrictBilinear E₁ hE₁ E₂ hE₂ L :=
  NatIso.ofComponents (fun H => ObjectProperty.isoMk _ (Iso.refl _)) fun {H H'} θ => by
    apply ObjectProperty.hom_ext
    ext m n
    change θ.hom.app ((T.obj (E₁.obj m)).obj (E₂.obj n)) ≫ 𝟙 _ =
      𝟙 _ ≫ θ.hom.app ((T.obj (E₁.obj m)).obj (E₂.obj n))
    rw [Category.comp_id, Category.id_comp]

/-- The Deligne tensor product is invariant under right exact linear equivalences of the
two factors: if `T : M' × N' → P` is universal and `E₁ : M ⥤ M'`, `E₂ : N ⥤ N'` are right
exact linear equivalences, then `(m, n) ↦ T (E₁ m, E₂ n)` is universal. -/
theorem IsDeligneTensorProduct.precomp_of_isEquivalence {T : M' ⥤ N' ⥤ P}
    (h : IsDeligneTensorProduct k T) (E₁ : M ⥤ M') [E₁.IsEquivalence]
    (hE₁ : IsRightExactLinear k E₁) (E₂ : N ⥤ N') [E₂.IsEquivalence]
    (hE₂ : IsRightExactLinear k E₂) :
    IsDeligneTensorProduct k (E₁ ⋙ T ⋙ (Functor.whiskeringLeft N N' P).obj E₂) where
  isRightExactBilinear := h.isRightExactBilinear.precomp hE₁ hE₂
  abelian := h.abelian
  isEquivalence L _ _ _ := by
    have := h.isEquivalence L
    have := restrictBilinear_isEquivalence E₁ hE₁ E₂ hE₂ L
    exact Functor.isEquivalence_of_iso
      (postcompBilinearRestrictIso T h.isRightExactBilinear E₁ hE₁ E₂ hE₂ L).symm

end Restrict

section Existence

open ModuleCat

variable (k : Type w) [Field k]

/-- An additive linear equivalence between linear categories is right exact linear. -/
theorem isRightExactLinear_of_equivalence {A : Type u} [Category.{v} A] [Preadditive A]
    [Linear k A] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] (e : A ≌ B)
    [e.functor.Additive] [e.functor.Linear k] : IsRightExactLinear k e.functor :=
  ⟨inferInstance, inferInstance, ⟨fun _ _ _ => inferInstance⟩⟩

/-- Existence of the Deligne tensor product: two finite linear abelian categories `M` and
`N` over a field `k` have a Deligne tensor product, and it is a finite linear abelian
category. -/
theorem IsFiniteAbelian.exists_isDeligneTensorProduct (M : Type (v + 1)) [Category.{v} M]
    [Preadditive M] [Linear k M] [IsFiniteAbelian k M] (N : Type (v + 1)) [Category.{v} N]
    [Preadditive N] [Linear k N] [IsFiniteAbelian k N] :
    ∃ (P : Type (v + 1)) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear k P)
      (T : M ⥤ N ⥤ P), IsFiniteAbelian k P ∧ IsDeligneTensorProduct k T := by
  obtain ⟨A, _, _, _, e₁, _, _⟩ := IsFiniteAbelian.exists_equivalence_fgModuleCat k M
  obtain ⟨B, _, _, _, e₂, _, _⟩ := IsFiniteAbelian.exists_equivalence_fgModuleCat k N
  have : Module.Finite k (TensorProduct k A B) := Module.Finite.tensorProduct k A B
  exact ⟨FGModuleCat.{v} (TensorProduct k A B), inferInstance, inferInstance, inferInstance,
    e₁.functor ⋙ FiniteModules.tensorFunctor k ⋙
      (Functor.whiskeringLeft N (FGModuleCat.{v} B) _).obj e₂.functor,
    FiniteModules.isFiniteAbelian k (TensorProduct k A B),
    (FiniteModules.isDeligneTensorProduct_tensorFunctor k A B).precomp_of_isEquivalence
      e₁.functor (isRightExactLinear_of_equivalence k e₁) e₂.functor
      (isRightExactLinear_of_equivalence k e₂)⟩

end Existence

end TensorCat
