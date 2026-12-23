import Canon.LanglandsSatake.ExternalProduct
import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExteriorProduct.TensorPullback
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.InverseImage.PullbackComposition

/-!
# Inverse images of external products, naturally

The inverse image of a tensor product over the functions is that of the inverse images, naturally
in both modules. So the inverse image of `M ⊠ N` by a map is the tensor product of those of `M` and
`N` by its components, and `f^* M ⊠ N` is `(f × 1)^* (M ⊠ N)`, naturally in both.

## Main definitions

* `LanglandsSatake.tensorModulesPullbackIso`: `g^* (M ⊗ N) ≅ g^* M ⊗ g^* N`.
* `LanglandsSatake.externalProductPullbackIso`: `g^* (M ⊠ N)`, for pairs of modules.
* `LanglandsSatake.externalProductBaseExchange`: `f^* M ⊠ N ≅ (f × 1)^* (M ⊠ N)`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry HomologicalComplex ClassicalLanglands

namespace SatakePackage.CategoryTheory.Functor

open _root_.CategoryTheory.Functor

variable {A A' B C D' : Type*} [Category* A] [Category* A'] [Category* B] [Category* C]
  [Category* D']

/-- An isomorphism of functors of pairs with a functor on the first argument, curried. -/
def curryExchangeFstIso (F : A ⥤ A') (G : A' × B ⥤ D') (H : A × B ⥤ C) (e : C ⥤ D')
    (κ : F.prod (𝟭 B) ⋙ G ≅ H ⋙ e) :
    F ⋙ curry.obj G ≅ curry.obj H ⋙ (whiskeringRight B C D').obj e :=
  NatIso.ofComponents
    (fun M => NatIso.ofComponents (fun N => κ.app (M, N)) fun {N N'} g => by
      simpa using κ.hom.naturality ((𝟙 M, g) : (M, N) ⟶ (M, N')))
    fun {M M'} a => by
      ext N
      simpa using κ.hom.naturality ((a, 𝟙 N) : (M, N) ⟶ (M', N))

/-- Components natural in pairs of maps give an isomorphism with a functor of pairs. -/
def compIsoOfComponents {E E' : Type*} [Category* E] [Category* E'] (T : E × E ⥤ E)
    (T' : E' × E' ⥤ E') (G : E ⥤ E') (e : ∀ M N, G.obj (T.obj (M, N)) ≅ T'.obj (G.obj M, G.obj N))
    (he : ∀ {M M' N N'} (α : M ⟶ M') (β : N ⟶ N'),
      G.map (T.map (X := (M, N)) (Y := (M', N')) (α, β)) ≫ (e M' N').hom =
        (e M N).hom ≫ T'.map (X := (G.obj M, G.obj N)) (Y := (G.obj M', G.obj N'))
          (G.map α, G.map β)) :
    T ⋙ G ≅ G.prod G ⋙ T' :=
  NatIso.ofComponents (fun P => e P.1 P.2) fun a => he a.1 a.2

/-- A functor of pairs followed by a functor with which the product commutes, the composites of
the factors with it replaced. -/
def prodCompExchangeIso {E E' : Type*} [Category* E] [Category* E'] {F : A ⥤ E} {G : B ⥤ E}
    {T : E × E ⥤ E} {e : E ⥤ E'} {T' : E' × E' ⥤ E'} {F' : A ⥤ E'} {G' : B ⥤ E'}
    (κ : T ⋙ e ≅ e.prod e ⋙ T') (α : F ⋙ e ≅ F') (β : G ⋙ e ≅ G') :
    (F.prod G ⋙ T) ⋙ e ≅ F'.prod G' ⋙ T' :=
  Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ κ ≪≫ (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (NatIso.prod α β) T'

/-- An isomorphism onto a functor of pairs, continued by isomorphisms of its two factors, the first
one with a composite. -/
def prodBaseChangeIso {P' : A × B ⥤ D'} {E₁ E₂ : Type*} [Category* E₁] [Category* E₂]
    {F₁ : A ⥤ E₁} {F₂ : B ⥤ E₂} {T : E₁ × E₂ ⥤ D'} {F : A ⥤ A'} {P : A' ⥤ E₁} {Q : B ⥤ E₂}
    (κ : P' ≅ F₁.prod F₂ ⋙ T) (α : F₁ ≅ F ⋙ P) (β : F₂ ≅ Q) :
    P' ≅ F.prod (𝟭 B) ⋙ P.prod Q ⋙ T :=
  κ ≪≫ isoWhiskerRight (NatIso.prod α β) T

end SatakePackage.CategoryTheory.Functor

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k : Type u} [Field k] {W X Y Z : Over (Spec (CommRingCat.of k))}

section Map

variable {M M' N N' : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- A tensor product of modules made from one of complexes, on maps. -/
theorem heq_single_prod_comp_map
    {E : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ ×
      CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ ⥤
      CochainComplex (SheafOfModules.{u} (biOperatorSheaf X)) ℤ}
    {S : SheafOfModules.{u} (biOperatorSheaf X) ⥤ SheafOfModules.{u} (differentialOperatorSheaf X)}
    {T : SheafOfModules.{u} (differentialOperatorSheaf X) ×
        SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hT : T = (single _ (ComplexShape.up ℤ) 0).prod (single _ (ComplexShape.up ℤ) 0) ⋙ E ⋙
      HomologicalComplex.eval _ (ComplexShape.up ℤ) 0 ⋙ S) (α : M ⟶ M') (β : N ⟶ N') :
    T.map (X := (M, N)) (Y := (M', N')) (α, β) ≍
      S.map ((E.map (show singlePair M N ⟶ singlePair M' N' from
        ((single _ (ComplexShape.up ℤ) 0).map α, (single _ (ComplexShape.up ℤ) 0).map β))).f
            0) := by
  subst hT
  rfl

/-- A map of tensor products over the functions, as the image of a pair of maps. -/
theorem heq_tensorModules_map (α : M ⟶ M') (β : N ⟶ N') :
    (tensorModules X).map (X := (M, N)) (Y := (M', N')) (α, β) ≍ tensorOverFunctionsMap α β :=
  heq_single_prod_comp_map tensorModules_eq α β

/-- The images under a functor of maps which agree, their objects written differently, agree. -/
theorem heq_map_of_eq {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {x y x' y' : C}
    {f : x ⟶ y} {f' : x' ⟶ y'} (hx : x = x') (hy : y = y') (h : f ≍ f') :
    F.map f ≍ F.map f' := by
  subst hx hy h
  rfl

/-- A natural square stays one when its objects are written differently. -/
theorem map_comp_eq_of_heq {C D : Type*} [Category C] [Category D] (G : C ⥤ D) {x y : C}
    (x₁ y₁ : C) {a b : D} (a₁ b₁ : D) (hx : x = x₁) (hy : y = y₁) (ha : a = a₁) (hb : b = b₁)
    {f : x ⟶ y} {f₁ : x₁ ⟶ y₁} (hf : f ≍ f₁) {g : a ⟶ b} {g₁ : a₁ ⟶ b₁} (hg : g ≍ g₁)
    {e : G.obj x ≅ a} {e' : G.obj y ≅ b} {e₁ : G.obj x₁ ≅ a₁} {e₁' : G.obj y₁ ≅ b₁}
    (he : e ≍ e₁) (he' : e' ≍ e₁') (h : G.map f₁ ≫ e₁'.hom = e₁.hom ≫ g₁) :
    G.map f ≫ e'.hom = e.hom ≫ g := by
  subst hx hy ha hb hf hg he he'
  exact h

end Map

variable [CharZero k] [Smooth W.hom] [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom]

/-- **The inverse image of a tensor product, naturally in both modules.** -/
def tensorModulesPullbackIso (g : Z ⟶ X) :
    tensorModules X ⋙ modulePullback g ≅
      (modulePullback g).prod (modulePullback g) ⋙ tensorModules Z :=
  CategoryTheory.Functor.compIsoOfComponents (E := SheafOfModules.{u} (differentialOperatorSheaf X))
    (E' := SheafOfModules.{u} (differentialOperatorSheaf Z)) (tensorModules X) (tensorModules Z)
    (transferBimodule g).sheafTensorOnSheaves
    (fun M N => (exists_tensorPullbackIso g M N).choose) fun {M M' N N'} α β =>
      map_comp_eq_of_heq _ (tensorOverFunctions M N) (tensorOverFunctions M' N')
        (tensorOverFunctions (transferPullback g M) (transferPullback g N))
        (tensorOverFunctions (transferPullback g M') (transferPullback g N'))
        rfl rfl rfl rfl
        (heq_tensorModules_map α β)
        (by
          refine HEq.trans ?_ (heq_tensorModules_map (M := transferPullback g M)
            (N := transferPullback g N)
            (M' := (transferBimodule g).sheafTensorOnSheaves.obj M')
            (N' := (transferBimodule g).sheafTensorOnSheaves.obj N')
            ((transferBimodule g).sheafTensorOnSheaves.map α)
            ((transferBimodule g).sheafTensorOnSheaves.map β))
          refine heq_map_of_eq (tensorModules Z) rfl rfl ?_
          exact HEq.rfl)
        HEq.rfl HEq.rfl
        (tensorPullbackIso_naturality g (exists_tensorPullbackIso g M N).choose_spec
          (exists_tensorPullbackIso g M' N').choose_spec α β)

variable [Smooth (X ⨯ Y).hom]

/-- **The inverse image of an external product** is the tensor product of the inverse images of the
factors by the components, naturally. -/
def externalProductPullbackIso (g : W ⟶ X ⨯ Y) :
    ((modulePullback (prod.fst : X ⨯ Y ⟶ X)).prod (modulePullback (prod.snd : X ⨯ Y ⟶ Y)) ⋙
        tensorModules (X ⨯ Y)) ⋙ modulePullback g ≅
      (modulePullback (g ≫ prod.fst)).prod (modulePullback (g ≫ prod.snd)) ⋙ tensorModules W :=
  CategoryTheory.Functor.prodCompExchangeIso (tensorModulesPullbackIso g) (transferPullbackCompIso g
      prod.fst)
    (transferPullbackCompIso g prod.snd)

variable {T : Over (Spec (CommRingCat.of k))} [Smooth T.hom] [Smooth (T ⨯ Y).hom]

/-- The exchange on pairs of modules. -/
def externalProductBaseIso (f : T ⟶ X) :
    ((modulePullback (prod.fst : X ⨯ Y ⟶ X)).prod (modulePullback (prod.snd : X ⨯ Y ⟶ Y)) ⋙
        tensorModules (X ⨯ Y)) ⋙ modulePullback (prod.map f (𝟙 Y)) ≅
      (modulePullback f).prod (𝟭 (SheafOfModules.{u} (differentialOperatorSheaf Y))) ⋙
        (modulePullback (prod.fst : T ⨯ Y ⟶ T)).prod (modulePullback (prod.snd : T ⨯ Y ⟶ Y)) ⋙
          tensorModules (T ⨯ Y) :=
  CategoryTheory.Functor.prodBaseChangeIso (externalProductPullbackIso (prod.map f (𝟙 Y)))
    (transferPullbackCongr (prod.map_fst f (𝟙 Y)) ≪≫ (transferPullbackCompIso prod.fst f).symm)
    (transferPullbackCongr ((prod.map_snd f (𝟙 Y)).trans (Category.comp_id _)))

/-- **External products commute with inverse images** of the first factor, naturally in both
modules. -/
def externalProductBaseExchange (f : T ⟶ X) :
    modulePullback f ⋙ externalProduct T Y ≅
      externalProduct X Y ⋙
        (Functor.whiskeringRight _ _ _).obj (modulePullback (prod.map f (𝟙 Y))) :=
  CategoryTheory.Functor.curryExchangeFstIso (modulePullback f) _ _ (modulePullback
      (prod.map f (𝟙 Y)))
    (externalProductBaseIso f).symm

end SatakePackage.LanglandsSatake

end
