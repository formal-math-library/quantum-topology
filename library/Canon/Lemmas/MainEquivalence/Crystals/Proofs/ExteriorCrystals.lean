import Canon.Lemmas.MainEquivalence.Crystals.ExteriorSections
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.AffineComplexes

/-!
# Exterior products of crystals on affine schemes

The exterior product of crystals on two affine schemes is the tensor product of their inverse images
on the product. If the second crystal is a module over the differential operators, then the
cohomology of the exterior product is the exterior product with the cohomology of the first crystal.

## Main definition

* `SatakeTheory.CoarseFunctor.Joint.exteriorCrystals`: exterior products of crystals.

## Main result

* `SatakeTheory.CoarseFunctor.Joint.isExteriorProduct_crystals`: their cohomology.
-/

noncomputable section

universe w u

open CategoryTheory Opposite SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack DerivedGeometry.SmoothCrystals Limits TensorProduct
open ClassicalLanglands (pullbackSections pullAlgebra pullAlgebra_isScalarTower)
open DerivedCategory (singleFunctor homologyFunctor)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open LanglandsSpectral (colourPullback sheafColours sheafTensor toSheafColours
  isSymmetricMonoidalFunctor_pullback)

namespace SatakeTheory.CoarseFunctor.Joint

open SmoothCrystalsLight (openPoint)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory sectionsAlgebra

section Functors

variable {𝒜 ℬ 𝒞 𝒜' ℬ' 𝒞' 𝒟 ℰ : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞] [Category* 𝒜']
  [Category* ℬ'] [Category* 𝒞'] [Category* 𝒟] [Category* ℰ]

/-- A monoidal functor applied to the tensor products of the values of two functors. -/
def tensorValuesIso [MonoidalCategory 𝒞] [MonoidalCategory 𝒟] (P : 𝒞 ⥤ 𝒟) [P.Monoidal]
    {F : 𝒜 ⥤ 𝒞} {G : ℬ ⥤ 𝒞} {F' : 𝒜 ⥤ 𝒟} {G' : ℬ ⥤ 𝒟} (i : F ⋙ P ≅ F') (j : G ⋙ P ≅ G') :
    (F.prod G ⋙ MonoidalCategory.tensor 𝒞) ⋙ P ≅ F'.prod G' ⋙ MonoidalCategory.tensor 𝒟 :=
  Functor.isoWhiskerLeft (F.prod G) (Functor.Monoidal.μNatIso P).symm ≪≫
    Functor.isoWhiskerRight (NatIso.prod i j) (MonoidalCategory.tensor 𝒟)

/-- The inverse of an equivalence after two squares. -/
def squareInvIso {A : 𝒜 ⥤ ℬ} {t : ℬ ⥤ ℬ'} {B : 𝒜 ⥤ ℬ'} {P : ℬ ⥤ 𝒞} {t' : 𝒞 ⥤ 𝒞'}
    [t'.IsEquivalence] {P' : ℬ' ⥤ 𝒞'} (i : A ⋙ t ≅ B) (j : P ⋙ t' ≅ t ⋙ P') :
    A ⋙ P ≅ B ⋙ P' ⋙ t'.inv :=
  Functor.isoWhiskerLeft (A ⋙ P) t'.asEquivalence.unitIso ≪≫
    Functor.isoWhiskerLeft A (Functor.isoWhiskerRight j t'.inv) ≪≫
      Functor.isoWhiskerRight i (P' ⋙ t'.inv)

/-- The inverse of an equivalence that factors through another one. -/
def invFactorIso {F : 𝒜 ⥤ 𝒞} [F.IsEquivalence] {G : 𝒜 ⥤ ℬ} {L : ℬ ⥤ 𝒞} [L.IsEquivalence]
    (i : F ≅ G ⋙ L) : F.inv ⋙ G ≅ L.inv :=
  Functor.isoWhiskerLeft (F.inv ⋙ G) L.asEquivalence.unitIso ≪≫
    Functor.isoWhiskerLeft F.inv (Functor.isoWhiskerRight i.symm L.inv) ≪≫
      Functor.isoWhiskerRight F.asEquivalence.counitIso L.inv

/-- Composites with a section of a functor. -/
def sectionCompIso {M : 𝒜 ⥤ ℬ} {T : ℬ ⥤ 𝒞} {O : 𝒞 ⥤ ℬ} {s : 𝒞 ⥤ 𝒞'} {s' : ℬ ⥤ ℬ'} {Ω : 𝒞' ⥤ ℬ'}
    {P : ℬ' ⥤ 𝒟} {L : 𝒟 ⥤ ℰ} {E : 𝒞' ⥤ ℰ} {t : 𝒜 ⥤ 𝒟} (e : E ≅ Ω ⋙ P ⋙ L) (w : s ⋙ Ω ≅ O ⋙ s')
    (a : T ⋙ O ≅ 𝟭 _) (i : M ⋙ s' ⋙ P ≅ t) : (M ⋙ T) ⋙ s ⋙ E ≅ t ⋙ L :=
  Functor.isoWhiskerLeft ((M ⋙ T) ⋙ s) e ≪≫
    Functor.isoWhiskerLeft (M ⋙ T) (Functor.isoWhiskerRight w (P ⋙ L)) ≪≫
      Functor.isoWhiskerLeft M (Functor.isoWhiskerRight a (s' ⋙ P ⋙ L)) ≪≫
        Functor.isoWhiskerRight i L

/-- Composites of products. -/
theorem prod_comp_eq (F : 𝒜 ⥤ ℬ) (t : ℬ ⥤ 𝒞) (G : 𝒜' ⥤ ℬ') (s : ℬ' ⥤ 𝒞') (V : 𝒞 × 𝒞' ⥤ 𝒟) :
    (F ⋙ t).prod (G ⋙ s) ⋙ V = F.prod G ⋙ t.prod s ⋙ V :=
  rfl

/-- Products of composites. -/
def prodChainIso {F : 𝒜 ⥤ ℬ} {E : ℬ ⥤ 𝒜} {N : 𝒜' ⥤ ℬ'} {s : ℬ' ⥤ 𝒞'} {E' : 𝒞' ⥤ 𝒞} {P : 𝒜' ⥤ 𝒞}
    (i : F ⋙ E ≅ 𝟭 _) (j : N ⋙ s ⋙ E' ≅ P) (V : 𝒜 × 𝒞 ⥤ 𝒟) :
    F.prod N ⋙ (𝟭 _).prod s ⋙ E.prod E' ⋙ V ≅ (𝟭 _).prod P ⋙ V :=
  Functor.isoWhiskerRight (show (F ⋙ E).prod (N ⋙ s ⋙ E') ≅ _ from NatIso.prod i j) V

end Functors

variable {k : Type u} [Field k] {R S D : Type u} [CommRing R] [CommRing S] [CommRing D]
  [Algebra k R] [Algebra k S] [Algebra k D]

section Sheaves

variable [CharZero k] {V W Y Z : Prestack k}

/-- Inverse images of external products. -/
def externalSheafPullIso (v : V ⟶ W) (φ : W ⟶ Y) (ψ : W ⟶ Z) :
    externalSheaf φ ψ ⋙ colourPullback v ≅ externalSheaf (v ≫ φ) (v ≫ ψ) :=
  tensorValuesIso (colourPullback v)
    (Operators.colourMapComp (isSymmetricMonoidalFunctor_pullback φ)
      (isSymmetricMonoidalFunctor_pullback v) (isSymmetricMonoidalFunctor_pullback (v ≫ φ))
        (pullback_comp v φ).symm)
    (Operators.colourMapComp (isSymmetricMonoidalFunctor_pullback ψ)
      (isSymmetricMonoidalFunctor_pullback v) (isSymmetricMonoidalFunctor_pullback (v ≫ ψ))
        (pullback_comp v ψ).symm)

instance isEquivalence_sheafColours (Y : Prestack k) : (toSheafColours Y).IsEquivalence :=
  have := quasicategory_qcoh Y
  Operators.isEquivalence_underlyingToColours (sheafTensor Y)

/-- **Exterior products of crystals**: the tensor products of the inverse images. -/
def exteriorCrystals (φ : R →ₐ[k] D) (ψ : S →ₐ[k] D) :
    AlgSheaves (deRhamSpec k) R × AlgSheaves (deRhamSpec k) S ⥤ AlgSheaves (deRhamSpec k) D :=
  (toSheafColours _).prod (toSheafColours _) ⋙
    externalSheaf ((deRhamSpec k).map (CommAlgCat.ofHom φ).op)
      ((deRhamSpec k).map (CommAlgCat.ofHom ψ).op) ⋙ (toSheafColours _).inv

/-- Inverse images of functors with values in external products. -/
theorem nonempty_sheafPullback_iso {𝒜 : Type*} [Category* 𝒜] {f : W ⟶ Y} {g : W ⟶ Z} {v : V ⟶ W}
    {f' : V ⟶ Y} {g' : V ⟶ Z} {A : 𝒜 ⥤ hoFunctor.obj (QCoh W : SSet.{u + 1})}
    {B : 𝒜 ⥤ sheafColours Y × sheafColours Z} (i : A ⋙ toSheafColours W ≅ B ⋙ externalSheaf f g)
    (hf : v ≫ f = f') (hg : v ≫ g = g') : Nonempty (A ⋙ sheafPullback v ≅
      B ⋙ externalSheaf f' g' ⋙ (toSheafColours V).inv) := by
  subst hf hg
  exact ⟨squareInvIso i (toSheafColoursIso v) ≪≫
    Functor.isoWhiskerLeft B (Functor.isoWhiskerRight (externalSheafPullIso v f g) _)⟩

end Sheaves

section Points

variable {X Y Z : Over (Spec (CommRingCat.of k))}

/-- Functions on a product of affine schemes with given functions on the factors. -/
theorem exists_productFunctions {p : Z ⟶ X} {q : Z ⟶ Y}
    (H : IsPullback p.left q.left X.hom Y.hom) {U : X.left.Opens} {V : Y.left.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (g : Γ(X.left, U) ≃ₐ[k] R)
    (g' : Γ(Y.left, V) ≃ₐ[k] S) {φ : R →ₐ[k] D} {ψ : S →ₐ[k] D}
    (h : Function.Bijective (Algebra.TensorProduct.productMap φ ψ)) :
    ∃ e : Γ(Z.left, p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V) ≃ₐ[k] D,
      (∀ a, e (pullbackSections p inf_le_left a) = φ (g a)) ∧
        ∀ b, e (pullbackSections q inf_le_right b) = ψ (g' b) := by
  let := pullAlgebra p (inf_le_left : p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V ≤ _)
  let := pullAlgebra q (inf_le_right : p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V ≤ _)
  have := pullAlgebra_isScalarTower p (inf_le_left : p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V ≤ _)
  have := pullAlgebra_isScalarTower q (inf_le_right : p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V ≤ _)
  have := LanglandsSatake.isPushout_prod_sections H hU hV
  let e₀ := Algebra.IsPushout.equiv k Γ(X.left, U) Γ(Y.left, V)
    Γ(Z.left, p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V)
  have he (a : Γ(X.left, U)) (b : Γ(Y.left, V)) : e₀ (a ⊗ₜ b) =
      pullbackSections p inf_le_left a * pullbackSections q inf_le_right b :=
    Algebra.IsPushout.equiv_tmul k Γ(X.left, U) Γ(Y.left, V) _ a b
  let e₁ := (Algebra.TensorProduct.congr g g').trans (AlgEquiv.ofBijective _ h)
  have he₁ (a : Γ(X.left, U)) (b : Γ(Y.left, V)) : e₁ (a ⊗ₜ b) = φ (g a) * ψ (g' b) := rfl
  refine ⟨(e₀.restrictScalars k).symm.trans e₁, fun a => ?_, fun b => ?_⟩
  · have h₁ := he a 1
    rw [map_one, mul_one] at h₁
    rw [← h₁]
    refine (congrArg e₁ (e₀.symm_apply_apply _)).trans ((he₁ a 1).trans ?_)
    rw [map_one, map_one, mul_one]
  · have h₁ := he 1 b
    rw [map_one, one_mul] at h₁
    rw [← h₁]
    refine (congrArg e₁ (e₀.symm_apply_apply _)).trans ((he₁ 1 b).trans ?_)
    rw [map_one, map_one, one_mul]

/-- The point of an affine open that is given by functions, composed with a map of schemes. -/
theorem algSpec_map_openPoint_comp (p : Z ⟶ X) {U : X.left.Opens} {W : Z.left.Opens}
    (hU : IsAffineOpen U) (hW : IsAffineOpen W) (h : W ≤ p.left ⁻¹ᵁ U) {g : Γ(Z.left, W) →ₐ[k] D}
    {g' : Γ(X.left, U) →ₐ[k] R} {φ : R →ₐ[k] D}
    (hg : ∀ a, g (pullbackSections p h a) = φ (g' a)) :
    ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom g).op ≫ openPoint hW) ≫ p =
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom φ).op ≫
        (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom g').op ≫ openPoint hU := by
  have h₁ : openPoint hW ≫ p = (algSpec (CommRingCat.of k)).map
      (CommAlgCat.ofHom (pullbackSections p h)).op ≫ openPoint hU :=
    Over.OverMorphism.ext (IsAffineOpen.SpecMap_appLE_fromSpec p.left hU hW h).symm
  rw [Category.assoc, h₁, ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, ← op_comp, ← op_comp, ← CommAlgCat.ofHom_comp, ← CommAlgCat.ofHom_comp,
    show g.comp (pullbackSections p h) = φ.comp g' from AlgHom.ext hg]

end Points

/-- The sections of the extensions of modules. -/
theorem hasSameElements_extendSections [CharZero k] {X : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] [X.left.IsSeparated] {U : X.left.Opens} (hU : IsAffineOpen U)
    (g : Γ(X.left, U) ≃ₐ[k] R) :
    HasSameElements g ((changeOperators g ⋙ extendSections hU) ⋙ openSections hU) (𝟭 _) :=
  (HasSameElements.changeOperators (𝟭 _)).of_iso (Functor.isoWhiskerLeft (changeOperators g)
    (asIso (openSectionsAdjunction hU).counit).symm) (Iso.refl _)

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section Pieces

variable {X : Over (Spec (CommRingCat.of k))} [HasDerivedCategory.{w} (DModule X)]
  {U : X.left.Opens} (hU : IsAffineOpen U) [Algebra.Smooth k Γ(X.left, U)]
  {g : Γ(X.left, U) ≃ₐ[k] R} {𝒞 : Type*} [Category* 𝒞] {E : DerivedCategory (DModule X) ⥤ 𝒞}
  {L : DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤ 𝒞}
  (e : E ≅ (openSections hU).mapDerivedCategory ⋙ derivedPullback g.toAlgHom ⋙ L)

include e

/-- The modules of the complexes with given crystals. -/
theorem hasSameElements_inv [E.IsEquivalence] [L.IsEquivalence] (l : ℤ) :
    HasSameElements g (E.inv ⋙ homologyFunctor _ l ⋙ openSections hU)
      (L.inv ⋙ homologyFunctor _ l) := by
  let e' : E ≅ ((openSections hU).mapDerivedCategory ⋙ derivedPullback g.toAlgHom) ⋙ L := e
  exact ((hasSameElements_derivedPullback g l).comp
      (E.inv ⋙ (openSections hU).mapDerivedCategory)).of_iso
    (Functor.isoWhiskerLeft E.inv ((openSections hU).mapDerivedHomologyIso l))
    (Functor.isoWhiskerRight (invFactorIso e') (homologyFunctor _ l))

/-- The crystals of the extensions of modules. -/
theorem nonempty_extendSections_iso [CharZero k] [Smooth X.hom] [X.left.IsSeparated] :
    Nonempty ((changeOperators g ⋙ extendSections hU) ⋙ singleFunctor _ 0 ⋙ E ≅
      singleFunctor _ 0 ⋙ L) := by
  obtain ⟨i⟩ := nonempty_single_derivedPullback_iso g
  exact ⟨sectionCompIso e ((openSections hU).mapDerivedCategorySingleFunctor 0)
    (asIso (openSectionsAdjunction hU).counit) i⟩

end Pieces

section Comparison

variable [CharZero k] [Algebra.Smooth k R] [Algebra.Smooth k S] [Algebra.Smooth k D]

variable (k R S) in
/-- The open of the product of two spectra that belongs to both. -/
abbrev spectraOpen : ((algebraSpec k R).obj ⨯ (algebraSpec k S).obj).left.Opens :=
  (prod.fst : (algebraSpec k R).obj ⨯ (algebraSpec k S).obj ⟶ _).left ⁻¹ᵁ ⊤ ⊓
    (prod.snd : (algebraSpec k R).obj ⨯ (algebraSpec k S).obj ⟶ _).left ⁻¹ᵁ ⊤

variable
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}

omit [∀ (R : Type u) [CommRing R] [Algebra k R],
  HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] in
/-- Crystals of external products on affine schemes. -/
theorem nonempty_exteriorCrystals_iso (hE : KeepsExternalProducts E) {φ : R →ₐ[k] D}
    {ψ : S →ₐ[k] D} {u : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k D)) ⟶
      (algebraSpec k R).obj ⨯ (algebraSpec k S).obj}
    (h₁ : u ≫ prod.fst = (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom φ).op)
    (h₂ : u ≫ prod.snd = (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom ψ).op) :
    Nonempty (smoothExternal (algebraSpec k R) (algebraSpec k S) ⋙ E _ ⋙
        sheafPullback (T := (schemePrestack (smoothProd (algebraSpec k R)
          (algebraSpec k S)).obj).deRham) ((schemeDeRham k).map u) ≅
      (E (algebraSpec k R)).prod (E (algebraSpec k S)) ⋙ exteriorCrystals φ ψ) := by
  obtain ⟨i⟩ := hE.nonempty_iso (algebraSpec k R) (algebraSpec k S)
  have := nonempty_sheafPullback_iso (V := (schemePrestack (algebraSpec k D).obj).deRham)
    (W := (schemePrestack (smoothProd (algebraSpec k R) (algebraSpec k S)).obj).deRham)
    (Y := (schemePrestack (algebraSpec k R).obj).deRham)
    (Z := (schemePrestack (algebraSpec k S).obj).deRham)
    (A := smoothExternal (algebraSpec k R) (algebraSpec k S) ⋙ E _)
    (B := (E (algebraSpec k R) ⋙ toSheafColours _).prod (E (algebraSpec k S) ⋙ toSheafColours _)) i
    (((schemeDeRham k).map_comp u prod.fst).symm.trans (congrArg (schemeDeRham k).map h₁))
    (((schemeDeRham k).map_comp u prod.snd).symm.trans (congrArg (schemeDeRham k).map h₂))
  rwa [prod_comp_eq] at this

/-- The modules of exterior products of crystals. -/
theorem hasSameElements_exterior (hext : KeepsExternalProducts E) (hred : ExtendsReductionPoints E)
    {φ : R →ₐ[k] D} {ψ : S →ₐ[k] D} (hW : IsAffineOpen (spectraOpen k R S))
    [(fromKFlat (smoothProd (algebraSpec k R) (algebraSpec k S)).obj ⋙
      DerivedCategory.Q).IsLocalization ((qcQuasiIso (smoothProd (algebraSpec k R)
        (algebraSpec k S)).obj).inverseImage
          (fromKFlat (smoothProd (algebraSpec k R) (algebraSpec k S)).obj))]
    {g : Γ(((algebraSpec k R).obj ⨯ (algebraSpec k S).obj).left, spectraOpen k R S) ≃ₐ[k] D}
    (hg : ∀ a, g (pullbackSections prod.fst inf_le_left a) = φ (spectrumFunctions k R a))
    (hg' : ∀ a, g (pullbackSections prod.snd inf_le_right a) = ψ (spectrumFunctions k S a))
    {r : ℕ} (c : CoordinateSystem k
      Γ(((algebraSpec k R).obj ⨯ (algebraSpec k S).obj).left, spectraOpen k R S) (Fin r))
    (l : ℤ) : HasSameElements g
      ((smoothExternal (algebraSpec k R) (algebraSpec k S) ⋙ homologyFunctor _ l) ⋙
        openSections (X := (smoothProd (algebraSpec k R) (algebraSpec k S)).obj) hW)
      ((E (algebraSpec k R)).prod (E (algebraSpec k S)) ⋙ exteriorCrystals φ ψ ⋙
        (moduleCrystal k D).inv ⋙ homologyFunctor _ l) := by
  have h₁ := algSpec_map_openPoint_comp (g := g.toAlgHom) (g' := (spectrumFunctions k R).toAlgHom)
    (prod.fst : (algebraSpec k R).obj ⨯ (algebraSpec k S).obj ⟶ _) (isAffineOpen_algebraSpec k R)
    hW inf_le_left hg
  have h₂ := algSpec_map_openPoint_comp (g := g.toAlgHom) (g' := (spectrumFunctions k S).toAlgHom)
    (prod.snd : (algebraSpec k R).obj ⨯ (algebraSpec k S).obj ⟶ _) (isAffineOpen_algebraSpec k S)
    hW inf_le_right hg'
  have := smooth_of_fullSubcategory (smoothProd (algebraSpec k R) (algebraSpec k S))
  have := smooth_functions (k := k) hW
  have h₃ := hred.hasSameElements (X := smoothProd (algebraSpec k R) (algebraSpec k S)) hW c g l
  obtain ⟨i⟩ := nonempty_exteriorCrystals_iso hext
    (h₁.trans ((congrArg (_ ≫ ·) (algSpec_map_openPoint k R)).trans (Category.comp_id _)))
    (h₂.trans ((congrArg (_ ≫ ·) (algSpec_map_openPoint k S)).trans (Category.comp_id _)))
  exact (h₃.comp (smoothExternal (algebraSpec k R) (algebraSpec k S))).of_iso (Iso.refl _)
    (Functor.isoWhiskerRight i ((moduleCrystal k D).inv ⋙ homologyFunctor _ l))

end Comparison

variable [CharZero k] [Algebra.Smooth k R] [Algebra.Smooth k S] [Algebra.Smooth k D] {m n : ℕ}

/-- **The cohomology of exterior products of crystals** with modules over the operators. -/
theorem isExteriorProduct_crystals (c : CoordinateSystem k R (Fin n))
    (e : CoordinateSystem k S (Fin m)) {φ : R →ₐ[k] D} {ψ : S →ₐ[k] D}
    (h : Function.Bijective (Algebra.TensorProduct.productMap φ ψ)) (l : ℤ) :
    IsExteriorProduct φ ψ ((moduleCrystal k R).inv ⋙ homologyFunctor _ l) (𝟭 _)
      ((𝟭 _).prod (singleFunctor _ 0 ⋙ moduleCrystal k S) ⋙ exteriorCrystals φ ψ ⋙
        (moduleCrystal k D).inv ⋙ homologyFunctor _ l) := by
  let i (X : (smoothSeparatedFiniteType k).FullSubcategory) : HasDerivedCategory (DModule X.obj) :=
    HasDerivedCategory.standard _
  obtain ⟨E, hE, hloc, -, -, -, hext, hred⟩ := exists_monoidal_isCrystalComparison k
  have := (hE (algebraSpec k R)).isEquivalence
  have H := LanglandsSatake.isPullback_prod_left (algebraSpec k R).obj (algebraSpec k S).obj
  have hU := isAffineOpen_algebraSpec k R
  have hV := isAffineOpen_algebraSpec k S
  have hW := LanglandsSatake.isAffineOpen_prodOpen H hU hV
  obtain ⟨g, hg, hg'⟩ := exists_productFunctions H hU hV (spectrumFunctions k R)
    (spectrumFunctions k S) h
  obtain ⟨eX⟩ := hred.nonempty_algebraSpec_iso c
  obtain ⟨eY⟩ := hred.nonempty_algebraSpec_iso e
  obtain ⟨cX⟩ := c.nonempty_of_algEquiv (spectrumFunctions k R).symm
  obtain ⟨cY⟩ := e.nonempty_of_algEquiv (spectrumFunctions k S).symm
  have hR : Functor.IsEquivalence (C := DerivedCategory (ModuleCat.{u} (differentialOperators k R)))
      (D := hoFunctor.obj (QCoh (schemePrestack (algebraSpec k R).obj).deRham : SSet.{u + 1}))
      (moduleCrystal k R) := isEquivalence_moduleCrystal k R
  have hS : Functor.IsEquivalence (C := DerivedCategory (ModuleCat.{u} (differentialOperators k S)))
      (D := hoFunctor.obj (QCoh (schemePrestack (algebraSpec k S).obj).deRham : SSet.{u + 1}))
      (moduleCrystal k S) := isEquivalence_moduleCrystal k S
  have h₂ := hasSameElements_inv hU eX l
  have h₄ := hasSameElements_exterior hext hred hW hg hg'
    (LanglandsSatake.prodCoordinates H hU hV cX cY) l
  have : (algebraSpec k S).obj.left.IsSeparated :=
    inferInstanceAs (Spec (CommRingCat.of S)).IsSeparated
  let N : ModuleCat.{u} (differentialOperators k S) ⥤ DModule (algebraSpec k S).obj :=
    changeOperators (spectrumFunctions k S) ⋙ extendSections (X := (algebraSpec k S).obj) hV
  have h₃ := hasSameElements_extendSections (X := (algebraSpec k S).obj) hV (spectrumFunctions k S)
  obtain ⟨j⟩ := nonempty_extendSections_iso (X := (algebraSpec k S).obj) hV eY
  let : HasDerivedCategory (DModule ((algebraSpec k R).obj ⨯ (algebraSpec k S).obj)) :=
    i (smoothProd (algebraSpec k R) (algebraSpec k S))
  have h₁ := (isExteriorProduct_homology (X := (algebraSpec k R).obj) (Y := (algebraSpec k S).obj)
    hU hV hW l).comp (E (algebraSpec k R)).inv N
  refine h₁.of_hasSameElements (fun r => (hg r).symm) (fun r => (hg' r).symm) h₂ h₃ ?_
  exact ((h₄.comp ((𝟭 _).prod (singleFunctor _ 0))).comp ((E (algebraSpec k R)).inv.prod N)).of_iso
    (Iso.refl _) (prodChainIso (E (algebraSpec k R)).asEquivalence.counitIso j
      (exteriorCrystals φ ψ ⋙ (moduleCrystal k D).inv ⋙ homologyFunctor _ l))

end SatakeTheory.CoarseFunctor.Joint

end
