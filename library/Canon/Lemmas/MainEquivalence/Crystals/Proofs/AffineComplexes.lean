import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartModule
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SchemeModules
import Canon.Lemmas.MainEquivalence.Crystals.SameElements

/-!
# Crystals of complexes of D-modules on affine schemes

Crystals on smooth schemes are complexes of D-modules. On an affine open these are complexes of
modules over the operators of the functions, and so the crystal is the one of these modules. For the
spectrum of an algebra the functors from complexes of D-modules and from complexes of modules are
equivalences.

## Main definition

* `SatakeTheory.CoarseFunctor.Joint.algebraSpec`: the spectrum of a smooth algebra.

## Main results

* `SatakeTheory.ExtendsReductionPoints.hasSameElements`: crystals of complexes on affine opens.
* `SatakeTheory.ExtendsReductionPoints.nonempty_algebraSpec_iso`: crystals of complexes on spectra.
-/

noncomputable section

universe w u

open CategoryTheory Opposite SSet AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.SmoothCrystals
open DerivedCategory (singleFunctor homologyFunctor)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)

namespace SatakeTheory

open SmoothCrystalsLight (openPoint)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory sectionsAlgebra

variable {k : Type u} [Field k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

namespace CoarseFunctor.Joint

section Isomorphism

variable {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [Algebra.Smooth k R]
  (g : R ≃ₐ[k] S)

/-- The derived inverse image along an isomorphism is given by inverse images. -/
theorem nonempty_derivedPullback_iso : letI := g.toAlgHom.toRingHom.toAlgebra
    haveI : IsScalarTower k R S := .of_algebraMap_eq fun c => (g.commutes c).symm
    ∃ (_ : Limits.PreservesFiniteLimits (inverseImage k R S))
      (_ : Limits.PreservesFiniteColimits (inverseImage k R S)),
      Nonempty (derivedPullback g.toAlgHom ≅ (inverseImage k R S).mapDerivedCategory) := by
  let := g.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower k R S := .of_algebraMap_eq fun c => (g.commutes c).symm
  have : Algebra.Smooth R S := .of_equiv { g with commutes' := fun _ => rfl }
  have : Module.Flat R S := inferInstance
  obtain ⟨h, h'⟩ := preservesFiniteLimits_colimits_inverseImage (k := k) (R := R) (S := S)
  exact ⟨h, h', IsDerivedInverseImage.nonempty_iso_mapDerivedCategory
    (isInverseImageAlong_derivedPullback g.toAlgHom)⟩

/-- The cohomology of the derived inverse image along an isomorphism has the same elements. -/
theorem hasSameElements_derivedPullback (l : ℤ) : HasSameElements g (homologyFunctor _ l)
    (derivedPullback g.toAlgHom ⋙ homologyFunctor _ l) := by
  let := g.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower k R S := .of_algebraMap_eq fun c => (g.commutes c).symm
  obtain ⟨_, _, ⟨d⟩⟩ := nonempty_derivedPullback_iso g
  exact (HasSameElements.inverseImage (fun _ => rfl) (homologyFunctor _ l)).of_iso (Iso.refl _)
    (((inverseImage k R S).mapDerivedHomologyIso l).symm ≪≫
      Functor.isoWhiskerRight d.symm (homologyFunctor _ l))

/-- The derived inverse image along an isomorphism of a module in degree zero. -/
theorem nonempty_single_derivedPullback_iso : Nonempty (changeOperators g ⋙ singleFunctor _ 0 ⋙
    derivedPullback g.toAlgHom ≅ singleFunctor _ 0) := by
  let := g.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower k R S := .of_algebraMap_eq fun c => (g.commutes c).symm
  obtain ⟨_, _, ⟨d⟩⟩ := nonempty_derivedPullback_iso g
  have h : HasSameElements g (changeOperators g) (𝟭 _) := HasSameElements.changeOperators (𝟭 _)
  obtain ⟨i⟩ := (HasSameElements.inverseImage (fun _ => rfl) (changeOperators g)).nonempty_iso h
  exact ⟨Functor.isoWhiskerLeft (changeOperators g ⋙ singleFunctor _ 0) d ≪≫
    Functor.isoWhiskerLeft (changeOperators g)
      ((inverseImage k R S).mapDerivedCategorySingleFunctor 0) ≪≫
        Functor.isoWhiskerRight i (singleFunctor _ 0)⟩

end Isomorphism

section Spectrum

omit [∀ (R : Type u) [CommRing R] [Algebra k R],
  HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

variable (k) (R : Type u) [CommRing R] [Algebra k R]

/-- The spectrum of a smooth algebra. -/
def algebraSpec [Algebra.Smooth k R] : (smoothSeparatedFiniteType k).FullSubcategory :=
  ⟨(algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)),
    (HasRingHomProperty.Spec_iff (P := @Smooth)).2
      ((RingHom.smooth_algebraMap (R := k) (S := R)).2 inferInstance),
    isSeparated_algSpec (CommAlgCat.of k R), inferInstanceAs (QuasiCompact (Spec.map _))⟩

/-- The functions on the spectrum. -/
def spectrumFunctions :
    Γ(((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R))).left, ⊤) ≃ₐ[k] R :=
  (AlgEquiv.ofRingEquiv (R := k) (A₁ := R)
    (A₂ := Γ(((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R))).left, ⊤))
    (f := (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv)
    fun r => (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k R))) r :)).symm

/-- The functions on the spectrum give the identity of the spectrum. -/
theorem algSpec_map_openPoint :
    (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (spectrumFunctions k R).toAlgHom).op ≫
      openPoint (X := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)))
        (isAffineOpen_top _) = 𝟙 _ := by
  refine Over.OverMorphism.ext ?_
  change Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫
    (isAffineOpen_top (Spec (CommRingCat.of R))).fromSpec = 𝟙 _
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, Iso.inv_hom_id,
    Spec.map_id]

variable [Algebra.Smooth k R]

/-- The spectrum is affine. -/
theorem isAffineOpen_algebraSpec : IsAffineOpen (⊤ : (algebraSpec k R).obj.left.Opens) :=
  isAffineOpen_top (Spec (CommRingCat.of R))

instance smooth_algebraSpec : Algebra.Smooth k Γ((algebraSpec k R).obj.left, ⊤) :=
  .of_equiv (spectrumFunctions k R).symm

end Spectrum

end CoarseFunctor.Joint

open CoarseFunctor.Joint

variable [CharZero k]
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}

namespace ExtendsReductionPoints

variable (hE : ExtendsReductionPoints E)

include hE

section Open

variable {X : (smoothSeparatedFiniteType k).FullSubcategory}
  [(fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
    ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj))]
  {W : X.obj.left.Opens} (hW : IsAffineOpen W) [Algebra.Smooth k Γ(X.obj.left, W)] {n : ℕ}
  (c : CoordinateSystem k Γ(X.obj.left, W) (Fin n)) {B : Type u} [CommRing B] [Algebra k B]
  [Algebra.Smooth k B]

include c

/-- **Crystals of complexes of D-modules on affine opens.** -/
theorem nonempty_openPoint_iso (g : Γ(X.obj.left, W) →ₐ[k] B) :
    Nonempty (E X ⋙ sheafPullback ((schemeDeRham k).map
        ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom g).op ≫ openPoint hW)) ≅
      (openSections hW).mapDerivedCategory ⋙ derivedPullback g ⋙ moduleCrystal k B) := by
  obtain ⟨e⟩ := hE.nonempty_openSections_iso hW (moduleCrystal k Γ(X.obj.left, W))
    (isCrystalFunctor_moduleCrystal k _ c)
  let e' : E X ⋙ sheafPullback ((schemeDeRham k).map (openPoint hW)) ≅
      (openSections hW).mapDerivedCategory ⋙ moduleCrystal k Γ(X.obj.left, W) :=
    (Localization.fullyFaithfulWhiskeringLeft (fromKFlat X.obj ⋙ DerivedCategory.Q)
      ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)) _).preimageIso (e ≪≫
        Functor.isoWhiskerLeft (fromKFlat X.obj) (Functor.isoWhiskerRight
          (openSections hW).mapDerivedCategoryFactors.symm (moduleCrystal k Γ(X.obj.left, W))))
  have h : sheafPullback ((schemeDeRham k).map
      ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom g).op ≫ openPoint hW)) =
        sheafPullback ((schemeDeRham k).map (openPoint hW)) ⋙ algHomPullback (deRhamSpec k) g := by
    rw [Functor.map_comp]
    exact sheafPullback_comp _ _
  exact ⟨Functor.isoWhiskerLeft (E X) (eqToIso h) ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e' (algHomPullback (deRhamSpec k) g) ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (openSections hW).mapDerivedCategory
        (derivedPullbackCompModuleCrystal g).symm⟩

/-- **The modules of crystals of complexes of D-modules on affine opens.** -/
theorem hasSameElements (g : Γ(X.obj.left, W) ≃ₐ[k] B) (l : ℤ) :
    HasSameElements g (homologyFunctor _ l ⋙ openSections hW)
      (E X ⋙ sheafPullback ((schemeDeRham k).map ((algSpec (CommRingCat.of k)).map
        (CommAlgCat.ofHom g.toAlgHom).op ≫ openPoint hW)) ⋙
          (moduleCrystal k B).inv ⋙ homologyFunctor _ l) := by
  obtain ⟨e⟩ := hE.nonempty_openPoint_iso hW c g.toAlgHom
  have := isEquivalence_moduleCrystal k B
  let M := (openSections hW).mapDerivedCategory
  let P := derivedPullback g.toAlgHom
  let L := moduleCrystal k B
  let H := homologyFunctor (ModuleCat.{u} (differentialOperators k B)) l
  exact ((hasSameElements_derivedPullback g l).comp M).of_iso
    ((openSections hW).mapDerivedHomologyIso l)
    (Functor.isoWhiskerLeft (M ⋙ P) (Functor.isoWhiskerRight L.asEquivalence.unitIso H) ≪≫
      Functor.isoWhiskerRight e.symm (L.inv ⋙ H))

end Open

variable {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] {n : ℕ}

/-- **Crystals of complexes of D-modules on spectra.** -/
theorem nonempty_algebraSpec_iso (c : CoordinateSystem k R (Fin n))
    [(fromKFlat (algebraSpec k R).obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso (algebraSpec k R).obj).inverseImage (fromKFlat (algebraSpec k R).obj))] :
    Nonempty (E (algebraSpec k R) ≅
      (openSections (isAffineOpen_algebraSpec k R)).mapDerivedCategory ⋙
        derivedPullback (spectrumFunctions k R).toAlgHom ⋙ moduleCrystal k R) := by
  obtain ⟨c'⟩ := c.nonempty_of_algEquiv (spectrumFunctions k R).symm
  obtain ⟨e⟩ := hE.nonempty_openPoint_iso (isAffineOpen_algebraSpec k R) c'
    (spectrumFunctions k R).toAlgHom
  have h : sheafPullback ((schemeDeRham k).map (𝟙 (algebraSpec k R).obj)) = 𝟭 _ := by
    rw [CategoryTheory.Functor.map_id]
    exact sheafPullback_id _
  exact ⟨Functor.isoWhiskerLeft (E (algebraSpec k R)) (eqToIso (h.symm.trans
    (congrArg (fun f => sheafPullback ((schemeDeRham k).map f))
      (algSpec_map_openPoint k R).symm))) ≪≫ e⟩

end ExtendsReductionPoints

end SatakeTheory

end
