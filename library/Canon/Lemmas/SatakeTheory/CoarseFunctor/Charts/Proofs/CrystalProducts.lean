import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.HomologyProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.OperatorTensor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.TensorWith
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.MonoidalComparison

/-!
# Tensor products of crystals on an affine scheme

On an affine scheme with coordinates crystals are complexes of modules over the operators.  The
cohomology of the tensor product of a crystal with a family of crystals that come from modules,
projective over the functions, is the tensor product of the cohomology with the modules, naturally
in both, and derivations act by the Leibniz rule.

## Main results

* `SatakeTheory.ExtendsReductionPoints.nonempty_crystal_iso`: crystals of complexes of sections.
* `SatakeTheory.exists_crystalProducts`: products on an affine scheme.
-/

universe w u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.SmoothCrystals
  DerivedGeometry.Prestack InfinityCat SSet TensorProduct
open DerivedCategory (Q singleFunctor homologyFunctor)
open LanglandsTheory.CrystalPoint (schemePrestack)
open LanglandsSpectral.RankOne (ColoursQCoh)
open MonoidalCategory (tensor)

noncomputable section

namespace SatakeTheory

open SmoothCrystalsLight
open CoarseFunctor (flatDModules flatDModules_of_cover tensorWith toColours)
open CoarseFunctor.Joint (crystal)

attribute [local instance] smooth_hom isSeparated_hom sectionsAlgebra functionsModule

variable {k : Type u} [Field k] [CharZero k] {R : Type u} [CommRing R] [Algebra k R]
  [Algebra.Smooth k R]

section Flat

/-- The D-module of a module that is projective over the algebra has projective sections. -/
theorem projective_sections_specSections_inv (M : ModuleCat.{u} (differentialOperators k R))
    [Module.Projective R M] : Module.Projective Γ((smoothSpec k R).obj.left, ⊤)
      Γ((forgetAction (smoothSpec k R).obj).obj ((specSections k R).inv.obj M).obj, ⊤) := by
  let f := smoothSpecFunctions k R
  let N := (specSections k R).inv.obj M
  let σ : R →+* Γ((smoothSpec k R).obj.left, ⊤) := f.symm.toRingEquiv.toRingHom
  let σ' : Γ((smoothSpec k R).obj.left, ⊤) →+* R := f.toRingEquiv.toRingHom
  let : RingHomInvPair σ σ' := RingHomInvPair.of_ringEquiv f.symm.toRingEquiv
  let : RingHomInvPair σ' σ := RingHomInvPair.symm _ _
  let e : M ≃ₛₗ[σ] Γ((forgetAction (smoothSpec k R).obj).obj N.obj, ⊤) :=
    { (toSpecSections M).toLinearEquiv.toAddEquiv with
      map_smul' := fun r m => ((functionsMap (toSpecSections M).hom).map_smul r m).trans
        (specSection_functions_smul N r ((toSpecSections M).hom m)) }
  exact Module.Projective.of_equiv e

variable {J : Type*} [Category* J] {κ : J ⥤ ModuleCat.{u} (differentialOperators k R)}
  (hκ : ∀ j, Module.Projective R (κ.obj j)) (j : J)

include hκ

/-- It is flat. -/
theorem flatDModules_specSections_inv :
    flatDModules (smoothSpec k R).obj ((κ ⋙ (specSections k R).inv).obj j) :=
  have := hκ j
  flatDModules_of_cover (W := fun _ : Unit => ⊤) (fun _ => isAffineOpen_smoothSpec k R)
    (fun _ => ⟨(), trivial⟩) fun _ => projective_sections_specSections_inv (κ.obj j)

/-- Tensoring with it is exact. -/
theorem preservesFiniteLimits_colimits_tensorWith_inv :
    Limits.PreservesFiniteLimits (((κ ⋙ (specSections k R).inv) ⋙ tensorWith _).obj j) ∧
      Limits.PreservesFiniteColimits (((κ ⋙ (specSections k R).inv) ⋙ tensorWith _).obj j) := by
  have := hκ j
  have : (smoothSpec k R).obj.left.IsSeparated :=
    inferInstanceAs (Spec (CommRingCat.of R)).IsSeparated
  have := projective_sections_specSections_inv (κ.obj j)
  have h : Module.Flat Γ((smoothSpec k R).obj.left, ⊤) Γ((forgetAction (smoothSpec k R).obj).obj
      ((κ ⋙ (specSections k R).inv).obj j).obj, ⊤) := @Module.Flat.of_projective _ _ _ _ _ this
  exact CoarseFunctor.preservesFiniteLimits_colimits_tensorWith _ (isAffineOpen_smoothSpec k R) h

end Flat

variable
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

variable (k R) in
/-- The crystals on the spectrum of a smooth algebra. -/
abbrev SpecCrystals : Type (u + 1) :=
  StableHomotopy (isStableCategory_qcoh (schemePrestack (smoothSpec k R).obj).deRham)

variable (k R) in
/-- The crystal of a complex of modules over the operators. -/
abbrev specCrystal :
    DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤ SpecCrystals k R :=
  crystal k R

instance isEquivalence_specCrystal : (specCrystal k R).IsEquivalence :=
  CoarseFunctor.Joint.isEquivalence_crystal k R

variable {n : ℕ} (c : CoordinateSystem k R (Fin n))

include c in
/-- **Crystals of complexes of D-modules on an affine scheme** are the crystals of the complexes of
sections. -/
theorem ExtendsReductionPoints.nonempty_crystal_iso
    [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
    {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
      hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
    (hE : ExtendsReductionPoints E)
    [(fromKFlat (smoothSpec k R).obj ⋙ Q).IsLocalization
      ((qcQuasiIso (smoothSpec k R).obj).inverseImage (fromKFlat (smoothSpec k R).obj))] :
    Nonempty ((specSections k R).mapDerivedCategory ⋙ specCrystal k R ≅ E (smoothSpec k R)) := by
  obtain ⟨r, hr, ⟨eR⟩⟩ := CoarseFunctor.Joint.extendsCrystalSections_crystal k R c
  obtain ⟨i⟩ := ExtendsReductionPoints.nonempty_specSections_iso (isEquivalence_toAnimated k) c hr
    eR hE
  let S := specSections k R
  let L := fromKFlat (smoothSpec k R).obj
  exact ⟨((Localization.fullyFaithfulWhiskeringLeft (L ⋙ Q)
    ((qcQuasiIso (smoothSpec k R).obj).inverseImage L) _).preimageIso
      (Functor.isoWhiskerLeft L (Functor.isoWhiskerRight S.mapDerivedCategoryFactors
        (crystal k R)) ≪≫ i))⟩

section Products

variable [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))
  {J 𝒜 : Type*} [Category* J] [Category* 𝒜]
  {κ : J ⥤ ModuleCat.{u} (differentialOperators k R)} {a : 𝒜 ⥤ SpecCrystals k R}
  {b : J ⥤ SpecCrystals k R} {d : ℤ} (β : b ≅ κ ⋙ singleFunctor _ d ⋙ specCrystal k R)
  {P : J × 𝒜 ⥤ SpecCrystals k R} (p : P ⋙ toColours hm _ ≅ CategoryTheory.Prod.swap J 𝒜 ⋙
    (a ⋙ toColours hm _).prod (b ⋙ toColours hm _) ⋙ tensor (ColoursQCoh hm _)) {i i' : ℤ}
  (hi : i' + d = i)

include c β p hi

/-- The products, for a comparison of D-modules with crystals. -/
theorem exists_crystalProducts_of_iso [HasDerivedCategory.{w} (DModule (smoothSpec k R).obj)]
    {E : DerivedCategory (DModule (smoothSpec k R).obj) ⥤ SpecCrystals k R} [E.IsEquivalence]
    (θ : (specSections k R).mapDerivedCategory ⋙ specCrystal k R ≅ E)
    [∀ j, (((κ ⋙ (specSections k R).inv) ⋙ tensorWith _).obj j).Additive]
    [∀ j, Limits.PreservesFiniteLimits (((κ ⋙ (specSections k R).inv) ⋙ tensorWith _).obj j)]
    [∀ j, Limits.PreservesFiniteColimits (((κ ⋙ (specSections k R).inv) ⋙ tensorWith _).obj j)]
    (t : Functor.uncurry.obj (LanglandsSatake.derivedBifunctor
        ((κ ⋙ (specSections k R).inv) ⋙ tensorWith _)) ⋙ shiftFunctor _ (-d) ⋙ E ⋙
          toColours hm _ ≅
      CategoryTheory.Prod.swap J _ ⋙ (E ⋙ toColours hm _).prod
        ((κ ⋙ (specSections k R).inv) ⋙ singleFunctor _ d ⋙ E ⋙ toColours hm _) ⋙
          tensor (ColoursQCoh hm _)) :
    ∃ τ : ∀ (j : J) (F : 𝒜), (a ⋙ (specCrystal k R).inv ⋙ homologyFunctor _ i').obj F →+
        κ.obj j →+ (P ⋙ (specCrystal k R).inv ⋙ homologyFunctor _ i).obj (j, F),
      (∀ {j j' : J} (f : j ⟶ j') {F F' : 𝒜} (g : F ⟶ F') x (y : κ.obj j),
        (P ⋙ (specCrystal k R).inv ⋙ homologyFunctor _ i).map ((f, g) : (j, F) ⟶ (j', F'))
          (τ j F x y) =
            τ j' F' ((a ⋙ (specCrystal k R).inv ⋙ homologyFunctor _ i').map g x) (κ.map f y)) ∧
      ∀ j F, IsOperatorProduct (τ j F) :=
  (exists_homology_products θ t β p
    (m := CoarseFunctor.quasicoherentTensor (smoothSpec k R).obj) rfl (π := specProduct)
      (fun f g x y => specProduct_map f g x y) hi).imp fun _ hτ =>
    ⟨hτ.1, fun j F => (hτ.2 j F).elim fun t ht =>
      (isOperatorProduct_specProduct c).congr (toSpecSections _) (toSpecSections _) t ht⟩

/-- **The cohomology of tensor products of crystals** with a family of flat modules. -/
theorem exists_crystalProducts (hκ : ∀ j, Module.Projective R (κ.obj j)) :
    ∃ τ : ∀ (j : J) (F : 𝒜), (a ⋙ (specCrystal k R).inv ⋙ homologyFunctor _ i').obj F →+
        κ.obj j →+ (P ⋙ (specCrystal k R).inv ⋙ homologyFunctor _ i).obj (j, F),
      (∀ {j j' : J} (f : j ⟶ j') {F F' : 𝒜} (g : F ⟶ F') x (y : κ.obj j),
        (P ⋙ (specCrystal k R).inv ⋙ homologyFunctor _ i).map ((f, g) : (j, F) ⟶ (j', F'))
          (τ j F x y) =
            τ j' F' ((a ⋙ (specCrystal k R).inv ⋙ homologyFunctor _ i').map g x) (κ.map f y)) ∧
      ∀ j F, IsOperatorProduct (τ j F) := by
  have (X : (smoothSeparatedFiniteType k).FullSubcategory) :
      HasDerivedCategory (DModule X.obj) := HasDerivedCategory.standard _
  have (j : J) := (preservesFiniteLimits_colimits_tensorWith_inv hκ j).1
  have (j : J) := (preservesFiniteLimits_colimits_tensorWith_inv hκ j).2
  have (j : J) : (((κ ⋙ (specSections k R).inv) ⋙ tensorWith _).obj j).Additive :=
    CoarseFunctor.additive_tensorWith _
  exact (exists_monoidal_isCrystalComparison k).elim fun E hE =>
    let E' : DerivedCategory (DModule (smoothSpec k R).obj) ⥤ SpecCrystals k R :=
      E (smoothSpec k R)
    have := hE.2.1 (smoothSpec k R)
    have : E'.IsEquivalence := (hE.1 (smoothSpec k R)).isEquivalence
    (ExtendsReductionPoints.nonempty_crystal_iso c hE.2.2.2.2.2.2).elim fun θ =>
      (CoarseFunctor.nonempty_tensorWith_iso hE.2.2.2.2.2.2 hm (smoothSpec k R)
        (κ ⋙ (specSections k R).inv) (flatDModules_specSections_inv hκ) d).elim fun t =>
          exists_crystalProducts_of_iso c hm β p hi (E := E') θ t

end Products

end SatakeTheory

end
