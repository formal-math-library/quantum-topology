import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.Coefficient
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SchemeModules
import Canon.Lemmas.MainEquivalence.Exponential.ObjectProducts
import Canon.Lemmas.MainEquivalence.Exponential.TwistedTensor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.SmoothVanishing
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.FlatPullback
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.CrystalTensor

/-!
# Twists are tensor products

On a smooth affine scheme with coordinates the twist of a crystal by the exponential of a function
`ψ` is the tensor product with the functions with the connection `d + dψ`.

## Main results

* `SatakeTheory.ExtendsReductionPoints.exists_isTotalTensor`: crystals of tensor products.
* `SatakeTheory.CoarseFunctor.Joint.nonempty_exponentialTwist_tensor_iso`: twists.
-/

noncomputable section

universe w u

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry DerivedGeometry InfinityCat SSet
open ComplexShape (up)
open DerivedGeometry.Prestack (underlyingPullback)
open DerivedGeometry.SmoothCrystals
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open LanglandsSpectral (colourPullback sheafColours toSheafColours)

namespace SatakeTheory

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

section

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    hoFunctor.obj (Prestack.QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}

/-- **The crystals of tensor products of K-flat complexes** are the tensor products. -/
theorem ExtendsReductionPoints.exists_isTotalTensor (hE : ExtendsReductionPoints E)
    (X : (smoothSeparatedFiniteType k).FullSubcategory) :
    ∃ m, IsTotalTensor (Z := X.obj) m ∧
      Nonempty (m ⋙ (fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X ⋙ toSheafColours _ ≅
        ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X ⋙ toSheafColours _).prod
          ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X ⋙ toSheafColours _) ⋙
            tensor (sheafColours (schemePrestack X.obj).deRham)) := by
  obtain ⟨Φ, Λ, h, -, hX⟩ := hE
  obtain ⟨s, l, hs, hl, ⟨n⟩⟩ := hX X
  obtain ⟨m, hm', ⟨i⟩⟩ := exists_kFlatTensor_iso (fun _ h => h.1) h hs hl
  let e := Functor.isoWhiskerRight n (toSheafColours _)
  exact ⟨m, hm', ⟨Functor.isoWhiskerLeft m e ≪≫ i ≪≫
    Functor.isoWhiskerRight (NatIso.prod e.symm e.symm) (tensor _)⟩⟩

end

namespace CoarseFunctor.Joint

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- A D-module on an affine scheme whose global sections are functions with a twisted connection is
flat. -/
theorem flatDModules_of_twistedFunctions {X : Over (Spec (CommRingCat.of k))}
    (hX : IsAffineOpen (⊤ : X.left.Opens)) {M : DModule X} {ψ : Γ(X.left, ⊤)}
    (i : (openSections hX).obj M ≅ twistedFunctions (k := k) ψ) : flatDModules X M := by
  refine flatDModules_of_cover (W := fun _ : Unit => ⊤) (fun _ => hX) (fun _ => ⟨(), trivial⟩)
    fun _ => ?_
  let N := (ModuleCat.restrictScalars (functionsHom k Γ(X.left, ⊤))).obj (twistedFunctions ψ)
  let m : N := (1 : Γ(X.left, ⊤))
  have hm (r : Γ(X.left, ⊤)) : r • m = (show N from r) :=
    (congrArg (fun P : differentialOperators k Γ(X.left, ⊤) =>
      (P : Module.End k Γ(X.left, ⊤)) 1) (expTwist_mulOperator ψ r)).trans (mul_one r)
  let e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton Γ(X.left, ⊤) N m)
    ((congrArg Function.Bijective (funext hm)).mpr Function.bijective_id)
  exact Module.Projective.of_equiv (e.trans ((ModuleCat.restrictScalars _).mapIso i.symm ≪≫
    (openSectionsUnderlyingIso hX).app M).toLinearEquiv)

instance additive_allSections {X : Over (Spec (CommRingCat.of k))} {W : X.left.Opens}
    (hW : IsAffineOpen W) : (DModuleProduct.allSections hW).Additive :=
  have : (operatorsModulesEquiv hW).functor.Additive :=
    Functor.additive_of_preserves_binary_products _
  inferInstanceAs (SheafOfModules.evaluation (R := differentialOperatorSheaf X) (Opposite.op W) ⋙
    (operatorsModulesEquiv hW).functor).Additive

/-- Tensor products of K-flat complexes with functions with a twisted connection are twists, on
global sections. -/
theorem nonempty_kFlatTwist_iso {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    (hX : IsAffineOpen (⊤ : X.left.Opens))
    {m : (isKFlatDModuleComplex X).FullSubcategory × (isKFlatDModuleComplex X).FullSubcategory ⥤
      (isKFlatDModuleComplex X).FullSubcategory} (hm : IsTotalTensor m) {M : DModule X}
    {M' : (isKFlatDModuleComplex X).FullSubcategory}
    (e : M'.obj ≅ (HomologicalComplex.single _ (up ℤ) 0).obj M.obj) {ψ : Γ(X.left, ⊤)}
    (iM : (openSections hX).obj M ≅ twistedFunctions (k := k) ψ) :
    Nonempty (Prod.sectR M' _ ⋙ m ⋙ fromKFlat X ⋙ (openSections hX).mapHomologicalComplex (up ℤ) ≅
      (fromKFlat X ⋙ (openSections hX).mapHomologicalComplex (up ℤ)) ⋙
        (twist (k := k) ψ).mapHomologicalComplex (up ℤ)) :=
  (nonempty_dModuleProduct X).elim fun t => (t.nonempty_sections_twist_iso hX iM).elim fun s =>
    hm.nonempty_iso.elim fun j => ⟨totalTwistIso (κ' := (isKFlatDModuleComplex X).ι)
      (u := DModuleProduct.allSections hX) (v := twist (k := k) ψ) (fromKFlatIso X) j e s⟩

/-- Global sections of K-flat complexes on an affine scheme give the derived category of modules
over the operators. -/
theorem isLocalization_openSectionsComplex {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [X.left.IsSeparated] (hX : IsAffineOpen (⊤ : X.left.Opens)) [HasDerivedCategory.{w} (DModule X)]
    [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k Γ(X.left, ⊤)))]
    (W : MorphismProperty (isKFlatDModuleComplex X).FullSubcategory)
    [(fromKFlat X ⋙ DerivedCategory.Q).IsLocalization W] :
    ((fromKFlat X ⋙ (openSections hX).mapHomologicalComplex (up ℤ)) ⋙
      DerivedCategory.Q).IsLocalization W :=
  have := isEquivalence_openSections hX
  Functor.IsLocalization.of_equivalence_target (fromKFlat X ⋙ DerivedCategory.Q) W _
    (openSections hX).mapDerivedCategory.asEquivalence
    (Functor.isoWhiskerLeft (fromKFlat X) (openSections hX).mapDerivedCategoryFactors)

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

variable (k) in
/-- The crystal of a complex of modules over the operators, in the monoidal category of crystals. -/
abbrev moduleCrystalColour (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R] :
    DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤
      sheafColours ((deRhamSpec k).obj (Opposite.op (CommAlgCat.of k R))) :=
  moduleCrystal k R ⋙ toSheafColours _

/-- Twists are tensor products if the crystals of K-flat complexes are those of the sections. -/
theorem nonempty_exponentialTwist_tensor_iso_of_kFlat
    {X : (smoothSeparatedFiniteType k).FullSubcategory} [HasDerivedCategory.{w} (DModule X.obj)]
    (W : MorphismProperty (isKFlatDModuleComplex X.obj).FullSubcategory)
    [(fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization W]
    {E : DerivedCategory (DModule X.obj) ⥤
      hoFunctor.obj (Prestack.QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
    {m : (isKFlatDModuleComplex X.obj).FullSubcategory ×
        (isKFlatDModuleComplex X.obj).FullSubcategory ⥤
      (isKFlatDModuleComplex X.obj).FullSubcategory} (hm : IsTotalTensor m)
    {N : (isKFlatDModuleComplex X.obj).FullSubcategory ⥤
      sheafColours (schemePrestack X.obj).deRham} (i : m ⋙ N ≅ N.prod N ⋙ tensor _)
    (e : N ≅ (fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E ⋙
      toSheafColours (schemePrestack X.obj).deRham)
    (hX : IsAffineOpen (⊤ : X.obj.left.Opens)) [Algebra.Smooth k Γ(X.obj.left, ⊤)]
    (j : (fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E ⋙ (hoFunctor.map (underlyingPullback
        ((Prestack.schemeDeRham k).map (SmoothCrystalsLight.openPoint hX)))).toFunctor ≅
      SmoothCrystalsLight.openSectionsComplex hX ⋙ DerivedCategory.Q ⋙ moduleCrystal k _)
    (ψ : Γ(X.obj.left, ⊤)) :
    Nonempty (exponentialTwist (k := k) ψ ⋙ moduleCrystalColour k Γ(X.obj.left, ⊤) ≅
      moduleCrystalColour k Γ(X.obj.left, ⊤) ⋙
        tensorLeft ((moduleCrystalColour k Γ(X.obj.left, ⊤)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (twistedFunctions (k := k) ψ)))) := by
  have := isSeparated_of_smoothSeparatedFiniteType X.property
  have := isEquivalence_openSections hX
  have := isLocalization_openSectionsComplex hX W
  let S := openSections hX
  let M := S.objPreimage (twistedFunctions (k := k) ψ)
  let iM : S.obj M ≅ twistedFunctions (k := k) ψ := S.objObjPreimageIso _
  let M₀ : (flatDModules X.obj).FullSubcategory := ⟨M, flatDModules_of_twistedFunctions hX iM⟩
  let M' := (flatSingle X.obj).obj M₀
  let L := (fromKFlat X.obj ⋙ S.mapHomologicalComplex (up ℤ)) ⋙ DerivedCategory.Q
  let p : (deRhamSpec k).obj (Opposite.op (CommAlgCat.of k Γ(X.obj.left, ⊤))) ⟶
      (schemePrestack X.obj).deRham :=
    (Prestack.schemeDeRham k).map (SmoothCrystalsLight.openPoint hX)
  let G := moduleCrystalColour k Γ(X.obj.left, ⊤)
  let j' : N ⋙ colourPullback p ≅ L ⋙ G := comparedFunctorIso e (toSheafColoursIso p) j
  refine (nonempty_kFlatTwist_iso hX hm (M' := M') (Iso.refl _) iM).elim fun s => ?_
  let s' : Prod.sectR M' _ ⋙ m ⋙ L ≅ L ⋙ exponentialTwist (k := k) ψ :=
    Functor.isoWhiskerRight s DerivedCategory.Q ≪≫ Functor.isoWhiskerLeft
      (fromKFlat X.obj ⋙ S.mapHomologicalComplex (up ℤ))
        (twist (k := k) ψ).mapDerivedCategoryFactors.symm
  let a : L.obj M' ≅ (DerivedCategory.singleFunctor _ 0).obj (twistedFunctions (k := k) ψ) :=
    DerivedCategory.Q.mapIso ((S.mapHomologicalComplex (up ℤ)).mapIso
      ((flatSingleIso X.obj).app M₀) ≪≫
        (HomologicalComplex.singleMapHomologicalComplex S (up ℤ) 0).app M ≪≫
          (HomologicalComplex.single _ (up ℤ) 0).mapIso iM) ≪≫
      (DerivedCategory.singleFunctorIsoCompQ _ 0).symm.app _
  exact (Localization.nonempty_tensorLeft_iso i (colourPullback p) L W j' s').map fun e =>
    e ≪≫ Functor.isoWhiskerLeft G ((curriedTensor _).mapIso (G.mapIso a))

/-- **Twists are tensor products** on a smooth affine scheme with coordinates. -/
theorem nonempty_exponentialTwist_tensor_iso {X : (smoothSeparatedFiniteType k).FullSubcategory}
    (hX : IsAffineOpen (⊤ : X.obj.left.Opens)) [Algebra.Smooth k Γ(X.obj.left, ⊤)] {n : ℕ}
    (c : CoordinateSystem k Γ(X.obj.left, ⊤) (Fin n)) (ψ : Γ(X.obj.left, ⊤)) :
    Nonempty (exponentialTwist (k := k) ψ ⋙ moduleCrystalColour k Γ(X.obj.left, ⊤) ≅
      moduleCrystalColour k Γ(X.obj.left, ⊤) ⋙
        tensorLeft ((moduleCrystalColour k Γ(X.obj.left, ⊤)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (twistedFunctions (k := k) ψ)))) :=
  let := fun X : (smoothSeparatedFiniteType k).FullSubcategory =>
    HasDerivedCategory.standard (DModule X.obj)
  (exists_monoidal_isCrystalComparison k).elim fun _ hE =>
    have := hE.2.1 X
    (hE.2.2.2.2.2.2.exists_isTotalTensor X).elim fun _ hm => hm.2.elim fun i =>
      (hE.2.2.2.2.2.2.nonempty_openSections_iso hX (moduleCrystal k _)
        (isCrystalFunctor_moduleCrystal k _ c)).elim fun j =>
          nonempty_exponentialTwist_tensor_iso_of_kFlat
            ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)) hm.1 i (Iso.refl _) hX j ψ

end CoarseFunctor.Joint

end SatakeTheory

end
