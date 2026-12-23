import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.InverseImage
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateExcision
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateGeneration
import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.Classes

/-!
# Reaching classes passes along a proper map smooth on a component

Let `f : X ⟶ Y` be proper and `W` open and closed in `X`, with `W ⟶ Y` smooth of relative
dimension `d`, and `M` supported on a closed `Y₀ ⊆ W` with direct image a module `N`. Classes of
`N` are classes of `M`, and one reaches the classes with supports in `X₀ ⊇ f(Y₀)`, filtered by
cells with sections, as soon as the class upstairs reaches those with supports in `Y₀`. For the
second projection of pairs of windows this is the step from a twisted product to the convolution.

## Main results

* `SatakeTheory.isZero_stalkAb_of_holPush`
* `SatakeTheory.exists_addEquiv_reaches_of_component`
-/

noncomputable section

universe w u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace DerivedCategory
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.Strata LanglandsSatake
  ClassicalLanglands.ProperComparison

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The functions restrict to the functions of an open subscheme. -/
theorem nonempty_restrictDModules_structureModule_iso (X : SmoothVariety k) (W : X.obj.left.Opens) :
    haveI : IsOpenImmersion (openInclusion X W).hom.left := inferInstanceAs (IsOpenImmersion W.ι)
    Nonempty ((restrictDModules (openInclusion X W).hom).obj (structureModule X.obj) ≅
      structureModule (restrictOpen X W).obj) := by
  have : IsOpenImmersion (openInclusion X W).hom.left := inferInstanceAs (IsOpenImmersion W.ι)
  have := X.property.1
  have := (restrictOpen X W).property.1
  exact ⟨(singleFunctor _ 0).preimageIso
    ((((restrictDModules (openInclusion X W).hom).mapDerivedCategorySingleFunctor 0).app
        (structureModule X.obj)).symm ≪≫
      ((derivedInverseImageOpenIso (openInclusion X W).hom).app _).symm ≪≫
      derivedInverseImageStructureModuleIso (openInclusion X W).hom)⟩

variable [IsAlgClosed k] (P : HolonomicPreservation.{w} k) {X Y : SmoothVariety k} (f : X ⟶ Y)
  [IsProper (toSchemeHom f)] (W : X.obj.left.Opens) (hW : IsClosed (W : Set X.obj.left)) (d : ℕ)
  [SmoothOfRelativeDimension d (openInclusion X W ≫ f).hom.left]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hM : IsHolonomicDModule M)
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)}
  (φ : ((P.holPush f).obj ⟨_, haveI := X.property.1; holonomicComplexes_of_module hM⟩).obj ≅
    (singleFunctor _ 0).obj N)
  (Y₀ : Closeds X.obj.left) (hYW : (Y₀ : Set X.obj.left) ⊆ W)
  (hM₀ : ∀ x, x ∉ Y₀ → IsZero ((SheafOfModules.stalkAb _ x).obj M))
  (Z : ℕ → Closeds Y.obj.left) (s : ℕ) (h₀ : Z 0 = ⊥) (hmono : Monotone Z)
  (hle : (Y₀ : Set X.obj.left) ⊆ toSchemeHom f ⁻¹' (Z s : Set Y.obj.left)) {p : ℕ}
  (hcell : ∀ r, p ≤ r → ∀ n < s,
    (∃ hC : IsLocallyClosed ((Z (n + 1) : Set Y.obj.left) \ Z n),
      Subsingleton (Ext.{u} ((extendByZero hC).obj (structureModule Y.obj))
        (structureModule Y.obj) r)) ∨
    ∃ (S : Closeds (restrictOpen X W).obj.left)
      (_ : toSchemeHom (openInclusion X W) ⁻¹ᵁ Y₀.compl ≤ S.compl)
      (_ : toSchemeHom (openInclusion X W ≫ f) ⁻¹ᵁ (Z (n + 1)).compl ≤ S.compl)
      (C : SmoothVariety k)
      (σ : C ⟶ restrictOpen (restrictOpen X W)
        (toSchemeHom (openInclusion X W ≫ f) ⁻¹ᵁ (Z n).compl))
      (_ : IsClosedImmersion (toSchemeHom σ)) (i : C ⟶ restrictOpen Y (Z n).compl)
      (_ : IsClosedImmersion (toSchemeHom i)),
      σ ≫ restrictHom (openInclusion X W ≫ f) (Z n).compl _ le_rfl = i ∧
      (∀ z, z ∈ toSchemeHom (openInclusion (restrictOpen X W)
          (toSchemeHom (openInclusion X W ≫ f) ⁻¹ᵁ (Z n).compl)) ⁻¹ᵁ S.compl ↔
        z ∉ Set.range (toSchemeHom σ)) ∧
      (∀ z, z ∈ toSchemeHom (openInclusion Y (Z n).compl) ⁻¹ᵁ (Z (n + 1)).compl ↔
        z ∉ Set.range (toSchemeHom i)) ∧
      Subsingleton (Ext.{u} ((extendByZero (S.isClosed.inter
        ((Z n).isClosed.preimage
          (toSchemeHom (openInclusion X W ≫ f)).continuous)).isLocallyClosed).obj
          (structureModule (restrictOpen X W).obj))
        (structureModule (restrictOpen X W).obj) (r + 2 * d + 1)))

omit [IsProper (toSchemeHom f)] in
include hM φ hM₀ in
/-- The direct image lives on a closed subset that receives the support. -/
theorem isZero_stalkAb_of_holPush (X₀ : Closeds Y.obj.left)
    (hle : (Y₀ : Set X.obj.left) ⊆ toSchemeHom f ⁻¹' (X₀ : Set Y.obj.left)) :
    ∀ y, y ∉ (X₀ : Set Y.obj.left) → IsZero ((SheafOfModules.stalkAb _ y).obj N) := by
  have := X.property.1
  have := Y.property.1
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  let O := I.operations
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing Y₀.compl (differentialOperatorSheaf X.obj))) :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing X₀.compl (differentialOperatorSheaf Y.obj))) :=
    HasDerivedCategory.standard _
  let M₀ : Hol.{w} X := ⟨_, holonomicComplexes_of_module hM⟩
  have hM₀V : O.vanishesOn X Y₀.compl M₀ :=
    IsZero.of_full_of_faithful_of_isZero (holonomicComplexes _).ι _
      ((isZero_shriekPullback_openInclusion_iff X Y₀.compl M₀.property).2
        (supportOutside_single_of_isZero_stalkAb fun x hx => hM₀ x hx))
  have hs := (isZero_shriekPullback_openInclusion_iff Y X₀.compl
    ((O.push f).obj M₀).property).1 ((holonomicComplexes _).ι.map_isZero
      (O.vanishesOn_push f (O.vanishesOn_mono (U := Y₀.compl)
        (U' := toSchemeHom f ⁻¹ᵁ X₀.compl) (fun x hx h => hx (hle h)) hM₀V)))
  exact fun y hy => (isZero_stalkAb_homology_of_mem hs 0 (x := y) hy).of_iso
    ((SheafOfModules.stalkAb _ y).mapIso (((singleFunctorCompHomologyFunctorIso _ 0).app N).symm ≪≫
      (homologyFunctor _ 0).mapIso φ.symm))

set_option maxHeartbeats 2000000 in
-- each mention of the operations synthesises the instances of the family of holonomic complexes
include hW hM φ hYW hM₀ h₀ hmono hle hcell in
/-- **Reaching passes along `f`**: classes of the direct image are classes upstairs, and one
reaches as soon as the class upstairs does. -/
theorem exists_addEquiv_reaches_of_component :
    ∃ Φ : Ext.{u} (structureModule Y.obj) N p ≃+ Ext.{u} (structureModule X.obj) M (p + d),
      ∀ w, Reaches Y₀.isClosed.isLocallyClosed (Φ w) (structureModule X.obj) →
        Reaches (Z s).isClosed.isLocallyClosed w (structureModule Y.obj) := by
  have := X.property.1
  have := Y.property.1
  have := (restrictOpen X W).property.1
  have := (restrictOpen X W).property.2.2
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  let O := I.operations
  have : IsOpenImmersion (openInclusion X W).hom.left := inferInstanceAs (IsOpenImmersion W.ι)
  have hrange : Set.range (toSchemeHom (openInclusion X W)) = W := W.range_ι
  have : IsClosedImmersion (toSchemeHom (openInclusion X W)) :=
    IsClosedImmersion.of_isPreimmersion _ (hrange ▸ hW)
  have : IsProper (toSchemeHom (openInclusion X W ≫ f)) :=
    inferInstanceAs (IsProper (toSchemeHom (openInclusion X W) ≫ toSchemeHom f))
  -- the direct image of the module on the component
  let Wc : X.obj.left.Opens := ⟨(W : Set X.obj.left)ᶜ, hW.isOpen_compl⟩
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing Y₀.compl (differentialOperatorSheaf X.obj))) :=
    HasDerivedCategory.standard _
  let M₀ : Hol.{w} X := ⟨_, holonomicComplexes_of_module hM⟩
  have hM₀V : O.vanishesOn X Y₀.compl M₀ :=
    IsZero.of_full_of_faithful_of_isZero (holonomicComplexes _).ι _
      ((isZero_shriekPullback_openInclusion_iff X Y₀.compl M₀.property).2
        (supportOutside_single_of_isZero_stalkAb fun x hx => hM₀ x hx))
  have : IsIso ((O.openAdj (openInclusion X W)).unit.app M₀) :=
    O.isIso_unit_app_of_vanishesOn (U := Wc) (fun x => (em (x ∈ W)).symm)
      (O.vanishesOn_mono (U := Y₀.compl) (U' := Wc) (fun x hx h => hx (hYW h)) hM₀V)
  let M' := (restrictDModules (openInclusion X W).hom).obj M
  let e' : (shriekPullback (openInclusion X W).hom).obj ((singleFunctor _ 0).obj M) ≅
      (singleFunctor _ 0).obj M' :=
    (shriekPullbackOpenIso (openInclusion X W).hom).app _ ≪≫
      ((restrictDModules (openInclusion X W).hom).mapDerivedCategorySingleFunctor 0).app M
  have hM' : IsHolonomicDModule M' :=
    ObjectProperty.prop_of_iso IsHolonomicDModule
      ((homologyFunctor _ 0).mapIso e' ≪≫ (singleFunctorCompHomologyFunctorIso _ 0).app _)
      (((P.holPull (openInclusion X W)).obj M₀).property.2 0)
  let eM : (P.holPull (openInclusion X W)).obj M₀ ≅ ⟨_, holonomicComplexes_of_module hM'⟩ :=
    (holonomicComplexes _).ι.preimageIso e'
  let φ' : ((P.holPush (openInclusion X W ≫ f)).obj ⟨_, holonomicComplexes_of_module hM'⟩).obj ≅
      (singleFunctor _ 0).obj N :=
    (holonomicComplexes Y.obj).ι.mapIso ((O.push (openInclusion X W ≫ f)).mapIso eM.symm ≪≫
      ((O.pushComp (openInclusion X W) f).some.app _).symm ≪≫
      (O.push f).mapIso (asIso ((O.openAdj (openInclusion X W)).unit.app M₀)).symm) ≪≫ φ
  -- the classes on the component
  let Y₀' : Closeds (restrictOpen X W).obj.left :=
    ⟨toSchemeHom (openInclusion X W) ⁻¹' Y₀,
      Y₀.isClosed.preimage (toSchemeHom (openInclusion X W)).continuous⟩
  obtain ⟨eO⟩ := nonempty_restrictDModules_structureModule_iso.{w} X W
  obtain ⟨Ψ, hΨ⟩ := exists_addEquiv_restrictDModules_surjective_comp (openInclusion X W).hom
    (hrange ▸ hW : IsClosed (Set.range (toSchemeHom (openInclusion X W)))) Y₀.isClosed
    (hYW.trans hrange.ge) Y₀'.isClosed rfl hM₀ eO eO (p + d)
  obtain ⟨Φ, hΦ⟩ := exists_addEquiv_surjective_comp P (openInclusion X W ≫ f) d hM' φ' Y₀' Z s h₀
    hmono (fun x hx => hle hx) (fun x hx => isZero_stalkAb_restrictDModules _ _ (hM₀ _ hx)) p
  refine ⟨Φ.trans Ψ.symm, fun w hv q r hqr => hΦ w q r hqr (hcell r (by omega)) ?_⟩
  have h := hΨ (Ψ.symm (Φ w)) _ _ _ (hv (q + d) (r + 2 * d) (by omega))
  rwa [Ψ.apply_symm_apply] at h

end SatakeTheory

end
