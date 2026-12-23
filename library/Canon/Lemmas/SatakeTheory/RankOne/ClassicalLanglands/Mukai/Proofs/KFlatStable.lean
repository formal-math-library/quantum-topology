import Canon.InfinityCat.DerivedCategory.Proofs.ChainLocalization
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Grothendieck
import Canon.Lemmas.InfinityCat.LocalizationInverse
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Cech.KFlatModel

/-!
# The derived infinity-category of quasi-coherent sheaves from K-flat complexes

On a quasi-compact separated scheme the quasi-coherent modules form a Grothendieck abelian category.
The Čech zigzag between complexes and their K-flat replacements makes a localisation of the nerve
of K-flat complexes of quasi-coherent sheaves at quasi-isomorphisms equivalent to the derived
infinity-category of that category, so it is stable when that one is.

## Main results

* `Scheme.Modules.exists_isEquivalence_kFlat_derivedInfinityCategory`
* `Scheme.Modules.isStableCategory_of_isLocalizationAt_kFlat`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Localisations exchanged by a replacement: if every object of `A` is joined through `S₀` to
its replacement in `P`, localisations of `P` and of a category equivalent to `A` are equivalent. -/
theorem exists_isEquivalence_of_replacement {A B K : Type (u + 1)} [Category.{u} A]
    [Category.{u} B] [Category.{u} K] (C : B ≌ A) {P : ObjectProperty A}
    (E : P.FullSubcategory ≌ K) {R₀ S₀ : A ⥤ A} (hR : ∀ a, P (R₀.obj a))
    (hS : ∀ a, P a → P (S₀.obj a)) (σ : 𝟭 A ⟶ S₀) (τ : R₀ ⟶ S₀)
    {T : MorphismProperty K} {W : MorphismProperty B} {V : MorphismProperty A}
    [T.IsStableUnderComposition] [W.IsStableUnderComposition] [V.IsStableUnderComposition]
    (hTε : ∀ k, T (E.counitInv.app k)) (hVη : ∀ a, V (E.unitInv.app a).hom)
    (hT : ∀ ⦃a b : P.FullSubcategory⦄ (φ : a ⟶ b), V φ.hom → T (E.functor.map φ))
    (hT' : ∀ ⦃a b : K⦄ (φ : a ⟶ b), T φ → V (E.inverse.map φ).hom)
    (hCi : ∀ ⦃a b : A⦄ (φ : a ⟶ b), V φ → W (C.inverse.map φ))
    (hCf : ∀ ⦃a b : B⦄ (φ : a ⟶ b), W φ → V (C.functor.map φ))
    (hRV : ∀ ⦃a b : A⦄ (φ : a ⟶ b), V φ → V (R₀.map φ))
    (hVε : ∀ a, V (C.counit.app a)) (hWη : ∀ b, W (C.unit.app b))
    (hσ : ∀ a, V (σ.app a)) (hτ : ∀ a, V (τ.app a))
    {D D' : SSet.{u + 1}} [Quasicategory D] [Quasicategory D'] {i : nerve K ⟶ D}
    {q : nerve B ⟶ D'} (hi : IsLocalizationAt (nerveEdges T) i)
    (hq : IsLocalizationAt (nerveEdges W) q) :
    ∃ e : D ⟶ D', InfinityCat.IsEquivalence e := by
  let R : A ⥤ P.FullSubcategory := P.lift R₀ hR
  let S : P.FullSubcategory ⥤ P.FullSubcategory :=
    P.lift (P.ι ⋙ S₀) fun a ↦ hS a.obj a.property
  let r : K ⥤ B := E.inverse ⋙ P.ι ⋙ C.inverse
  let s : B ⥤ K := C.functor ⋙ R ⋙ E.functor
  have hr : ∀ ⦃a b⦄ (φ : a ⟶ b), T φ → W (r.map φ) := fun _ _ φ h ↦ hCi _ (hT' φ h)
  have hs : ∀ ⦃a b⦄ (φ : a ⟶ b), W φ → T (s.map φ) := fun _ _ φ h ↦
    hT _ (hRV _ (hCf φ h))
  let σA : 𝟭 _ ⟶ E.inverse ⋙ S ⋙ E.functor :=
    E.counitInv ≫ Functor.whiskerLeft E.inverse (Functor.whiskerRight
      ({ app := fun a ↦ ObjectProperty.homMk (σ.app a.obj)
         naturality := fun _ _ φ ↦ InducedCategory.hom_ext (σ.naturality φ.hom) } :
        𝟭 P.FullSubcategory ⟶ S) E.functor)
  let τA : r ⋙ s ⟶ E.inverse ⋙ S ⋙ E.functor :=
    Functor.whiskerLeft E.inverse (Functor.whiskerRight
      ({ app := fun a ↦ ObjectProperty.homMk (R₀.map (C.counit.app a.obj) ≫ τ.app a.obj)
         naturality := fun _ _ φ ↦ InducedCategory.hom_ext (by
           have h : C.functor.map (C.inverse.map φ.hom) ≫ C.counit.app _ =
               C.counit.app _ ≫ φ.hom := C.counit.naturality φ.hom
           change R₀.map (C.functor.map (C.inverse.map φ.hom)) ≫ R₀.map _ ≫ _ =
             (_ ≫ _) ≫ S₀.map φ.hom
           rw [← Functor.map_comp_assoc, h, Functor.map_comp, Category.assoc, Category.assoc]
           exact congrArg (R₀.map _ ≫ ·) (τ.naturality φ.hom)) } :
        P.ι ⋙ C.inverse ⋙ C.functor ⋙ R ⟶ S) E.functor)
  let σB : 𝟭 _ ⟶ C.functor ⋙ S₀ ⋙ C.inverse :=
    C.unit ≫ Functor.whiskerLeft C.functor (Functor.whiskerRight σ C.inverse)
  let τB : s ⋙ r ⟶ C.functor ⋙ S₀ ⋙ C.inverse :=
    Functor.whiskerLeft C.functor (Functor.whiskerRight
      (Functor.whiskerLeft R (Functor.whiskerRight E.unitInv P.ι) ≫ τ) C.inverse)
  refine Exists.imp (fun _ h ↦ h.1) (exists_isEquivalence_of_inverse_functors hi hq r s hr hs ?_ ?_)
  · exact CobordismGeneral.Localisation.natEquiv_trans
      (natEquiv_nerveMap_comp_of_app hi.1 τA fun k ↦
        hT _ (V.comp_mem _ _ (hRV _ (hVε _)) (hτ _)))
      (CobordismGeneral.Localisation.natEquiv_symm
        (natEquiv_nerveMap_comp_of_app (F := 𝟭 _) hi.1 σA fun k ↦
          T.comp_mem _ _ (hTε k) (hT _ (hσ _))))
  · exact CobordismGeneral.Localisation.natEquiv_trans
      (natEquiv_nerveMap_comp_of_app hq.1 τB fun b ↦ hCi _ (V.comp_mem _ _ (hVη _) (hτ _)))
      (CobordismGeneral.Localisation.natEquiv_symm
        (natEquiv_nerveMap_comp_of_app (F := 𝟭 _) hq.1 σB fun b ↦
          W.comp_mem _ _ (hWη b) (hCi _ (hσ _))))

/-- **A localisation of K-flat complexes of quasi-coherent sheaves at quasi-isomorphisms is
equivalent to the derived infinity-category of quasi-coherent modules.** -/
theorem exists_isEquivalence_kFlat_derivedInfinityCategory [X.IsSeparated] [CompactSpace X]
    {D : SSet.{u + 1}} [Quasicategory D] {i : nerve (isKFlatQuasicoherent X).FullSubcategory ⟶ D}
    (hi : IsLocalizationAt (nerveEdges ((HomologicalComplex.quasiIso X.Modules (.up ℤ)).inverseImage
      (isKFlatQuasicoherent X).ι)) i) :
    ∃ e : D ⟶ derivedInfinityCategory (qcProp X).FullSubcategory, InfinityCat.IsEquivalence e := by
  obtain ⟨q, hq⟩ :=
    exists_isLocalizationAt_derivedInfinityCategory.{u} (qcProp X).FullSubcategory
  obtain ⟨n, V, hV₀, hcov₀⟩ := exists_finite_affine_cover X
  let V' : ULift.{u} (Fin n) → X.Opens := fun j ↦ V j.down
  have hcov : ⨆ j, V' j = ⊤ := top_le_iff.1 (hcov₀ ▸ iSup_le fun j ↦ le_iSup V' ⟨j⟩)
  have hV : ∀ j, IsAffineOpen (V' j) := fun j ↦ hV₀ j.down
  let C := ChainComplex.cochainComplexEquivalence (qcProp X).FullSubcategory
  let E := qcKFlatEquivalence X
  refine exists_isEquivalence_of_replacement C E (qcKFlat_kFlatReplacement hV)
    (fun K h ↦ qcKFlat_sectionsReplacement hV K h) (toSectionsReplacement hV)
    (kFlatReplacementToSections hV)
    (T := (HomologicalComplex.quasiIso X.Modules (.up ℤ)).inverseImage (isKFlatQuasicoherent X).ι)
    (W := HomologicalComplex.quasiIso (qcProp X).FullSubcategory (ComplexShape.down ℤ))
    (V := HomologicalComplex.quasiIso (qcProp X).FullSubcategory (ComplexShape.up ℤ))
    (fun k ↦ ?_) (fun a ↦ ?_) (fun _ _ φ h ↦ (quasiIso_qc_iff φ.hom).1 h)
    (fun _ _ φ h ↦ (quasiIso_qc_iff (E.inverse.map φ).hom).2 h) (fun K L φ h ↦ ?_)
    (fun M N φ h ↦ (quasiIso_cochainComplexEquivalence_functor_map_iff φ).2 h)
    (fun K L φ h ↦ ?_) (fun a ↦ ?_) (fun b ↦ ?_)
    (quasiIso_toSectionsReplacement hV hcov) (quasiIso_kFlatReplacementToSections hV) hi hq
  · have : IsIso (E.counitInv.app k).hom :=
      inferInstanceAs (IsIso ((isKFlatQuasicoherent X).ι.map (E.counitInv.app k)))
    change QuasiIso (E.counitInv.app k).hom
    infer_instance
  · have : IsIso (E.unitInv.app a).hom :=
      inferInstanceAs (IsIso ((qcKFlat X).ι.map (E.unitInv.app a)))
    change QuasiIso (E.unitInv.app a).hom
    infer_instance
  · refine (quasiIso_cochainComplexEquivalence_functor_map_iff _).1 ?_
    exact (quasiIso_iff_of_arrow_mk_iso _ _
      (Arrow.isoMk (C.counitIso.app K) (C.counitIso.app L)
        (C.counitIso.hom.naturality φ).symm)).2 h
  · have : QuasiIso φ := h
    exact quasiIso_map_kFlatReplacement hV hcov φ
  · change QuasiIso (C.counit.app a)
    infer_instance
  · change QuasiIso (C.unit.app b)
    infer_instance

/-- **The localisation of K-flat complexes of quasi-coherent sheaves is stable if the derived
infinity-category of quasi-coherent modules is.** -/
theorem isStableCategory_of_isLocalizationAt_kFlat [X.IsSeparated] [CompactSpace X]
    (hA : IsStableCategory (derivedInfinityCategory (qcProp X).FullSubcategory))
    {D : SSet.{u + 1}} [Quasicategory D] {i : nerve (isKFlatQuasicoherent X).FullSubcategory ⟶ D}
    (hi : IsLocalizationAt (nerveEdges ((HomologicalComplex.quasiIso X.Modules (.up ℤ)).inverseImage
      (isKFlatQuasicoherent X).ι)) i) : IsStableCategory D := by
  obtain ⟨e, -, -, g, h₁, h₂⟩ := exists_isEquivalence_kFlat_derivedInfinityCategory hi
  exact isStableCategory_of_isEquivalence (F := g)
    ⟨inferInstance, inferInstance, e, h₂.symm, h₁.symm⟩ hA

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules
