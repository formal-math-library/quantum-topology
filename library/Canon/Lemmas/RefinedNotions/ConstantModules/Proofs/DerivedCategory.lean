import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.DerivedModules
import Canon.Lemmas.InfinityCat.DerivedCategory.FibrantReplacement
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison
import Canon.Lemmas.InfinityCat.ReplacementAdjunction
import Canon.Models.FurtherTheory.DerivedInfinityCategory.Rectification
import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# The derived infinity-category of a ring as a localisation of the K-flat complexes

## Main results

* `RefinedNotions.ConstantModules.exists_isEquivalence_derivedInfinityCategory`: every localisation of
  the K-flat complexes at the quasi-isomorphisms is equivalent to the derived infinity-category, and
  the equivalence sends a complex to its fibrant replacement.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat ComplementaryLemmas.TensorComplexes
  CobordismGeneral.Localisation

noncomputable section

namespace RefinedNotions.ConstantModules

variable (A : Type u) [CommRing A]

/-- Reindexing keeps and reflects quasi-isomorphisms. -/
theorem quasiIso_inverse_map_iff {K L : CochainComplex (ModuleCat.{u} A) ℤ} (f : K ⟶ L) :
    QuasiIso ((ChainComplex.cochainComplexEquivalence (ModuleCat.{u} A)).inverse.map f) ↔
      QuasiIso f := by
  let e := ChainComplex.cochainComplexEquivalence (ModuleCat.{u} A)
  rw [← quasiIso_cochainComplexEquivalence_functor_map_iff]
  exact (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ)).arrow_mk_iso_iff
    (Arrow.isoMk (e.counitIso.app K) (e.counitIso.app L) (e.counit.naturality f).symm)

/-- A localisation of the chain complexes is one of the K-flat complexes. -/
theorem isLocalizationAt_kFlat_comp {D : SSet.{u + 1}} [Quasicategory D]
    {q : nerve (ChainComplex (ModuleCat.{u} A) ℤ) ⟶ D}
    (hq : IsLocalizationAt
      (nerveEdges (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.down ℤ))) q) :
    IsLocalizationAt (nerveEdges (kFlatQuasiIso A))
      (nerveMap ((kFlat A).ι ⋙ (ChainComplex.cochainComplexEquivalence (ModuleCat.{u} A)).inverse) ≫
        q) := by
  let e := ChainComplex.cochainComplexEquivalence (ModuleCat.{u} A)
  let S := CochainComplex.SemifreeResolution.functor A
  let a : S ⟶ 𝟭 _ := CochainComplex.SemifreeResolution.augmentation A
  have ha : ∀ K, QuasiIso (a.app K) := CochainComplex.SemifreeResolution.quasiIso_augmentation_app A
  have hres : ∀ {K L : CochainComplex (ModuleCat.{u} A) ℤ} (f : K ⟶ L), QuasiIso f →
      kFlatQuasiIso A ((kFlatResolution A).map f) := fun {K L} f hf => by
    have := ha K
    have := ha L
    have h : S.map f ≫ a.app L = a.app K ≫ f := a.naturality f
    have : QuasiIso (S.map f ≫ a.app L) := h ▸ (inferInstance : QuasiIso (a.app K ≫ f))
    exact (quasiIso_of_comp_right (S.map f) (a.app L) :)
  let τ : ((kFlat A).ι ⋙ e.inverse) ⋙ e.functor ⋙ kFlatResolution A ⟶ 𝟭 _ :=
    { app := fun K => ObjectProperty.homMk (a.app _ ≫ e.counit.app K.obj)
      naturality := fun K L f => by
        ext : 1
        have h : S.map (e.functor.map (e.inverse.map f.hom)) ≫ a.app _ ≫ e.counit.app L.obj =
            (a.app _ ≫ e.counit.app K.obj) ≫ f.hom := by
          rw [← Category.assoc, a.naturality, Category.assoc, Category.assoc]
          exact congrArg (a.app _ ≫ ·) (e.counit.naturality f.hom)
        exact h }
  let τ' : (e.functor ⋙ kFlatResolution A) ⋙ (kFlat A).ι ⋙ e.inverse ⟶ 𝟭 _ :=
    { app := fun K => e.inverse.map (a.app (e.functor.obj K)) ≫ e.unitInv.app K
      naturality := fun K L f => by
        have h : e.inverse.map (S.map (e.functor.map f)) ≫
            e.inverse.map (a.app (e.functor.obj L)) ≫ e.unitInv.app L =
              e.inverse.map (a.app (e.functor.obj K)) ≫ e.unitInv.app K ≫ f := by
          rw [← Category.assoc, ← e.inverse.map_comp, a.naturality, e.inverse.map_comp,
            Category.assoc]
          exact congrArg (e.inverse.map (a.app (e.functor.obj K)) ≫ ·) (e.unitInv.naturality f)
        exact h.trans (Category.assoc _ _ _).symm }
  refine isLocalizationAt_nerveMap_comp_of_zigzag hq ((kFlat A).ι ⋙ e.inverse)
    (e.functor ⋙ kFlatResolution A) (fun K L f hf => (quasiIso_inverse_map_iff A f.hom).2 hf)
    (fun K L f hf => hres _ ((quasiIso_cochainComplexEquivalence_functor_map_iff f).2 hf))
    (𝟙 _) τ (fun K => (kFlatQuasiIso A).id_mem K) (fun K => ?_)
    (𝟙 _) τ' (fun K => (HomologicalComplex.quasiIso _ _).id_mem K) (fun K => ?_)
  · have := ha ((e.inverse ⋙ e.functor).obj K.obj)
    exact (inferInstance : QuasiIso (a.app _ ≫ e.counit.app K.obj))
  · have := (quasiIso_inverse_map_iff A (a.app (e.functor.obj K))).2 (ha _)
    exact (inferInstance : QuasiIso (e.inverse.map (a.app (e.functor.obj K)) ≫ e.unitInv.app K))

variable {B : SSet.{u + 1}} [Quasicategory B]

/-- **The derived infinity-category is the localisation of the K-flat complexes** at the
quasi-isomorphisms, a complex going to its fibrant replacement. -/
theorem exists_isEquivalence_derivedInfinityCategory {l : nerve (kFlat A).FullSubcategory ⟶ B}
    (hl : IsLocalizationAt (nerveEdges (kFlatQuasiIso A)) l) :
    ∃ (E : B ⟶ derivedInfinityCategory (ModuleCat.{u} A))
      (F : (kFlat A).FullSubcategory ⥤ (IsFibrantComplex (ModuleCat.{u} A)).FullSubcategory)
      (η : (kFlat A).ι ⋙ (ChainComplex.cochainComplexEquivalence (ModuleCat.{u} A)).inverse ⟶
        F ⋙ (IsFibrantComplex (ModuleCat.{u} A)).ι),
      IsEquivalence E ∧ (∀ K, QuasiIso (η.app K)) ∧
        AreNaturallyEquivalent (l ≫ E) (nerveMap F ≫ derivedOfFibrant (ModuleCat.{u} A)) := by
  obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{u} (ModuleCat.{u} A)
  let β : 𝟭 (IsFibrantComplex (ModuleCat.{u} A)).FullSubcategory ⟶
      (IsFibrantComplex (ModuleCat.{u} A)).ι ⋙ R :=
    { app := fun X => ObjectProperty.homMk (η.app X.obj)
      naturality := fun X Y f => by ext : 1; exact η.naturality f.hom }
  have hq := isLocalizationAt_nerveMap_comp_of_deformation
    (isLocalizationAt_derivedOfFibrant (ModuleCat.{u} A)) R (IsFibrantComplex (ModuleCat.{u} A)).ι
    (fun X Y f hf => by
      have := (hη X).2
      have := (hη Y).2
      have : QuasiIso f := hf
      have h : f ≫ η.app Y = η.app X ≫ (R.map f).hom := η.naturality f
      have : QuasiIso (η.app X ≫ (R.map f).hom) := h ▸ inferInstance
      exact (quasiIso_of_comp_left (η.app X) (R.map f).hom :))
    (fun _ _ _ h => h) η (fun M => (hη M).2) β (fun X => (hη X.obj).2)
  have : Quasicategory (derivedInfinityCategory (ModuleCat.{u} A)) := inferInstance
  obtain ⟨E, hE, hlE⟩ := exists_isEquivalence_of_isLocalizationAt hl
    (isLocalizationAt_kFlat_comp A hq)
  exact ⟨E, ((kFlat A).ι ⋙ (ChainComplex.cochainComplexEquivalence (ModuleCat.{u} A)).inverse) ⋙ R,
    Functor.whiskerLeft ((kFlat A).ι ⋙
      (ChainComplex.cochainComplexEquivalence (ModuleCat.{u} A)).inverse) η, hE,
    fun K => (hη _).2, areNaturallyEquivalent_of_natEquiv hlE⟩

end RefinedNotions.ConstantModules
