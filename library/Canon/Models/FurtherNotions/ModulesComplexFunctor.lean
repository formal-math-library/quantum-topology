import Canon.Lemmas.Algebra.SimplicialModules.ConstantRing
import Canon.Lemmas.DerivedGeometry.SimplicialModules.FreeComplex
import Canon.Lemmas.FurtherTheory.DerivedGeometry.SimplicialModules.MemberLocalisation
import Canon.Lemmas.InfinityCat.DerivedCategory.HomotopyCategory
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison
import Canon.Lemmas.InfinityCat.UnitVertexUnique
import Canon.Models.FurtherTheory.DerivedInfinityCategory.ChainLocalization
import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# Modules over an ordinary ring are complexes

The modules over a commutative algebra, taken as a constant simplicial algebra, are the derived
infinity-category of the algebra, in such a way that the unit is the algebra in degree zero.

## Main results

* `FurtherTheory.SimplicialModules.exists_isEquivalence_derived_unit`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.FurtherTheory SimplicialDifferential
  DerivedGeometry.SimplicialModuleTuple CobordismGeneral.Localisation InfinityCat.DerivedHo

noncomputable section

namespace FurtherTheory.SimplicialModules

variable {k : Type u} [CommRing k] (R : CommAlgCat.{u} k)

/-- The constant simplicial module of rank one is the unit. -/
def constantModuleUnitIso (S : CommRingCat.{u}) : (constantModules S).obj (ModuleCat.of S S) ≅
    PresheafOfModules.unit (constantRing S ⋙ forget₂ CommRingCat RingCat) where
  hom := PresheafOfModules.homMk { app := fun _ => 𝟙 _ } fun _ _ _ => rfl
  inv := PresheafOfModules.homMk { app := fun _ => 𝟙 _ } fun _ _ _ => rfl

/-- The constant complex of the ring in degree zero is the unit in degree zero. -/
def constantComplexUnitIso (S : CommRingCat.{u}) :
    (constantComplexes S).obj ((HomologicalComplex.single (ModuleCat.{u} S)
      (ComplexShape.down ℤ) 0).obj (ModuleCat.of S S)) ≅
      (HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj
        (PresheafOfModules.unit (constantRing S ⋙ forget₂ CommRingCat RingCat)) :=
  (HomologicalComplex.singleMapHomologicalComplex (constantModules S)
    (ComplexShape.down ℤ) 0).app _ ≪≫
      (HomologicalComplex.single _ (ComplexShape.down ℤ) 0).mapIso (constantModuleUnitIso S)

/-- **The modules over an ordinary algebra are its derived infinity-category**, and the unit goes to
the algebra in degree zero. -/
theorem exists_isEquivalence_derived_unit :
    ∃ T : (underlying (familyFibreProj (simplicialModuleFamilyProj k)
        (nerveEquiv.symm ((Functor.const SimplexCategoryᵒᵖ).obj R))) : SSet.{u + 1}) ⟶
          derivedInfinityCategory (ModuleCat.{u} R),
      IsEquivalence T ∧ ∀ x, IsUnitVertex (familyFibreProj (simplicialModuleFamilyProj k)
          (nerveEquiv.symm ((Functor.const SimplexCategoryᵒᵖ).obj R))) x.1 →
        ∀ n, Nonempty ((derivedUnderlying _ (T.app _ x)).homology n ≅
          ((HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj
            (ModuleCat.of R R)).homology n) := by
  let B := (Functor.const SimplexCategoryᵒᵖ).obj R
  obtain ⟨hqc, e, hl, hz⟩ := exists_isLocalizationAt_member B
  obtain ⟨F, η, hη⟩ := exists_functorial_fibrant_replacement.{u} (ModuleCat.{u} R)
  let q : nerve (ChainComplex (ModuleCat.{u} R) ℤ) ⟶ derivedInfinityCategory (ModuleCat.{u} R) :=
    nerveMap F ≫ derivedOfFibrant (ModuleCat.{u} R)
  have hloc := isLocalizationAt_derivedOfFibrant (ModuleCat.{u} R)
  have hq : IsLocalizationAt
      (nerveEdges (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.down ℤ))) q := by
    let β : 𝟭 (IsFibrantComplex (ModuleCat.{u} R)).FullSubcategory ⟶
        (IsFibrantComplex (ModuleCat.{u} R)).ι ⋙ F :=
      { app := fun X ↦ ObjectProperty.homMk (η.app X.obj)
        naturality := fun X Y f ↦ by ext : 1; exact η.naturality f.hom }
    refine isLocalizationAt_nerveMap_comp_of_deformation hloc F
      (IsFibrantComplex (ModuleCat.{u} R)).ι (fun X Y f hf => ?_) (fun _ _ _ h ↦ h) η
        (fun M ↦ (hη M).2) β (fun X ↦ (hη X.obj).2)
    have := (hη X).2
    have := (hη Y).2
    have : QuasiIso f := hf
    have h : f ≫ η.app Y = η.app X ≫ (F.map f).hom := η.naturality f
    have : QuasiIso (η.app X ≫ (F.map f).hom) := h ▸ inferInstance
    exact (quasiIso_of_comp_left (η.app X) (F.map f).hom :)
  have hhom : ∀ (M : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℤ), Nonempty ((derivedUnderlying
      (ModuleCat.{u} R) (q.app _ (ComposableArrows.mk₀ M))).homology n ≅ M.homology n) :=
    fun M n =>
      have : QuasiIso (η.app M) := (hη M).2
      have := (quasiIsoAt_iff_isIso_homologyMap (η.app M) n).1 inferInstance
      ⟨(@asIso _ _ _ _ (HomologicalComplex.homologyMap (η.app M) n) this).symm⟩
  have : Quasicategory (derivedInfinityCategory (ModuleCat.{u} R)) := inferInstance
  obtain ⟨T, hT, hTq⟩ := exists_isEquivalence_of_isLocalizationAt
    (isLocalizationAt_nerveMap_constantComplexes_comp (R := CommRingCat.of R)
      (isLocalizationAt_nerveMap_fibreResolution_comp _ hl)) hq
  refine ⟨T, hT, fun x hx n => ?_⟩
  let loc := nerveMap (fibreResolution B) ≫ fibreUnit B ≫ e.hom
  let K := (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.down ℤ) 0).obj
    (ModuleCat.of R R)
  have hloc' := isLocalizationAt_nerveMap_fibreResolution_comp _ hl
  let i := constantComplexUnitIso (CommRingCat.of R)
  have hi : totalQuasiIsos (constantRing (CommRingCat.of R)) i.hom :=
    quasiIso_le_totalQuasiIsos _ (inferInstance : QuasiIso i.hom)
  obtain ⟨a⟩ := nonempty_hoIso_of_edge ((nerve.edgeMk i.hom).map loc)
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' ((nerve.edgeMk i.hom).map loc).edge) rfl
      (isInvertibleEdge_mk' (hloc'.1 (nerve.edgeMk i.hom).edge hi)))
  obtain ⟨b⟩ := nonempty_iso_fibreResolution_unit B hl
  obtain ⟨c⟩ := hz.nonempty_iso ((isCoCartesianFamily_simplicialModuleFamilyProj k).2 _) hx
  obtain ⟨d⟩ := vertexIso_app_of_areNaturallyEquivalent (areNaturallyEquivalent_of_natEquiv hTq)
    (ComposableArrows.mk₀ K)
  have hK : (nerveMap (constantComplexes (CommRingCat.of R))).app (op ⦋0⦌)
      (ComposableArrows.mk₀ K) = nerveEquiv.symm ((constantComplexes (CommRingCat.of R)).obj K) :=
    ComposableArrows.ext₀ rfl
  have m : hoObj (T.app _ x) ≅ hoObj (q.app _ (ComposableArrows.mk₀ K)) :=
    (SSet.hoFunctor.map T).toFunctor.mapIso (c.symm ≪≫ b.symm ≪≫ a.symm) ≪≫
      eqToIso (congrArg (fun v => hoObj (T.app _ (loc.app _ v))) hK.symm) ≪≫ d
  exact ⟨(nonempty_homology_iso ⟨m⟩ n).some ≪≫ (hhom K n).some⟩

end FurtherTheory.SimplicialModules

end
