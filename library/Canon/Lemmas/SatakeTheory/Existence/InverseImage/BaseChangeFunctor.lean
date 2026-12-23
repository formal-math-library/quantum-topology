import Canon.Lemmas.Algebra.Homology.KFlatQuasiIso
import Canon.Lemmas.RingTheory.BaseChangeMap

/-!
# Functors that are base changes of each other

Let `E` and `E'` be additive functors to modules over `R` and over `S`, with a natural semilinear
map from `E` to `E'` along `φ : R →+* S`.  On complexes where this map is a base change the functor
`E'` keeps K-flatness and quasi-isomorphisms of K-flat complexes from `E`.

## Main results

* `SatakeTheory.isKFlat_of_isBaseChangeMap`, `SatakeTheory.quasiIso_of_isBaseChangeMap`.
-/

noncomputable section

universe u

open CategoryTheory

namespace SatakeTheory

variable {C : Type*} [Category* C] {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S}
  {E : C ⥤ ModuleCat.{u} R} {E' : C ⥤ ModuleCat.{u} S} (τ : E ⟶ E' ⋙ ModuleCat.restrictScalars φ)

/-- A component of a natural semilinear map. -/
def semilinearApp (M : C) : E.obj M →+ E'.obj M :=
  (τ.app M).hom.toAddMonoidHom

/-- The linear maps out of the extension of scalars given by a natural semilinear map. -/
def extendedTrans : E ⋙ ModuleCat.extendScalars φ ⟶ E' :=
  Functor.whiskerRight τ (ModuleCat.extendScalars φ) ≫
    Functor.whiskerLeft E' (ModuleCat.extendRestrictScalarsAdj φ).counit

theorem isIso_extendedTrans_app {M : C} (h : φ.IsBaseChangeMap (semilinearApp τ M)) :
    IsIso ((extendedTrans τ).app M) :=
  (ConcreteCategory.isIso_iff_bijective _).2 <|
    (ModuleCat.isBaseChangeMap_tmul φ (E.obj M)).bijective_of_comp h ((extendedTrans τ).app M).hom
      fun x => congr($(((ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _).apply_symm_apply
        (τ.app M)) x)

variable [Preadditive C] [E.Additive] [E'.Additive]

/-- On a complex where a natural semilinear map is a base change, the extension of scalars. -/
def extendedComplexIso {K : CochainComplex C ℤ}
    (h : ∀ n, φ.IsBaseChangeMap (semilinearApp τ (K.X n))) :
    CochainComplex.extend φ ((E.mapHomologicalComplex _).obj K) ≅
      (E'.mapHomologicalComplex _).obj K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => @asIso _ _ _ _ _ (isIso_extendedTrans_app τ (h n)))
    fun i j _ => ((extendedTrans τ).naturality (K.d i j)).symm

include τ in
/-- **K-flatness passes to base changes.** -/
theorem isKFlat_of_isBaseChangeMap {K : CochainComplex C ℤ}
    (h : ∀ n, φ.IsBaseChangeMap (semilinearApp τ (K.X n)))
    (hK : CochainComplex.IsKFlat ((E.mapHomologicalComplex _).obj K)) :
    CochainComplex.IsKFlat ((E'.mapHomologicalComplex _).obj K) :=
  (hK.extendScalars φ).of_iso (extendedComplexIso τ h)

include τ in
/-- **Quasi-isomorphisms of K-flat complexes pass to base changes.** -/
theorem quasiIso_of_isBaseChangeMap {K L : CochainComplex C ℤ} (a : K ⟶ L)
    (h : ∀ n, φ.IsBaseChangeMap (semilinearApp τ (K.X n)))
    (h' : ∀ n, φ.IsBaseChangeMap (semilinearApp τ (L.X n)))
    (hK : CochainComplex.IsKFlat ((E.mapHomologicalComplex _).obj K))
    (hL : CochainComplex.IsKFlat ((E.mapHomologicalComplex _).obj L))
    [QuasiIso ((E.mapHomologicalComplex (ComplexShape.up ℤ)).map a)] :
    QuasiIso ((E'.mapHomologicalComplex (ComplexShape.up ℤ)).map a) :=
  (quasiIso_iff_of_arrow_mk_iso (((ModuleCat.extendScalars φ).mapHomologicalComplex _).map
      ((E.mapHomologicalComplex (ComplexShape.up ℤ)).map a))
    ((E'.mapHomologicalComplex (ComplexShape.up ℤ)).map a)
    (Arrow.isoMk (extendedComplexIso τ h) (extendedComplexIso τ h')
      (HomologicalComplex.hom_ext _ _ fun n => ((extendedTrans τ).naturality (a.f n)).symm))).1
        (hK.quasiIso_extendScalars φ hL _)

end SatakeTheory
