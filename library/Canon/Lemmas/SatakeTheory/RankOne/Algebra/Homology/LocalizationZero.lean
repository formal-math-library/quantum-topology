import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape
import Canon.Lemmas.SatakeTheory.RankOne.MicrolocalSheaf.Assembly.DerivedStalk

/-!
# Zero objects of localisations of complexes at quasi-isomorphisms

In any localisation of the cochain complexes of an abelian category at quasi-isomorphisms a
complex becomes zero exactly when it is acyclic. Hence functors of localisations that are induced
by exact functors detect zero objects as soon as the exact functors do.

## Main results

* `HomologicalComplex.isZero_obj_iff_acyclic_of_isLocalization`;
* `HomologicalComplex.isZero_of_isZero_localized`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

open CategoryTheory Limits

noncomputable section

namespace SatakeTheory.RankOne.HomologicalComplex

open _root_.HomologicalComplex

universe v v' u u'

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- A complex is zero in a localisation at quasi-isomorphisms exactly when it is acyclic. -/
theorem isZero_obj_iff_acyclic_of_isLocalization {D : Type*} [Category D]
    (G : CochainComplex A ℤ ⥤ D) [G.IsLocalization (quasiIso A (ComplexShape.up ℤ))]
    (K : CochainComplex A ℤ) : IsZero (G.obj K) ↔ K.Acyclic := by
  let : HasDerivedCategory A := HasDerivedCategory.standard A
  let E := Localization.uniq G DerivedCategory.Q (quasiIso A (ComplexShape.up ℤ))
  have : E.functor.IsEquivalence := E.isEquivalence_functor
  let e := (Localization.compUniqFunctor G DerivedCategory.Q
    (quasiIso A (ComplexShape.up ℤ))).app K
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (DerivedCategory.isZero_Q_obj_iff_exactAt K)
  · exact (IsZero.of_full_of_faithful_of_isZero E.inverse _
      (h.of_iso (E.unitIso.app _).symm)).of_iso e.symm
  · exact IsZero.of_full_of_faithful_of_isZero E.functor _ (h.of_iso e)

variable {ι : Type*} {B : ι → Type u'} [∀ i, Category.{v'} (B i)] [∀ i, Abelian (B i)]

/-- If exact functors detect acyclic complexes, the functors they induce between localisations at
quasi-isomorphisms detect zero objects. -/
theorem isZero_of_isZero_localized {D : Type*} [Category D]
    (G : CochainComplex A ℤ ⥤ D) [G.IsLocalization (quasiIso A (ComplexShape.up ℤ))]
    {D' : ι → Type*} [∀ i, Category (D' i)] (G' : ∀ i, CochainComplex (B i) ℤ ⥤ D' i)
    [∀ i, (G' i).IsLocalization (quasiIso (B i) (ComplexShape.up ℤ))]
    (F : ∀ i, CochainComplex A ℤ ⥤ CochainComplex (B i) ℤ) (H : ∀ i, D ⥤ D' i)
    (e : ∀ i, G ⋙ H i ≅ F i ⋙ G' i)
    (hF : ∀ K, (∀ i, ((F i).obj K).Acyclic) → K.Acyclic) {X : D}
    (hX : ∀ i, IsZero ((H i).obj X)) : IsZero X := by
  have : G.EssSurj := Localization.essSurj G (quasiIso A (ComplexShape.up ℤ))
  refine IsZero.of_iso ?_ (G.objObjPreimageIso X).symm
  refine (isZero_obj_iff_acyclic_of_isLocalization G _).2 (hF _ fun i => ?_)
  exact (isZero_obj_iff_acyclic_of_isLocalization (G' i) _).1
    ((hX i).of_iso (((e i).app _).symm ≪≫ (H i).mapIso (G.objObjPreimageIso X)))

end SatakeTheory.RankOne.HomologicalComplex
