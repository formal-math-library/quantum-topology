import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure
import Canon.Lemmas.MicrolocalSheaf.Assembly.DerivedStalk
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction
import Mathlib.CategoryTheory.ObjectProperty.EpiMono

/-!
# Small families of objects that detect zero in a derived category

In a Grothendieck abelian category the members of a class closed under subobjects are seen by a
small family in the class, the quotients of a separator that lie in it.  A map to the cycles of a
complex that is not zero on cohomology gives a nonzero map in the derived category.

## Main definitions and results

* `SatakeTheory.HasGenerators`: a small family detects zero objects of the derived category.
* `SatakeTheory.exists_single_hom_ne_zero`: maps from cohomology.
* `SatakeTheory.exists_small_family_of_mono`: the small family.
* `SatakeTheory.isIso_mapDerived_counit`: reflections by exact functors.
-/

universe w w' v u

noncomputable section

open CategoryTheory Limits DerivedCategory

namespace SatakeTheory

/-- An exact functor takes a complex to zero in the derived category exactly when it takes it to an
acyclic one. -/
theorem isZero_mapDerivedCategory_iff {A B : Type*} [Category* A] [Category* B] [Abelian A]
    [Abelian B] [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B] (G : A ⥤ B) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (K : CochainComplex A ℤ) :
    IsZero (G.mapDerivedCategory.obj (Q.obj K)) ↔ ((G.mapHomologicalComplex _).obj K).Acyclic :=
  ((G.mapDerivedCategoryFactors.app K).isZero_iff).trans (isZero_Q_obj_iff_exactAt _)

/-- A nonzero class of cohomology carried by a map from an object of the abelian category is seen by
a map in the derived category. -/
theorem exists_single_hom_ne_zero {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w'} C]
    (K : CochainComplex C ℤ) (n : ℤ) {A : C} (a : A ⟶ K.cycles n)
    (ha : a ≫ K.homologyπ n ≠ 0) :
    ∃ f : ((singleFunctor C 0).obj A)⟦-n⟧ ⟶ Q.obj K, f ≠ 0 := by
  let g : (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj A ⟶ K :=
    HomologicalComplex.mkHomFromSingle (a ≫ K.iCycles n) fun _ _ => by simp
  have hg : (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) n A).inv ≫
      HomologicalComplex.cyclesMap g n = a := by
    rw [← cancel_mono (K.iCycles n), Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles_assoc,
      HomologicalComplex.mkHomFromSingle_f, Iso.inv_hom_id_assoc]
  have h : Q.map g ≠ 0 := fun h => by
    have h₁ : HomologicalComplex.homologyMap g n = 0 := by
      refine (NatIso.naturality_1 (homologyFunctorFactors C n) g).symm.trans ?_
      rw [Functor.comp_map, h, Functor.map_zero, zero_comp, comp_zero]
      rfl
    refine ha ?_
    rw [← hg, Category.assoc, ← HomologicalComplex.homologyπ_naturality, h₁, comp_zero, comp_zero]
  let e : ((singleFunctor C 0).obj A)⟦-n⟧ ≅ Q.obj ((HomologicalComplex.single C _ n).obj A) :=
    ((singleFunctors C).shiftIso (-n) n 0 (by omega)).app A ≪≫ (singleFunctorIsoCompQ C n).app A
  exact ⟨e.hom ≫ Q.map g, fun h' => h ((cancel_epi e.hom).1 (h'.trans comp_zero.symm))⟩

/-- A small family of objects with a property detects the zero objects of the derived category. -/
def HasGenerators {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w'} C]
    (P : ObjectProperty C) : Prop :=
  ∃ (ι : Type u) (F : ι → C), (∀ i, P (F i)) ∧ ∀ K : DerivedCategory C,
    (∀ (i : ι) (n : ℤ) (f : ((singleFunctor C 0).obj (F i))⟦n⟧ ⟶ K), f = 0) → IsZero K

section

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

/-- A small family in a class closed under subobjects detects the maps from its members. -/
theorem exists_small_family_of_mono (P : ObjectProperty C) [P.IsClosedUnderSubobjects] :
    ∃ (ι : Type w) (F : ι → C), (∀ i, P (F i)) ∧
      ∀ {A B : C} (f : A ⟶ B), P A → f ≠ 0 → ∃ (i : ι) (a : F i ⟶ A), a ≫ f ≠ 0 := by
  let S := separator C
  let T := {Q : Subobject S // P (cokernel Q.arrow)}
  refine ⟨Shrink.{w} T, fun i => cokernel ((equivShrink T).symm i).1.arrow,
    fun i => ((equivShrink T).symm i).2, fun {A B} f hA hf => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : S ⟶ A, s ≫ f ≠ 0 := by
    by_contra! h
    exact hf ((isSeparator_def _).1 (isSeparator_separator C) _ _ fun s =>
      (h s).trans comp_zero.symm)
  let e : cokernel (Subobject.mk (kernel.ι s)).arrow ≅ cokernel (kernel.ι s) :=
    cokernelIsoOfEq (Subobject.underlyingIso_hom_comp_eq_mk _).symm ≪≫ cokernelEpiComp _ _
  let a := e.hom ≫ Abelian.factorThruCoimage s
  have hQ : P (cokernel (Subobject.mk (kernel.ι s)).arrow) :=
    P.prop_of_mono a hA
  refine ⟨equivShrink T ⟨_, hQ⟩, ?_⟩
  suffices ∀ t : T, t = ⟨_, hQ⟩ → ∃ a : cokernel t.1.arrow ⟶ A, a ≫ f ≠ 0 from
    this _ (Equiv.symm_apply_apply _ _)
  rintro _ rfl
  refine ⟨a, fun h => hs ?_⟩
  have h' : Abelian.factorThruCoimage s ≫ f = 0 := by
    rw [← cancel_epi e.hom, comp_zero, ← Category.assoc]
    exact h
  rw [← Abelian.coimage.fac s, Category.assoc, h', comp_zero]

end

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B] {G : A ⥤ B} {F : B ⥤ A}
  [G.Additive] [F.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] (adj : G ⊣ F)

/-- A fully faithful exact right adjoint is fully faithful on derived categories. -/
theorem isIso_mapDerived_counit [IsIso adj.counit] : IsIso adj.mapDerived.counit := by
  have (N : DerivedCategory B) : IsIso (adj.mapDerived.counit.app N) := by
    refine (NatTrans.isIso_app_iff_of_iso _ (DerivedCategory.Q.objObjPreimageIso N).symm).2 ?_
    have : IsIso (adj.mapComplexes.counit.app (DerivedCategory.Q.objPreimage N)) := by
      have (n : ℤ) : IsIso ((adj.mapComplexes.counit.app (DerivedCategory.Q.objPreimage N)).f n) :=
        inferInstanceAs (IsIso (adj.counit.app _))
      exact HomologicalComplex.Hom.isIso_of_components _
    unfold Adjunction.mapDerived
    rw [Adjunction.localization_counit_app]
    exact IsIso.comp_isIso' (Functor.map_isIso _ _) (IsIso.comp_isIso' inferInstance
      (Functor.map_isIso DerivedCategory.Q
        (adj.mapComplexes.counit.app (DerivedCategory.Q.objPreimage N))))
  exact NatIso.isIso_of_isIso_app _

end SatakeTheory

end
