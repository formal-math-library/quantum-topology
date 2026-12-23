import Canon.Lemmas.DerivedGeometry.DGModule.DerivedEquivalence
import Canon.Lemmas.DerivedGeometry.DGModule.DiscreteColimits
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationModulePowers
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleNerve
import Canon.Lemmas.DerivedGeometry.FlatDescent.DegreeZeroFlat
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.DerivedGeometry.QCohPointValues
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.ConstantAlgebras
import Canon.Lemmas.InfinityCat.CorepresentedFibreProduct
import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Canon.Lemmas.InfinityCat.LocalizationInverse
import Canon.Lemmas.InfinityCat.StronglyInitialEquivalence
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence
import Canon.Models.FurtherTheory.QCAffine.SemifreeModules
import Canon.Models.FurtherTheory.QCAffine.Spectra
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic

/-!
# Sheaves by simplicial algebras and by dg algebras

Over a field of characteristic zero quasi-coherent sheaves are also defined by semifree dg algebras
and their modules.  On the spectrum of an ordinary algebra both definitions give its derived
infinity-category.

## Main results

* `FurtherTheory.QCAffine.exists_isEquivalence_derivedInfinityCategory_of_equivalence`
* `FurtherTheory.QCAffine.exists_isEquivalence_qc_qcoh`
-/

universe v u

open CategoryTheory Limits Simplicial Opposite SSet SimplicialCategory InfinityCat DerivedGeometry
  DerivedGeometry.Prestack

noncomputable section

namespace FurtherTheory.QCAffine

section

variable {A B : Type u} [Category.{v} A] [Category.{v} B] [Abelian A] [Abelian B]

/-- A natural isomorphism from an additive endofunctor to the identity, on complexes. -/
def complexesToId {F : A ⥤ A} [F.Additive] (e : F ≅ 𝟭 A) :
    F.mapHomologicalComplex (ComplexShape.down ℤ) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun K => HomologicalComplex.Hom.isoOfComponents (fun n => e.app (K.X n))
    fun i j _ => (e.hom.naturality (K.d i j)).symm)
    fun f => HomologicalComplex.hom_ext _ _ fun n => e.hom.naturality (f.f n)

/-- An additive endofunctor isomorphic to the identity acts trivially on the derived
infinity-category. -/
theorem natEquiv_mapHomologicalComplex {F : A ⥤ A} [F.Additive] (e : F ≅ 𝟭 A) {L : SSet.{max u v}}
    [Quasicategory L] {i : nerve (ChainComplex A ℤ) ⟶ L}
    (hi : ∀ e, nerveEdges (HomologicalComplex.quasiIso A (ComplexShape.down ℤ)) e →
      L.IsInvertibleEdge (i.app _ e)) :
    NatEquiv (nerveMap (F.mapHomologicalComplex (ComplexShape.down ℤ)) ≫ i) i := by
  have h := natEquiv_nerveMap_comp_of_app hi (complexesToId e).hom fun K =>
    (inferInstance : QuasiIso ((complexesToId e).hom.app K))
  exact h

/-- **Equivalent abelian categories have equivalent derived infinity-categories.** -/
theorem exists_isEquivalence_derivedInfinityCategory_of_equivalence [IsGrothendieckAbelian.{v} A]
    [IsGrothendieckAbelian.{v} B] (Φ : A ≌ B) [Φ.functor.Additive] :
    ∃ e : derivedInfinityCategory A ⟶ derivedInfinityCategory B, IsEquivalence e := by
  have := quasicategory_derivedInfinityCategory A
  have := quasicategory_derivedInfinityCategory B
  have : Φ.inverse.Additive := Φ.inverse_additive
  obtain ⟨i, hi⟩ := exists_isLocalizationAt_derivedInfinityCategory.{v} A
  obtain ⟨j, hj⟩ := exists_isLocalizationAt_derivedInfinityCategory.{v} B
  let r : ChainComplex A ℤ ⥤ ChainComplex B ℤ := Φ.functor.mapHomologicalComplex _
  let s : ChainComplex B ℤ ⥤ ChainComplex A ℤ := Φ.inverse.mapHomologicalComplex _
  have h₁ : NatEquiv (nerveMap (r ⋙ s) ≫ i) i :=
    natEquiv_mapHomologicalComplex Φ.unitIso.symm hi.1
  have h₂ : NatEquiv (nerveMap (s ⋙ r) ≫ j) j := natEquiv_mapHomologicalComplex Φ.counitIso hj.1
  have hr : ∀ ⦃X Y : ChainComplex A ℤ⦄ (f : X ⟶ Y), QuasiIso f → QuasiIso (r.map f) :=
    fun X Y f _ => inferInstance
  have hs : ∀ ⦃X Y : ChainComplex B ℤ⦄ (f : X ⟶ Y), QuasiIso f → QuasiIso (s.map f) :=
    fun X Y f _ => inferInstance
  obtain ⟨e, he, -⟩ := exists_isEquivalence_of_inverse_functors hi hj r s hr hs h₁ h₂
  exact ⟨e, he⟩

end

section

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The modules over a dg algebra with homology in degree zero alone are the derived
infinity-category of that homology. -/
theorem exists_isEquivalence_moduleCategory
    (hR : ∀ i : ℤ, i ≠ 0 → (DGModule.self R.1.obj).HomologyVanishes i) :
    ∃ E : moduleCategory R ⟶
        derivedInfinityCategory (ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1)),
      IsEquivalence E := by
  obtain ⟨q, hq⟩ := exists_isLocalizationAt_derivedInfinityCategory.{u}
    (ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1))
  obtain ⟨E, hE, -⟩ := exists_isEquivalence_zeroBaseChange R.2.deg_eq_bot hR
    isLocalizationAt_semifreeModules hq
  exact ⟨_, hE.iso_comp_iso (moduleNerveIso R).symm (Iso.refl _)⟩

end

variable {k : Type u} [Field k] [CharZero k]

/-- The resolution of an algebra has homology in degree zero alone. -/
theorem homologyVanishes_resolvedObj (R : CommAlgCat.{u} k) (i : ℤ) (hi : i ≠ 0) :
    (DGModule.self (resolvedObj k R).1.obj).HomologyVanishes i := fun x hx => by
  rcases lt_or_gt_of_ne hi with h | h
  · rw [show x = 0 from (Submodule.eq_bot_iff _).1 ((resolvedObj k R).2.deg_eq_bot i h) x hx.1]
    exact zero_mem _
  · lift i to ℕ using h.le
    exact mem_homogeneousBoundaries_resolvedAlgebras k R (by omega) ⟨x, hx⟩

/-- The spectrum of an ordinary algebra has an initial point presented by a dg algebra that
resolves it. -/
theorem exists_dgPoint_specOf (R : CommAlgCat.{u} k) :
    ∃ y : (dgPoints (specOf ((Functor.const SimplexCategoryᵒᵖ).obj R)) : SSet.{u + 1}) _⦋0⦌,
      IsStronglyInitial y ∧ (dgPoints.algebra _).app _ y = algebraVertex (resolvedObj k R) := by
  have := animatedAlgebras.quasicategory k
  let Y := specOf ((Functor.const SimplexCategoryᵒᵖ).obj R)
  obtain ⟨e, he⟩ := ((areNaturallyEquivalent_resolvedPoints_toAnimated (k := k)).trans
    (areNaturallyEquivalent_ofAlgebraFunctor_const k)).exists_edge (nerveEquiv.symm R)
  obtain ⟨I⟩ := he.nonempty_invStruct
  obtain ⟨x, -, hx, hx', -⟩ := Y.property.exists_isStronglyInitial_of_invertible
    (AffineOpenPoints.isStronglyInitial_identityPoint _) (Spec.proj_identityPoint _) I.inv
      ⟨⟨e, I.invHomId, I.homInvId⟩⟩
  have hR : (resolvedPoints k).app (op ⦋0⦌) (nerveEquiv.symm R) = algebraVertex (resolvedObj k R) :=
    congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app _) (ComposableArrows.ext₀ rfl)
  have hY :=
    isEquivalence_dgPoints_fst (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) Y
  exact ⟨⟨(x, (resolvedPoints k).app (op ⦋0⦌) (nerveEquiv.symm R)), hx'⟩,
    hY.isStronglyInitial_of_app hx, hR⟩

/-- **On the spectrum of an ordinary algebra over a field of characteristic zero the sheaves given
by simplicial algebras and by dg algebras are equivalent.** -/
theorem exists_isEquivalence_qc_qcoh (R : CommAlgCat.{u} k) :
    ∃ e : (QC (specOf ((Functor.const SimplexCategoryᵒᵖ).obj R)) : SSet.{u + 1}) ⟶
      QCoh (specOf ((Functor.const SimplexCategoryᵒᵖ).obj R)), IsEquivalence e := by
  obtain ⟨y, hy, hR⟩ := exists_dgPoint_specOf R
  obtain ⟨e₁, he₁⟩ := exists_isEquivalence_derivedInfinityCategory (R := R)
    (isEquivalence_qcEvaluation_spec ((Functor.const SimplexCategoryᵒᵖ).obj R)) rfl
  obtain ⟨e₂, he₂⟩ := exists_isEquivalence_moduleCategory (R := resolvedObj k R)
    (homologyVanishes_resolvedObj R)
  obtain ⟨e₃, he₃⟩ := exists_isEquivalence_derivedInfinityCategory_of_equivalence
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (resolvedZeroHomologyEquiv R))
  have he₀ := isEquivalence_pointValue (isCoCartesianFibration_moduleFamilyProj k) hR hy
  obtain ⟨h, h', g, hg, hg'⟩ := he₀.comp he₂
  exact ⟨e₁ ≫ e₃ ≫ g, he₁.comp (he₃.comp ⟨h', h, _, hg'.symm, hg.symm⟩)⟩

end FurtherTheory.QCAffine

end
