import Canon.Lemmas.InfinityCat.Operators.Retract
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ExponentialCrystalExists
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusPullback
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Degrees
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ValueDegrees
import Canon.Lemmas.MainEquivalence.Exponential.Proofs.PointValue

/-!
# The degrees of crystals over a point

The degrees in which a crystal over the spectrum of the ground field has cohomology are those of a
homological functor, so long exact sequences apply to them.

## Main definitions

* `SatakeTheory.MainEquivalence.pointModule`: the cohomology in degree zero.

## Main results

* `SatakeTheory.MainEquivalence.pointDegrees_obj`: the degrees are those of this functor.
* `SatakeTheory.MainEquivalence.pointDegrees_eq_empty_iff`: a crystal without degrees is zero.
* `SatakeTheory.MainEquivalence.IsUnitIn.pointDegrees_eq`: the degree of a translate of the unit.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite DerivedGeometry LanglandsSpectral
  LanglandsStatement SatakeTheory.OneLabel
open SatakeTheory.CoarseFunctor.Joint (chartModule chartComplex isHomological_chartModule
  isZero_of_chartModule)
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap)
open DerivedGeometry.Prestack (QCoh)
open SSet (hoObj)
open scoped Simplicial

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]

/-- The ground field is smooth over itself. -/
theorem smooth_base : Algebra.Smooth k ((ClassicalPrestack.base k).p.obj (CommAlgCat.of k k)) :=
  inferInstanceAs (Algebra.Smooth k k)

attribute [local instance] smooth_base

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
  HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The cohomology in degree zero of a crystal over a point. -/
abbrev pointModule : StableHomotopy (Prestack.isStableCategory_qcoh
    (ClassicalPrestack.base k).deRham) ⥤ ModuleCat.{u} (differentialOperators k k) :=
  chartModule (X := ClassicalPrestack.base k) (CommAlgCat.of k k)

/-- Its shifts are its values on translates. -/
@[reducible] def pointShifts : (pointModule (k := k)).ShiftSequence ℤ :=
  Functor.ShiftSequence.tautological _ ℤ

attribute [local instance] pointShifts

/-- **The degrees of a crystal over a point** are those of a homological functor. -/
theorem pointDegrees_obj (M : StableHomotopy (Prestack.isStableCategory_qcoh
    (ClassicalPrestack.base k).deRham)) :
    pointDegrees ((toSheafColours _).obj M) = degrees pointModule M := by
  have : (toSheafColours (ClassicalPrestack.base k).deRham).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours _
  refine Set.ext fun n => ⟨fun ⟨M', ⟨e⟩, h⟩ => ?_, fun h => ⟨M, ⟨Iso.refl _⟩, h⟩⟩
  exact degrees_congr (F := pointModule (k := k))
    ((toSheafColours (ClassicalPrestack.base k).deRham).preimageIso e) ▸ h

/-- Isomorphic crystals have the same degrees. -/
theorem pointDegrees_congr {N N' : sheafColours (ClassicalPrestack.base k).deRham} (e : N ≅ N') :
    pointDegrees N = pointDegrees N' :=
  Set.ext fun _ => ⟨fun ⟨M, ⟨i⟩, h⟩ => ⟨M, ⟨i ≪≫ e⟩, h⟩, fun ⟨M, ⟨i⟩, h⟩ => ⟨M, ⟨i ≪≫ e.symm⟩, h⟩⟩

/-- **A crystal over a point is zero** when it has no cohomology. -/
theorem pointDegrees_eq_empty_iff {N : sheafColours (ClassicalPrestack.base k).deRham} :
    pointDegrees N = ∅ ↔ IsZero N := by
  have : (toSheafColours (ClassicalPrestack.base k).deRham).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours _
  let T := toSheafColours (ClassicalPrestack.base k).deRham
  let M : StableHomotopy (Prestack.isStableCategory_qcoh (ClassicalPrestack.base k).deRham) :=
    T.objPreimage N
  let i : T.obj M ≅ N := T.objObjPreimageIso N
  rw [← pointDegrees_congr i, pointDegrees_obj, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h => ?_, fun h n hn => hn ?_⟩
  · refine (IsZero.of_full_of_faithful_of_isZero T.inv _ (IsZero.of_iso ?_
      (T.asEquivalence.unitIso.app M).symm)).of_iso i.symm
    refine isZero_of_chartModule (X := ClassicalPrestack.base k) (ι := PUnit)
      (fun _ => CommAlgCat.of k k) (fun (R : CommAlgCat.{u} k) _ p => ⟨⟨⟩, R, 𝟙 R,
        ⟨CommAlgCat.ofHom (Algebra.ofId k R)⟩, ?_, ?_⟩) fun _ n => not_not.1 (h n)
    · exact RingHom.Smooth.id R
    · exact ⟨p, congrFun PrimeSpectrum.comap_id p⟩
  · have h' : IsZero M := IsZero.of_full_of_faithful_of_isZero T _ (h.of_iso i)
    have : (pointModule (k := k)).IsHomological :=
      isHomological_chartModule (X := ClassicalPrestack.base k) (CommAlgCat.of k k)
    exact Functor.map_isZero (pointModule (k := k))
      (Functor.map_isZero (shiftFunctor (StableHomotopy _) n) h')

/-- A crystal whose complex on a chart is a module has cohomology in one degree there. -/
theorem isZero_chartModule_iff {X : ClassicalPrestack k} (w : X.obj)
    [Algebra.Smooth k (X.p.obj w)] {M : StableHomotopy (Prestack.isStableCategory_qcoh X.deRham)}
    {L : ModuleCat.{u} (differentialOperators k (X.p.obj w))}
    (i : (chartComplex w).obj M ≅ (DerivedCategory.singleFunctor _ 0).obj L) (n : ℤ) :
    IsZero ((chartModule w).obj (M⟦n⟧)) ↔ n ≠ 0 ∨ IsZero L := by
  obtain ⟨d⟩ := CoarseFunctor.Joint.nonempty_chartModule_shift_iso w M n
  let H := DerivedCategory.homologyFunctor
    (ModuleCat.{u} (differentialOperators k (X.p.obj w))) n
  refine ((d ≪≫ H.mapIso i).isZero_iff).trans ?_
  rcases lt_trichotomy n 0 with h | rfl | h
  · exact iff_of_true (DerivedCategory.isZero_of_isGE _ 0 n h) (.inl h.ne)
  · simpa using ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app L).isZero_iff
  · exact iff_of_true (DerivedCategory.isZero_of_isLE _ 0 n h) (.inl h.ne')

/-- The unit has cohomology in degree zero only. -/
theorem degrees_pointModule {M : StableHomotopy (Prestack.isStableCategory_qcoh
    (ClassicalPrestack.base k).deRham)} (i : (toSheafColours _).obj M ≅ 𝟙_ _) :
    degrees pointModule M = {0} := by
  obtain ⟨e, he⟩ := exists_isExponentialCrystal (k := k)
  let χ : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory :=
    ClassicalPrestack.toFunctor (F := forget (CommAlgCat.{u} k))
      (fun R : CommAlgCat.{u} k => (0 : R))
      fun {_ _} f => map_zero ((ClassicalPrestack.base k).p.map f).hom
  have : (ClassicalPrestack.base k).p.IsEquivalence :=
    inferInstanceAs (𝟭 (CommAlgCat.{u} k)).IsEquivalence
  have : (toSheafColours (ClassicalPrestack.base k).deRham).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours _
  have : Subsingleton Ω[((ClassicalPrestack.base k).p.obj (CommAlgCat.of k k))⁄k] :=
    inferInstanceAs (Subsingleton Ω[k⁄k])
  obtain ⟨a⟩ := he.1.nonempty_iso_structureSheaf
    ((ClassicalPrestack.base k).trivialFibrations_deRham_proj fun R => ⟨R, rfl⟩) χ
  obtain ⟨b⟩ := InfinityCat.Operators.nonempty_objColour_iso_unit
    (C := sheafTensor (ClassicalPrestack.base k).deRham)
    ((Prestack.isUnitVertex_structureSheaf _).isUnitObject (sheafTensor _).isSymmetricMonoidal)
  obtain ⟨c⟩ := he.nonempty_chartComplex_iso χ (CommAlgCat.of k k)
    (n := 0) ⟨Fin.elim0, Module.Basis.empty _, fun i => i.elim0⟩
  let j : M ≅ SSet.hoObj ((Prestack.underlyingPullback (deRhamMap χ)).app _ e) :=
    (toSheafColours (ClassicalPrestack.base k).deRham).preimageIso (i ≪≫ b.symm) ≪≫ a.symm
  refine Set.ext fun n => ((isZero_chartModule_iff (X := ClassicalPrestack.base k)
    (CommAlgCat.of k k) ((chartComplex _).mapIso j ≪≫ c) n).not).trans ?_
  have hL : ¬ IsZero (twistedFunctions (k := k) (lineValue χ (CommAlgCat.of k k))) := fun h =>
    not_subsingleton k (ModuleCat.isZero_iff_subsingleton.1 h)
  simp [hL]

/-- **The unit in one degree.** -/
theorem IsUnitIn.pointDegrees_eq {n : ℤ} {N : sheafColours (ClassicalPrestack.base k).deRham}
    (h : IsUnitIn n N) : pointDegrees N = {n} := by
  obtain ⟨M, ⟨i⟩, ⟨j⟩⟩ := h
  have h := degrees_pointModule j
  refine (pointDegrees_congr i.symm).trans ((pointDegrees_obj M).trans (Set.ext fun m => ?_))
  have hm := Set.ext_iff.1 h (m - n)
  refine Iff.trans (not_congr (Iso.isZero_iff ((pointModule (k := k)).mapIso ?_))) (hm.trans ?_)
  · exact (shiftFunctorAdd' (StableHomotopy _) n (m - n) m (by lia)).app M
  · simp [sub_eq_zero]

end SatakeTheory.MainEquivalence

end
