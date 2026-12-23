import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.MarkedEvaluation
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.NearSections
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.OneLabel
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.MarkedArrows

/-!
# Values of sections near finite subsets at marks

A section near a finite subset of the points of a curve has a value at each mark in the subset.  It
lies over the value of the local system, and near the entries of a tuple it is the value at an
entry.

## Main definitions

* `MainEquivalence.markValue X W`: the value at a mark.
* `MainEquivalence.sectionValue`: the value of a section near a finite subset.

## Main results

* `MainEquivalence.sectionValue_comp`: it lies over the value of the local system.
* `MainEquivalence.comp_sectionValue`: it is the value at an entry of a tuple.
* `MainEquivalence.comp_sectionValue_localSystems`: the value of a local system.
-/

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsStatement FurtherNotions SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  SatakeTheory.Tori
open SatakeTheory.CoarseFunctor.SubsetFamily (chosenMarks markedSubsets)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The value of a point of `W_Ran` at a mark. -/
def markValue (W : Prestack k) : (spreads X W).obj (markedSubsets X PUnit) ⟶ W :=
  restrictToMarks X W PUnit ≫ entryValue X W PUnit.unit

/-- Values at marks commute with maps of targets. -/
theorem markValue_comp {W W' : Prestack k} (f : W ⟶ W') :
    markValue X W ≫ f = spreadOverMap X f (markedSubsets X PUnit) ≫ markValue X W' := by
  rw [markValue, Category.assoc, ← spreadMap_entryValue, ← Category.assoc,
    restrictToMarks_spreadMap, Category.assoc]
  rfl

/-- The value of a local system at a mark. -/
theorem familyEvaluation_markValue (B : Prestack k) :
    familyEvaluation X B (markedSubsets X PUnit) ≫ markValue X B =
      valueAtMark X (universalMap X B) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ entryValue X B PUnit.unit)
    (familyEvaluation_restrictToMarks X B PUnit)).trans ((Category.assoc _ _ _).trans
      ((congrArg (prod.map (𝟙 _) (markedRan.tuple X PUnit) ≫ ·)
        (restrictToTuple_entryValue X B PUnit.unit)).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ universalMap X B) (prodMap_of_comp _ rfl))))))

section Tuples

variable {K : Type u} [Finite K] [Nonempty K] (i : K)

/-- The value at an entry of a tuple. -/
theorem chosenMarks_markValue (W : Prestack k) : ((tuplesSpreadIso X W K).inv ≫
    (spreads X W).map (chosenMarks fun _ : PUnit => i)) ≫ markValue X W = entryValue X W i := by
  have h : ((tuplesSpreadIso X W K).inv ≫ (spreads X W).map (chosenMarks fun _ : PUnit => i)) ≫
      restrictToMarks X W PUnit = spreadDiagonal X W fun _ => i := by
    rw [Category.assoc, Iso.inv_comp_eq, ← map_relabel_comp_tuplesSpreadIso, restrictToMarks,
      ← Category.assoc, ← Functor.map_comp]
    rfl
  rw [markValue, ← Category.assoc, h]
  exact spreadDiagonal_entryValue X W (fun _ => i) PUnit.unit

/-- The value of a local system at one of distinct points. -/
theorem distinctMarked_valueAtMark (B : Prestack k) :
    prod.map (𝟙 _) (distinctMarked X K fun _ : PUnit => i) ≫ valueAtMark X (universalMap X B) =
      prod.map (𝟙 _) (distinctInclusion X K) ≫ restrictToTuple X B K ≫ entryValue X B i := by
  have h : distinctMarked X K (fun _ : PUnit => i) ≫ markedRan.tuple X PUnit ≫
      entryPoint X PUnit.unit = distinctInclusion X K ≫ entryPoint X i := by
    rw [distinctMarked, Category.assoc, ← Category.assoc (tupleMarked X _), tupleMarked_tuple,
      tuplesDiagonal_comp_entryPoint]
  refine Eq.trans ?_ (congrArg (prod.map (𝟙 _) (distinctInclusion X K) ≫ ·)
    (restrictToTuple_entryValue X B i).symm)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (· ≫ universalMap X B) ((prodMap_of_comp _ h).trans (prodMap_of_comp _ rfl).symm)

end Tuples

variable {B Z : Prestack k} {f : Z ⟶ B} (hf : SSet.leftFibrations (Hom.points f)) {S : Prestack k}
  {a : S ⟶ nearSections X hf} {p : S ⟶ prod (localSystems X B) (markedRan X PUnit)}
  (w : a ≫ nearSections.toBase X hf = p ≫ prod.map (𝟙 _) (markedRan.subset X PUnit))

include w in
/-- A section near a finite subset with a mark. -/
theorem nearSections_proj : (a ≫ strictPullback.snd _ _ _) ≫ ranSpreadProj X Z =
    (p ≫ prod.snd _ _) ≫ markedRan.subset X PUnit := by
  have h := (strictPullback.condition (ranEvaluation X B) (ranSpreadMap X f)
    (leftFibrations_ranSpreadMap X hf)).symm
  rw [← ranSpreadMap_proj X f, Category.assoc, reassoc_of% h, ranEvaluation_proj, Category.assoc,
    ← prod.map_snd (𝟙 (localSystems X B)), ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ prod.snd _ _) w

/-- **The value of a section** near a finite subset at a mark. -/
def sectionValue : S ⟶ Z :=
  spreadOver.lift (t := familyMap X (markedSubsets X PUnit).subset) (a ≫ strictPullback.snd _ _ _)
    (p ≫ prod.snd _ _) (nearSections_proj X hf w) ≫ markValue X Z

/-- The value of a section lies over that of the local system. -/
theorem sectionValue_comp : sectionValue X hf w ≫ f = p ≫ valueAtMark X (universalMap X B) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (markValue_comp X f)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ markValue X B) ?_).trans
      ((Category.assoc _ _ _).trans (congrArg (p ≫ ·) (familyEvaluation_markValue X B))))))
  refine spreadOver.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (spreadOverMap_toRan X f _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ranSpreadMap X f)
        (spreadOver.lift_toRan _ _ _)).trans ?_)))
    refine (Category.assoc _ _ _).trans ((congrArg (a ≫ ·)
      (strictPullback.condition _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ranEvaluation X B) w).trans ?_)))
    exact (Category.assoc _ _ _).trans ((congrArg (p ≫ ·)
      (familyEvaluation_marked_toRan X B).symm).trans (Category.assoc _ _ _).symm)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (spreadOverMap_toBase X f _)).trans
      ((spreadOver.lift_toBase _ _ _).trans ?_))
    exact (congrArg (p ≫ ·) (familyEvaluation_toBase X B (markedSubsets X PUnit)).symm).trans
      (Category.assoc _ _ _).symm

/-- **Near the entries of a tuple** the value at a mark is the value at an entry. -/
theorem comp_sectionValue {K : Type u} [Finite K] [Nonempty K] {R : Prestack k} {ρ : R ⟶ S}
    {x : R ⟶ spreadPrestack X Z K} (h₁ : ρ ≫ a ≫ strictPullback.snd _ _ _ = x ≫ spreadRange X Z K)
    {i : K} (h₂ : ρ ≫ p ≫ prod.snd _ _ =
      x ≫ spreadProj X Z K ≫ tupleMarked X fun _ : PUnit => i) :
    ρ ≫ sectionValue X hf w = x ≫ entryValue X Z i := by
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ markValue X Z) ?_)
    ((Category.assoc _ _ _).trans (congrArg (x ≫ ·) (chosenMarks_markValue X i Z))))
  refine spreadOver.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (ρ ≫ ·) (spreadOver.lift_toRan _ _ _)).trans
      (h₁.trans (Eq.trans (congrArg (x ≫ ·) ?_) (Category.assoc _ _ _).symm)))
    exact ((Category.assoc _ _ _).trans ((congrArg ((tuplesSpreadIso X Z K).inv ≫ ·)
      (spreads_map_toRan X Z (chosenMarks _) rfl)).trans (tuplesSpreadIso_inv_toRan X Z K))).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (ρ ≫ ·) (spreadOver.lift_toBase _ _ _)).trans
      (h₂.trans (Eq.trans (congrArg (x ≫ ·) ?_) (Category.assoc _ _ _).symm)))
    exact ((Category.assoc _ _ _).trans ((congrArg ((tuplesSpreadIso X Z K).inv ≫ ·)
      (spreadOver.shrink_toBase Z _ _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (tuplesSpreadIso_inv_toBase X Z K)).trans (Category.assoc _ _ _))))).symm

/-- **The value at a mark of a local system** with values in the family. -/
theorem comp_sectionValue_localSystems {y : prod (localSystems X Z) (markedRan X PUnit) ⟶ S}
    (h₁ : y ≫ a ≫ strictPullback.snd _ _ _ =
      prod.map (𝟙 _) (markedRan.subset X PUnit) ≫ ranEvaluation X Z)
    (h₂ : y ≫ p ≫ prod.snd _ _ = prod.snd _ _) :
    y ≫ sectionValue X hf w = valueAtMark X (universalMap X Z) := by
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ markValue X Z) ?_)
    (familyEvaluation_markValue X Z))
  refine spreadOver.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) (spreadOver.lift_toRan _ _ _)).trans
      (h₁.trans ?_))
    exact (familyEvaluation_marked_toRan X Z).symm
  · refine Eq.trans ?_ (familyEvaluation_toBase X Z (markedSubsets X PUnit)).symm
    refine (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) (spreadOver.lift_toBase _ _ _)).trans ?_)
    exact h₂

end MainEquivalence
