import Canon.Lemmas.InfinityCat.PullbackCoproductClasses
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.NonzeroPart
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.SeparateClasses

/-!
# Tight incidences over tuples whose labels have one point as soon as they meet

Over such tuples the tight incidences are the classes of labels over algebras that are not zero.

## Main results

* `SatakeTheory.tightClassesIso`: tight incidences as classes.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement ClassicalLanglands CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {T : SSet.{u + 1}}
  {t : T ⟶ (operationTuples X).left}
  (ht : ∀ d : T _⦋0⦌, HasSeparatePoints X (OneLabel.tupleAt X (t.app _ d)))

/-- The classes over such tuples with values in nonzero algebras. -/
abbrev nonzeroClasses : (pullback t (classesOver X).hom).Subcomplex :=
  nonzeroPart (classPoint ht ≫ incidenceAlgebras X)

/-- Over a nonzero algebra the base at a class of labels is not empty. -/
theorem nonempty_base_class {y : pullback t (classesOver X).hom _⦋0⦌}
    (hy : y ∈ (nonzeroClasses ht).obj _) :
    Nonempty (pairBase X (incidentPair ((classPoint ht).app _ y))) :=
  (nontrivial_incidentRing_iff _).1 ((vertex_mem_fullSubcomplex_iff y).1 hy)

/-- Over a nonzero algebra the point at a class of labels is tight. -/
theorem isTight_classPoint {y : pullback t (classesOver X).hom _⦋0⦌}
    (hy : y ∈ (nonzeroClasses ht).obj _) : IsTight X (incidentPair ((classPoint ht).app _ y)) := by
  have h := nonempty_base_class ht hy
  have e := incidentPair_class ((toSeparateClasses ht).app _ y)
  exact (congrArg (IsTight X) e).mpr (@isTight_class _ _ _ _ _
    ((congrArg (fun p => Nonempty (pairBase X p)) e).mp h))

/-- The tight incidences at the classes of labels. -/
def tightPoint : (nonzeroClasses ht : SSet.{u + 1}) ⟶ (tightIncidences X : SSet.{u + 1}) :=
  SSet.Subcomplex.lift ((nonzeroClasses ht).ι ≫ classPoint ht)
    (range_le_fullSubcomplex _ fun y => isTight_classPoint ht y.2)

/-- The tight incidence at a class of labels is the point there. -/
@[reassoc]
theorem tightPoint_ι :
    tightPoint ht ≫ (tightIncidences X).ι = (nonzeroClasses ht).ι ≫ classPoint ht :=
  SSet.Subcomplex.lift_ι _ _

variable [IsSeparated X.hom]

/-- The class of the tight incidence at a class of labels is that class. -/
theorem tightPoint_class : tightPoint ht ≫ classOfTight X =
    (nonzeroClasses ht).ι ≫ pullback.snd t (classesOver X).hom := by
  have h : (tightPoint ht ≫ classOfTight X) ≫ (classesOver X).hom =
      ((nonzeroClasses ht).ι ≫ pullback.snd _ _) ≫ (classesOver X).hom := by
    rw [Category.assoc, classOfTight_hom, Category.assoc, ← pullback.condition, ← classPoint_hom ht,
      tightPoint_ι_assoc]
  refine (isDiscreteRightFibration_classesOver X).hom_ext h fun y => pullback_app_ext
    (ConcreteCategory.congr_hom (NatTrans.congr_app h _) y) (nerveEquiv.injective ?_)
  refine (classElement_tight _).trans ?_
  have h' := nonempty_base_class ht y.2
  have e := incidentPair_class ((toSeparateClasses ht).app _ y.1)
  exact tightClasses_class (h := (congrArg (fun p => Nonempty (pairBase X p)) e).mp h') e
    (isTight_classPoint ht y.2)

/-- The tight incidences over such tuples have classes over nonzero algebras. -/
theorem range_tightToClass : SSet.Subcomplex.range (tightToClass t) ≤ nonzeroClasses ht :=
  range_le_fullSubcomplex _ fun y => by
    obtain ⟨-, ⟨_, b, -⟩, -⟩ := (vertex_mem_fullSubcomplex_iff _).1
      ((pullback.snd t ((tightIncidences X).ι ≫ (operationIncidence X).hom)).app _ y).2
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (tightToClass_classPoint ht)
      (op ⦋0⦌)) y
    exact (congrArg (fun z => Nontrivial (incidentRing z)) e).mpr
      ((nontrivial_incidentRing_iff _).2 ⟨b⟩)

/-- **Tight incidences are classes of labels** over nonzero algebras, over tuples whose labels have
one point as soon as they meet. -/
def tightClassesIso : pullback t ((tightIncidences X).ι ≫ (operationIncidence X).hom) ≅
    (nonzeroClasses ht : SSet.{u + 1}) where
  hom := SSet.Subcomplex.lift (tightToClass t) (range_tightToClass ht)
  inv := pullback.lift ((nonzeroClasses ht).ι ≫ pullback.fst _ _) (tightPoint ht) (by
    rw [Category.assoc, ← classPoint_hom ht, tightPoint_ι_assoc])
  hom_inv_id := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, SSet.Subcomplex.lift_ι_assoc, Category.id_comp]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp, ← cancel_mono (tightIncidences X).ι,
        ← tightToClass_classPoint ht, Category.assoc]
      exact (congrArg (_ ≫ ·) (SSet.Subcomplex.lift_ι _ _)).trans
        (SSet.Subcomplex.lift_ι_assoc _ _ _)
  inv_hom_id := by
    rw [← cancel_mono (nonzeroClasses ht).ι, Category.assoc, SSet.Subcomplex.lift_ι,
      Category.id_comp]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc]
      exact (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (pullback.lift_fst _ _ _)
    · rw [Category.assoc]
      exact (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((pullback.lift_snd_assoc _ _ _ _).trans (tightPoint_class ht))

/-- The class of a tight incidence over such a tuple. -/
theorem tightClassesIso_hom_ι : (tightClassesIso ht).hom ≫ (nonzeroClasses ht).ι = tightToClass t :=
  SSet.Subcomplex.lift_ι _ (range_tightToClass ht)

end SatakeTheory
