import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationLeft
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.PointValue
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Tuples
import Canon.Lemmas.SatakeTheory.Tori.Characters.Entries

/-!
# Values at the entries of tuples

A point of `W_{X^ι}` has a value in `W` at each entry of its tuple.  This is its value at a marked
point of a finite subset, for the family of the sets of entries of tuples.

## Main results

* `SatakeTheory.CoarseFunctor.tuplesSpreadIso_hom_entryValue`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits InfinityCat InfinityCat.mappingFibration
  DerivedGeometry LanglandsSpectral LanglandsStatement FurtherNotions SSet.ArrowRetraction
  SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

/-- The value at a marked point is the evaluation there. -/
theorem markTriple_graphValues_eq {K : SSet.{u + 1}} {τ : K ⟶ (Prestack.ranSpace X).points}
    {f : K ⟶ (ranSpread X W).points} (hf : f ≫ Prestack.Hom.points (ranSpreadProj X W) = τ)
    {e : K ⟶ (ranIncidence X).left} (he : e ≫ (ranIncidence X).hom = τ) :
    markTriple e he ≫ graphValues f hf =
      pullback.lift f e (hf.trans he.symm) ≫
        evalMap (ranIncidence X) (targetOverRan X W) ≫ pullback.fst _ _ := by
  let F : Over.mk τ ⟶ mappingFibration (ranIncidence X) (targetOverRan X W) := Over.homMk f hf
  have h₁ : markTriple e he = pullback.lift (𝟙 K) e ((Category.id_comp _).trans he.symm) ≫
      constTriple τ (ranIncidence X).hom := by
    refine triples_ext ?_ ?_ ?_
    · rw [markTriple_point, Category.assoc, constTriple_point, pullback.lift_fst]
    · rw [markTriple_arrow, Category.assoc, constTriple_arrow, pullback.lift_fst_assoc,
        Category.id_comp]
    · rw [markTriple_end, Category.assoc, constTriple_end, pullback.lift_snd]
  have h₂ : constTriple τ (ranIncidence X).hom ≫ adjunctMap F = (uncurry F).left :=
    constTriple_adjunctMap F
  rw [h₁]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ pullback.fst _ _) h₂))).trans ?_)
  refine ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm).trans
    (congrArg (· ≫ _) (pullback.hom_ext ?_ ?_))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    exact (pullback.lift_fst_assoc _ _ _ _).trans ((Category.id_comp _).trans
      (pullback.lift_fst _ _ _).symm)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm

variable (X W) (ι : Type u) [Finite ι] [Nonempty ι] (i : ι)

/-- The entry of a tuple. -/
def markedEntry : (SubsetFamily.tuples X ι).index ⟶ Prestack.algebraPoints X where
  app _ := ↾fun y => y i

theorem markedEntry_mem (R) (n : (SubsetFamily.tuples X ι).index.obj R) :
    (markedEntry X ι i).app R n ∈ ((SubsetFamily.tuples X ι).subset.app R n).1 :=
  ⟨i, rfl⟩

/-- The incidence at an entry, for the set of entries. -/
theorem entrySection_incidenceRange : entrySection X i ≫ incidenceRange X ι =
    Prestack.Hom.points ((tuplesMarks X ι).hom ≫
      (functorDeRham k).map (markedIndex _ (markedEntry X ι i) (markedEntry_mem X ι i))) := by
  let β : marks (Prestack.algebraPoints X) ι ⟶ (markedTuples X ι).toFunctor :=
    { app _ := ↾fun y => ⟨(y, fun _ => y i), fun _ =>
        ⟨i, congrArg (_ ≫ ·) (Category.id_comp _).symm⟩⟩
      naturality _ _ _ := rfl }
  have h := congrArg CommaMorphism.left (elementsToDeRham_naturality (tupleMarks X ι).hom
    (incidenceMarks X ι).hom (entryIncidence X i) β rfl)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Prestack.Hom.points
    ((functorDeRham k).map (rangeMarked X ι))) h).trans ((Category.assoc _ _ _).trans ?_))
  exact congrArg (_ ≫ ·) (congrArg Prestack.Hom.points
    ((functorDeRham k).map_comp β (rangeMarked X ι)).symm)

/-- **The value at an entry** is the value at a marked point of the set of entries. -/
theorem tuplesSpreadIso_hom_entryValue : (tuplesSpreadIso X W ι).hom ≫ entryValue X W i =
    markValue _ (markedEntry X ι i) (markedEntry_mem X ι i) := by
  rw [← Iso.eq_inv_comp]
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  let M := mappingFibration (incidenceDeRham X ι) (targetOverTuples X W ι)
  let t := Prestack.Hom.points (tuplesSpreadIso X W ι).inv
  have ht : t ≫ markSection _ (markedEntry X ι i) (markedEntry_mem X ι i) =
      M.hom ≫ entrySection X i ≫ incidenceRange X ι := by
    rw [entrySection_incidenceRange]
    exact congrArg Prestack.Hom.points ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (tuplesSpreadIso_inv_toBase X W ι)).trans (Category.assoc _ _ _)))
  refine Eq.trans ?_ (comp_markTriple_graphValues t rfl (markSection_hom _ _ _)).symm
  rw [markTriple_graphValues_eq]
  let P := pushBase (isDiscreteLeftFibration_tupleRange X ι) (incidencePullback X ι)
    (targetRange X W ι)
  let e := M.hom ≫ entrySection X i
  let b := e ≫ (isPullback_incidenceRange X ι).isoPullback.hom
  have hb : b ≫ (incidencePullback X ι).left = e :=
    (Category.assoc _ _ _).trans ((congrArg (e ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _))
  have hb₁ : b ≫ pullback.fst _ _ = M.hom ≫ entrySection X i ≫ incidenceRange X ι :=
    (Category.assoc _ _ _).trans ((congrArg (e ≫ ·)
      (isPullback_incidenceRange X ι).isoPullback_hom_fst).trans (Category.assoc _ _ _))
  have hb₂ : b ≫ pullback.snd _ _ = M.hom :=
    (Category.assoc _ _ _).trans ((congrArg (e ≫ ·)
      (isPullback_incidenceRange X ι).isoPullback_hom_snd).trans (comp_entrySection_hom X M.hom i))
  have key := pushBase_evalMap (isDiscreteLeftFibration_tupleRange X ι) (incidencePullback X ι)
    (targetRange X W ι) (A := M.left) (𝟙 _) b ((Category.id_comp _).trans hb₂.symm)
    ((congrArg (· ≫ _) (Category.id_comp _)).trans ((Over.w P).trans ((congrArg
      (· ≫ Prestack.Hom.points (tupleRange X ι)) hb₂.symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (b ≫ ·) pullback.condition.symm).trans (Category.assoc _ _ _).symm)))))
    ((Category.id_comp _).trans ((comp_entrySection_hom X M.hom i).symm.trans
      (congrArg (· ≫ _) hb.symm)))
  refine Eq.trans ?_ (Eq.trans (congrArg (· ≫ pullback.fst _ _) key.symm) ?_)
  · refine Eq.trans ?_ (Eq.symm ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))))))
    exact congrArg (· ≫ _) (pullback.hom_ext
      ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm)
      ((pullback.lift_snd _ _ _).trans (hb.symm.trans (pullback.lift_snd _ _ _).symm)))
  · refine (Category.assoc _ _ _).trans (congrArg (· ≫ _) (pullback.hom_ext ?_ ?_))
    · refine (pullback.lift_fst _ _ _).trans ((Category.id_comp _).trans (Eq.trans ?_
        (pullback.lift_fst _ _ _).symm))
      exact congrArg Prestack.Hom.points (tuplesSpreadIso_inv_toRan X W ι).symm
    · exact (pullback.lift_snd _ _ _).trans (hb₁.trans (ht.symm.trans
        (pullback.lift_snd _ _ _).symm))

end SatakeTheory.CoarseFunctor

end
