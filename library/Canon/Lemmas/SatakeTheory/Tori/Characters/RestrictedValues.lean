import Canon.LanglandsStatement.RanEvaluation
import Canon.Lemmas.LanglandsTheory.LocalSystem.DeRhamSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.PointEvaluation
import Canon.Lemmas.SatakeTheory.Tori.Characters.DistinctFibre
import Canon.Lemmas.StatementNotions.SpectralLocalisation.ComapEvaluation

/-!
# Values of restricted local systems

Restricted to the neighbourhood of a tuple of points and read at the `i`-th of them, a local
system has its value there.

## Main definitions and results

* `SatakeTheory.Tori.tautologicalValue`: the value of a local system at the `i`-th point of a tuple.
* `SatakeTheory.Tori.restrictToTuple_entryValue`: the value of a restricted local system.
* `SatakeTheory.Tori.withRationalTuple`: local systems with a given tuple of rational points.
* `SatakeTheory.Tori.withRationalTuple_restrictToTuple`: their restrictions have the values at the
  rational points.
* `SatakeTheory.Tori.exists_restrictToRationalFibre`: restriction to the fibre over the tuple is the
  family of these values.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite InfinityCat DerivedGeometry
  LanglandsStatement LanglandsSpectral

noncomputable section

namespace SatakeTheory.Tori

section

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  {ι : Type u}

/-- The `i`-th point of a tuple, in `X_dR`, lies over the algebra of the tuple. -/
theorem entrySection_incidencePoint_proj (i : ι) :
    (entrySection X i ≫ (incidencePoint X ι).left) ≫ (schemeDeRham X).proj =
      (tuplesDeRham X ι).proj :=
  (Category.assoc _ _ _).trans ((congrArg (entrySection X i ≫ ·)
    (Over.w (incidencePoint X ι))).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (tuplesDeRham X ι).proj) (entrySection_hom X i)).trans (Category.id_comp _))))

/-- The value of the universal local system at the `i`-th point of the tuple. -/
def tautologicalValue (i : ι) : localSystemsWithTuples X W ι ⟶ W :=
  ObjectProperty.homMk (Over.homMk
    (pullback.lift (f := (localSystems X W).proj) (g := (schemeDeRham X).obj.hom)
        (pullback.fst (localSystems X W).proj (tuplesDeRham X ι).proj)
        (pullback.snd _ _ ≫ entrySection X i ≫ (incidencePoint X ι).left)
        (pullback.condition.trans ((congrArg (_ ≫ ·)
          (entrySection_incidencePoint_proj X i).symm).trans (Category.assoc _ _ _).symm)) ≫
      (universalLocalSystem X W).left)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w (universalLocalSystem X W))).trans
      ((pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (entrySection_incidencePoint_proj X i)))))))

/-- **Restricted to a tuple** and read at the `i`-th point, a local system has its value there. -/
theorem restrictToTuple_entryValue (i : ι) :
    restrictToTuple X W ι ≫ entryValue X W i = tautologicalValue X W i := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  let s₀ := pullback.snd (localSystems X W).proj (tuplesDeRham X ι).proj
  have hw : (mappingFibration.comap (tuplesDeRham X ι).proj (incidencePoint X ι) W.obj).left ≫
      (mappingFibration (incidenceDeRham X ι) (targetOverTuples X W ι)).hom = s₀ :=
    Over.w (mappingFibration.comap (tuplesDeRham X ι).proj (incidencePoint X ι) W.obj)
  have key := mappingFibration.comap_evalMap (tuplesDeRham X ι).proj (incidencePoint X ι)
    (W := W.obj) (N := (schemeDeRham X).obj) (N₁ := incidenceDeRham X ι)
    (A := pullback (localSystems X W).proj (tuplesDeRham X ι).proj) (𝟙 _)
    (s₀ ≫ entrySection X i) (((congrArg (· ≫ _) (Category.id_comp _)).trans hw).trans
      (comp_entrySection_hom X s₀ i).symm)
    ((congrArg (· ≫ _) (Category.id_comp _)).trans (pullback.condition.trans
      ((congrArg (s₀ ≫ ·) (entrySection_incidencePoint_proj X i).symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Category.assoc _ _ _).symm)))))
  refine Eq.trans ?_ (key.trans ?_)
  · refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.hom_ext ?_ ?_))
    · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (Category.comp_id _))).trans ((pullback.lift_fst _ _ _).trans (Category.id_comp _)).symm
    · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ entrySection X i) hw)))).trans
          (pullback.lift_snd _ _ _).symm
  · refine congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)
    · exact (pullback.lift_fst _ _ _).trans ((Category.id_comp _).trans
        (pullback.lift_fst _ _ _).symm)
    · exact (pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans
        (pullback.lift_snd _ _ _).symm)

end

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (W : Prestack k) {ι : Type u}
  (x : ι → (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))

/-- Local systems with the tuple of the given rational points. -/
def withRationalTuple : localSystems X W ⟶ localSystemsWithTuples X W ι :=
  ObjectProperty.homMk (Over.homMk
    (pullback.lift (f := (localSystems X W).proj) (g := (tuplesDeRham X ι).proj) (𝟙 _)
      ((localSystems X W).proj ≫ Prestack.Hom.points (rationalTuple x))
      ((Category.id_comp _).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (Prestack.Hom.points_proj (rationalTuple x))).trans (Category.comp_id _))).symm))
    ((pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (Prestack.Hom.points_proj (rationalTuple x))).trans (Category.comp_id _)))))

/-- The `i`-th point of the tuple of rational points is the section of `X_dR` at that point. -/
theorem rationalTuple_entrySection (i : ι) :
    Prestack.Hom.points (rationalTuple x) ≫ entrySection X i ≫ (incidencePoint X ι).left =
      (LanglandsTheory.deRhamSection (x i)).left := by
  refine (cancel_mono (SSet.Subcomplex.ι _)).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (SSet.Subcomplex.lift_ι _ (range_incidencePointPairs_le X ι))))).trans ?_)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · have e : Prestack.Hom.points (rationalTuple x) ≫ entrySection X i ≫ pullback.snd _ _ =
        animatedAlgebras.reducedPiZero k ≫
          nerveMap (rationalElements x ⋙ NatTrans.mapElements (entryIncidence X i)) := by
      refine (congrArg (_ ≫ ·) (elementsOverMap_snd _ _)).trans ?_
      exact (pullback.lift_snd_assoc _ _ _ _).trans (Category.assoc _ _ _)
    refine Eq.trans ?_ ((congrArg (· ≫ nerveMap (incidencePointFunctor X ι)) e).trans ?_)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (CartesianMonoidalCategory.lift_fst _ _)))).trans ?_)
      exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
    · rfl
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (CartesianMonoidalCategory.lift_snd _ _)))).trans ?_)
    refine (congrArg (_ ≫ ·) (elementsOverMap_fst _ _)).trans ((pullback.lift_fst _ _ _).trans ?_)
    exact (Over.w (LanglandsTheory.deRhamSection (x i))).symm

/-- **Restricted to a tuple of rational points** and read at the `i`-th of them, a local system has
its value at that point. -/
theorem withRationalTuple_restrictToTuple (i : ι) :
    withRationalTuple W x ≫ restrictToTuple X W ι ≫ entryValue X W i =
      CoarseFunctor.evaluationAt (ObjectProperty.homMk (LanglandsTheory.deRhamSection (x i))) W := by
  rw [restrictToTuple_entryValue]
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (universalLocalSystem X W).left) ?_)
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (_ ≫ ·) (rationalTuple_entrySection x i)).trans (pullback.lift_snd _ _ _).symm

/-- **Over distinct rational points restriction is the family of values**: followed by the
equivalence of the fibre of `W_{X^ι}` with the power of `W`, it sends a local system to its values
at the points. -/
theorem exists_restrictToRationalFibre {B F : Prestack k} {p : ι → (B ⟶ W)}
    (hB : IsLimit (Fan.mk B p)) {a : F ⟶ spreadPrestack X W ι} {c : F ⟶ Prestack.point k}
    (sq : IsPullback (Prestack.Hom.points a) (Prestack.Hom.points c)
      (Prestack.Hom.points (spreadProj X W ι)) (Prestack.Hom.points (rationalTuple x))) :
    ∃ r : localSystems X W ⟶ F, r ≫ a = withRationalTuple W x ≫ restrictToTuple X W ι ∧
      r ≫ hB.lift (Fan.mk F fun i => a ≫ entryValue X W i) =
        hB.lift (Fan.mk _ fun i => CoarseFunctor.evaluationAt
          (ObjectProperty.homMk (LanglandsTheory.deRhamSection (x i))) W) := by
  let s := withRationalTuple W x ≫ restrictToTuple X W ι
  have w : Prestack.Hom.points s ≫ Prestack.Hom.points (spreadProj X W ι) =
      (localSystems X W).proj ≫ Prestack.Hom.points (rationalTuple x) := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w (mappingFibration.comap
      (tuplesDeRham X ι).proj (incidencePoint X ι) W.obj))).trans ?_)
    exact pullback.lift_snd _ _ _
  let r : localSystems X W ⟶ F := ObjectProperty.homMk (Over.homMk (sq.lift _ _ w) ((congrArg
    (sq.lift _ _ w ≫ ·) (Prestack.Hom.points_proj a).symm).trans ((sq.lift_fst_assoc _ _ _ _).trans
      (Prestack.Hom.points_proj s))))
  have hr : r ≫ a = s := ObjectProperty.hom_ext _ (Over.OverMorphism.ext (sq.lift_fst _ _ _))
  refine ⟨r, hr, hB.hom_ext fun i => ?_⟩
  refine (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) (hB.fac _ i)).trans ?_)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hr)).trans ?_
  refine ((Category.assoc _ _ _).trans (withRationalTuple_restrictToTuple W x i.as)).trans ?_
  exact (hB.fac (Fan.mk _ fun i => CoarseFunctor.evaluationAt
    (ObjectProperty.homMk (LanglandsTheory.deRhamSection (x i))) W) i).symm

end SatakeTheory.Tori

end
