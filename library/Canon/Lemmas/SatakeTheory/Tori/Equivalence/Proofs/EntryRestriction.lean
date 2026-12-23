import Canon.Lemmas.LanglandsSpectral.SL.PathsComparison
import Canon.Lemmas.SatakeTheory.Tori.Characters.Entries
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.EntryPoint
import Canon.Lemmas.SatakeTheory.Tori.Fibres.StackTuples
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.EigenClass

/-!
# The values of a local system at the entries of a tuple

A local system with a tuple of points restricts to a point of `W_{X^J}`.  The value of this point at
an entry of the tuple is that of the local system there.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `InfinityCat.mappingFibration.uncurry_comap`: evaluation of a restricted map.
* `SatakeTheory.Tori.tupleEntry`: an entry of a tuple over algebras, with
  `SatakeTheory.Tori.stackTuples_entryPoint` comparing it with the entry over animated algebras.
* `SatakeTheory.Tori.restrictToTuple_entryValue`: the value at an entry.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite InfinityCat DerivedGeometry
  LanglandsStatement

namespace InfinityCat.mappingFibration

open SSet.ArrowRetraction

variable {S S' : SSet.{u}} (s : S' ⟶ S) {N W : Over S} {N₁ T : Over S'}
  (g : (Over.map s).obj N₁ ⟶ N)

/-- The pairs over the new base, as pairs over the old one. -/
def alongPairs : pullback T.hom N₁.hom ⟶ pullback (T.hom ≫ s) N.hom :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g.left) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ s) pullback.condition).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Over.w g).symm).trans (Category.assoc _ _ _).symm))))

/-- Constant arrows go to constant arrows. -/
theorem constTriple_alongTriples :
    constTriple T.hom N₁.hom ≫ alongTriples s g T.hom (T.hom ≫ s) rfl =
      alongPairs s g ≫ constTriple (T.hom ≫ s) N.hom := by
  refine triples_ext ?_ ?_ ?_
  · simp only [alongTriples, triplesAlong, triplePoint, constTriple, alongPairs, Category.assoc,
      pullback.lift_fst, pullback.lift_fst_assoc]
  · simp only [alongTriples, triplesAlong, tripleArrow, constTriple, alongPairs, Category.assoc,
      pullback.lift_fst_assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    rw [LanglandsSpectral.mappingFibration.constArrow_map]
  · simp only [alongTriples, triplesAlong, tripleEnd, constTriple, alongPairs, Category.assoc,
      pullback.lift_snd, pullback.lift_snd_assoc]

/-- **Evaluation of a restricted map.** -/
theorem uncurry_comap (f : T ⟶ (Over.pullback s).obj (mappingFibration N W)) :
    (uncurry (f ≫ comap s g W)).left ≫ pullback.fst W.hom s =
      alongPairs s g ≫ (uncurry (overOld s f)).left := by
  rw [← constTriple_adjunctMap, adjunctMap_comap, ← constTriple_adjunctMap]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (constTriple_alongTriples s g)).trans (Category.assoc _ _ _))

end InfinityCat.mappingFibration

namespace SatakeTheory.Tori

open LanglandsSpectral ClassicalLanglands MonoidalCategory CartesianMonoidalCategory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  {J : Type u}

/-- The entry of a tuple, over algebras. -/
def tupleEntry (j : J) :
    (pointsStack X J).toBasedCategory ⥤ᵇ (schemePrestack X).toBasedCategory :=
  ClassicalPrestack.ofFunctorMap (F := specOver ⋙ markedPoints X J)
    (F' := (Scheme.schemePoints (CommRingCat.of k)).obj X) { app _ := ↾fun x => x j }

/-- The entry of a tuple is the same over algebras and over animated algebras. -/
theorem stackTuples_entryPoint (j : J) :
    stackTuples X J ≫ entryPoint X j = ClassicalPrestack.deRhamMap (tupleEntry X j) := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  refine (cancel_mono (SSet.Subcomplex.ι _)).1 ?_
  let t := Prestack.Hom.points (stackTuples X J)
  refine Eq.trans (b := t ≫ entrySection X j ≫ incidencePointPairs X J)
    ((Category.assoc _ _ _).trans (congrArg (t ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (entrySection X j ≫ ·)
        (SSet.Subcomplex.lift_ι _ (range_incidencePointPairs_le X J))))))
    (Eq.trans ?_ (SSet.Subcomplex.lift_ι _
      (ClassicalPrestack.range_deRhamMap_le (tupleEntry X j))).symm)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine ((Category.assoc _ _ _).trans (congrArg (t ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (entrySection X j ≫ ·) (lift_fst _ _))))).trans ?_
    refine (congrArg (t ≫ ·) (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (elementsOverMap_snd _ _)).trans (Category.assoc _ _ _))))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (stackTuples_chains X J)).trans ?_)
    exact Eq.symm ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (whiskerRight_fst _ _)))
  · refine ((Category.assoc _ _ _).trans (congrArg (t ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (entrySection X j ≫ ·) (lift_snd _ _))))).trans ?_
    refine (congrArg (t ≫ ·) (elementsOverMap_fst _ _)).trans ((pullback.lift_fst _ _ _).trans ?_)
    exact Eq.symm ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (whiskerRight_snd _ _)))

/-- **Restricted to a tuple and read at an entry, a local system has its value there.** -/
theorem restrictToTuple_entryValue (j : J) :
    restrictToTuple X W J ≫ entryValue X W j =
      Prestack.prod.map (𝟙 (localSystems X W)) (entryPoint X j) ≫ universalMap X W := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  let s := (tuplesDeRham X J).proj
  let T := (Over.pullback s).obj (localSystems X W).obj
  let σ : T.left ⟶ pullback T.hom (incidenceDeRham X J).hom :=
    pullback.lift (𝟙 _) (T.hom ≫ entrySection X j)
      ((Category.id_comp _).trans (comp_entrySection_hom X T.hom j).symm)
  have key := congrArg (σ ≫ ·) (mappingFibration.uncurry_comap s (incidencePoint X J) (𝟙 T))
  have hw : (mappingFibration.comap s (incidencePoint X J) W.obj).left ≫
      (mappingFibration (incidenceDeRham X J) (targetOverTuples X W J)).hom = T.hom :=
    Over.w (mappingFibration.comap s (incidencePoint X J) W.obj)
  refine Eq.trans ?_ (key.trans ?_)
  · refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _) ?_)
      ((Category.assoc _ _ _).trans (congrArg (σ ≫ ·) (Category.assoc _ _ _).symm)))
    refine pullback.hom_ext ?_ ?_
    · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (Category.comp_id _))).trans (Eq.symm ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans ?_)
      exact (Category.id_comp _).trans (congrArg CommaMorphism.left (Category.id_comp _))
    · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ entrySection X j) hw)))).trans
          (Eq.symm ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) (pullback.lift_snd _ _ _)).trans
        (pullback.lift_snd _ _ _))
  · refine (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)))
    · refine Eq.trans ?_ ((Category.comp_id _).symm.trans (pullback.lift_fst _ _ _).symm)
      refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (Category.assoc _ _ _).symm)).trans ?_
      refine (congrArg (· ≫ _) ((Category.assoc _ _ _).trans ((congrArg (σ ≫ ·)
        (pullback.lift_fst _ _ _)).trans (pullback.lift_fst _ _ _)))).trans ?_
      exact (Category.id_comp _).trans (Category.id_comp _)
    · refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
      refine (Category.assoc _ _ _).trans (((congrArg
        ((σ ≫ mappingFibration.alongPairs s (incidencePoint X J)) ≫ ·)
          (pullback.lift_snd _ _ _)).trans (Category.assoc _ _ _)).trans ?_)
      refine (congrArg (σ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      exact (congrArg (· ≫ (incidencePoint X J).left) (pullback.lift_snd _ _ _)).trans
        (Category.assoc _ _ _)

end SatakeTheory.Tori

end
