import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Proofs.PowerStack
import Canon.Lemmas.SatakeTheory.Existence.Representations.OneLabelChains
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.ClassEvaluation

/-!
# The point at the only label

Over the colour with one label the point of `W` at this label is that at the only class of labels.

## Main result

* `SatakeTheory.classEvaluation_powerEval`
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement CartesianMonoidalCategory SSet LanglandsTheory

noncomputable section

namespace SatakeTheory

section OnePreimage

variable {N S T : SSet.{u}} {g : N ⟶ S}

/-- Maps with the same composite agree if its simplices have only one preimage. -/
theorem hom_ext_of_onePreimage (hg : IsDiscreteRightFibration g) {a b : T ⟶ N}
    (t : T ⟶ (onePreimage g : SSet.{u})) (ha : a ≫ g = t ≫ (onePreimage g).ι)
    (hb : b ≫ g = t ≫ (onePreimage g).ι) : a = b := by
  ext d x
  exact (existsUnique_preimage hg (t.app d x).2).unique
    (ConcreteCategory.congr_hom (NatTrans.congr_app ha d) x)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hb d) x)

end OnePreimage

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

variable {X W} in
/-- The points over one label, in the part with one class. -/
abbrev onePart : wholeClassPoints X W 0 ⟶
    (dgPart (spectralSpace.toAlgebras X W) (oneClassPoints X W) : SSet.{u + 1}) :=
  partPoints.toPart (σ := wholeVertex 0) (mem_chainsInto_of_oneLabel fun _ _ => rfl)

/-- The tuple of a point over one label has one class. -/
theorem onePart_ι : onePart ≫ Subcomplex.fromPreimage _ _ ≫ (oneClassPoints X W).ι =
    wholeClassPoints.point X W 0 := by
  rfl

/-- The point at the only label is that at the only class. -/
theorem value_eq_oneClassValue : wholeClassPoints.value X W 0 0 =
    onePart ≫ Subcomplex.fromPreimage _ _ ≫ oneClassValue X W := by
  let t : wholeClassPoints X W 0 ⟶ (oneClassPoints X W : SSet.{u + 1}) :=
    onePart ≫ Subcomplex.fromPreimage _ _
  have ht : t ≫ (oneClassPoints X W).ι = wholeClassPoints.point X W 0 :=
    (Category.assoc _ _ _).trans (onePart_ι X W)
  have h : wholeClassPoints.withLabel X W 0 0 ≫
      mappingFibration.pairsEnd (labelClass X) (spectralSpace X W) =
        t ≫ pullback.lift (oneClassPoints X W).ι (Subcomplex.fromPreimage _ _ ≫
          preimageSection (isDiscreteRightFibration_classesOver X)) (by
            rw [Category.assoc, preimageSection_comp]
            rfl) := by
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, mappingFibration.pairsEnd, pullback.lift_fst]
      exact (pullback.lift_fst _ _ _).trans ht.symm
    · refine hom_ext_of_onePreimage (isDiscreteRightFibration_classesOver X)
        (t ≫ Subcomplex.fromPreimage _ _) ?_ ?_
      · have e : (t ≫ Subcomplex.fromPreimage _ _) ≫ (onePreimage (classesOver X).hom).ι =
            wholeClassPoints.point X W 0 ≫ (spectralSpace X W).hom :=
          (Category.assoc _ _ _).trans ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ (spectralSpace X W).hom) ht))
        refine Eq.trans ?_ ((wholeLabel_hom _ _ (wholeClassPoints.condition X W 0) 0).trans e.symm)
        rw [Category.assoc, Category.assoc, mappingFibration.pairsEnd, pullback.lift_snd_assoc,
          Category.assoc, Over.w (labelClass X)]
        exact pullback.lift_snd_assoc _ _ _ _
      · rw [Category.assoc, Category.assoc, pullback.lift_snd_assoc, Category.assoc, Category.assoc,
          preimageSection_comp]
        simp only [t, Category.assoc]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ spectralSpace.value X W) h).trans
    ((Category.assoc _ _ _).trans (Category.assoc _ _ _)))

/-- **The point of the first power** over one label is that at the only class. -/
theorem classEvaluation_powerEval : classEvaluation X W 0 ≫
    Prestack.dgPointsMap (ObjectProperty.homMk (powerEval W 1 0) : prestackPower W 1 ⟶ W) =
      onePart ≫ dgValue _ (oneClassValue_proj X W) := by
  refine (cancel_mono (Prestack.dgPoints W).ι).1 ?_
  have h := congrArg (fun g => g.left) (powerLift_powerEval (W := W)
    (T := Over.mk (wholeClassPoints.algebra X W 0 ≫ toAnimated k))
    (fun i => Over.homMk (wholeClassPoints.value X W 0 i) (wholeClassPoints.value_proj X W 0 i)) 0)
  refine Eq.trans
    (b := lift (wholeClassPoints.value X W 0 0) (wholeClassPoints.algebra X W 0)) ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (classEvaluation X W 0 ≫ ·)
      (Subcomplex.lift_ι _ _)).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (powerPoints_ι _ _ _)).trans ((lift_whiskerRight _ _ _).trans (congrArg (lift · _) h)))))
  · rw [value_eq_oneClassValue, Category.assoc, dgValue, Subcomplex.lift_ι, comp_lift]
    rfl

end SatakeTheory
