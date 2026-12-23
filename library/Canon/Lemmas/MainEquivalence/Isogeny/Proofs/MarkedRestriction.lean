import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Proofs.PowerStack
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.ClassEvaluation
import Canon.MainEquivalence.RepresentationRestriction

/-!
# The bundles at the marked points along a map of prestacks

A map of prestacks `W ⟶ W'` composes with the maps from formal neighbourhoods to `W`.  It keeps the
marked points, so the value of the composite there is the image of the value, and the evaluation at
the marked points is that of the first map, followed by the power of the map.

## Main definitions

* `MainEquivalence.powerMap r m`: the power of a map of prestacks.
* `MainEquivalence.restrictedPoints X r n`: composition with it over the one-colour tuple.

## Main results

* `MainEquivalence.restrictedPoints_markedEvaluation`.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory InfinityCat
  CartesianMonoidalCategory DerivedGeometry LanglandsStatement LanglandsTheory SSet
open SatakeTheory (powerPoints powerPoints_ι comp_powerPoints powerPoints_congr)

noncomputable section

namespace MainEquivalence

/-- Evaluation after composition with a map is evaluation followed by the map. -/
theorem evalMap_postcomp {S : SSet.{u}} {N V V' : Over S} (g : V ⟶ V') :
    pullback.lift (pullback.fst _ _ ≫ (mappingFibration.postcomp N g).left) (pullback.snd _ _)
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (Over.w (mappingFibration.postcomp N g))).trans pullback.condition)) ≫
      mappingFibration.evalMap N V' = mappingFibration.evalMap N V ≫ g.left := by
  ext d p
  let h := (Category.assoc (pullback.fst (mappingFibration N V).hom N.hom) _ _).trans
    ((congrArg (_ ≫ ·) (Over.w (mappingFibration.postcomp N g))).trans pullback.condition)
  let q := (pullback.lift (f := (mappingFibration N V').hom) (g := N.hom)
    (pullback.fst _ _ ≫ (mappingFibration.postcomp N g).left) (pullback.snd _ _) h).app d p
  have hl : mappingFibration.pairLeft q =
      (mappingFibration.postcomp N g).left.app d (mappingFibration.pairLeft p) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ h) d) p
  have hr : mappingFibration.pairRight q = mappingFibration.pairRight p :=
    congrArg SSet.yonedaEquiv.symm
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ h) d) p)
  refine (mappingFibration.evalSimplex_congr (h := mappingFibration.pairRight_hom q)
    (h' := mappingFibration.pairRight_hom p) hl hr).trans ?_
  refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ g.left)
  exact congrArg SSet.yonedaEquiv (by simp only [Category.assoc]; rfl)

section Power

variable {k : Type u} [Field k] {W W' : Prestack k} (r : W ⟶ W')

/-- The power of a map of prestacks. -/
def powerMap (m : ℕ) : prestackPower W m ⟶ prestackPower W' m :=
  ObjectProperty.homMk (powerLift fun i => powerEval W m i ≫ r.hom)

/-- Its members are the images of the members. -/
theorem powerMap_powerEval {m : ℕ} (i : Fin m) :
    (powerMap r m).hom ≫ powerEval W' m i = powerEval W m i ≫ r.hom :=
  powerLift_powerEval _ i

/-- Maps to a power are naturally equivalent over the base if their members are. -/
theorem areNaturallyEquivalentOver_power {m : ℕ} {T : Over (animatedAlgebras k)}
    {F G : T ⟶ (prestackPower W m).obj}
    (h : ∀ i, AreNaturallyEquivalentOver W.proj (F ≫ powerEval W m i).left
      (G ≫ powerEval W m i).left) :
    AreNaturallyEquivalentOver (prestackPower W m).proj F.left G.left := by
  have := animatedAlgebras.quasicategory k
  choose _ t h₀ h₁ hh _ using h
  let T' : Over (animatedAlgebras k) := Over.mk (fst T.left Δ[1] ≫ T.hom)
  let K : T' ⟶ (prestackPower W m).obj := powerLift fun i => Over.homMk (t i)
    ((hh i).trans (congrArg (_ ≫ ·) (Over.w (F ≫ powerEval W m i))))
  have key (j : T ⟶ T') (A : T ⟶ (prestackPower W m).obj)
      (e : ∀ i, j.left ≫ t i = (A ≫ powerEval W m i).left) : j ≫ K = A :=
    powerEval_hom_ext fun i => (Category.assoc _ _ _).trans
      ((congrArg (j ≫ ·) (powerLift_powerEval _ i)).trans (Over.OverMorphism.ext (e i)))
  exact areNaturallyEquivalentOver_of_overHomotopy (prestackPower W m).property K.left
    (congrArg (fun f => f.left) (key (Over.homMk ι₀ (ι₀_fst_assoc _ _)) F h₀))
    (congrArg (fun f => f.left) (key (Over.homMk ι₁ (ι₁_fst_assoc _ _)) G h₁)) (Over.w K)

/-- A family of points goes to the family of images. -/
theorem powerPoints_powerMap {m : ℕ} {T : SSet.{u + 1}} (a : T ⟶ DGAlgebra k)
    (f : Fin m → (T ⟶ W.points)) (h : ∀ i, f i ≫ W.proj = a ≫ toAnimated k)
    (h' : ∀ i, (f i ≫ Prestack.Hom.points r) ≫ W'.proj = a ≫ toAnimated k) :
    powerPoints a f h ≫ Prestack.dgPointsMap (powerMap r m) =
      powerPoints a (fun i => f i ≫ Prestack.Hom.points r) h' := by
  let T' : Over (animatedAlgebras k) := Over.mk (a ≫ toAnimated k)
  have key : powerLift (T := T') (fun i => (Over.homMk (f i) (h i) : T' ⟶ W.obj)) ≫
      (powerMap r m).hom = powerLift (T := T') fun i =>
        (Over.homMk (f i ≫ Prestack.Hom.points r) (h' i) : T' ⟶ W'.obj) :=
    powerEval_hom_ext fun i => by
      rw [Category.assoc, powerMap_powerEval, ← Category.assoc, powerLift_powerEval,
        powerLift_powerEval]
      rfl
  refine (cancel_mono (Prestack.dgPoints (prestackPower W' m)).ι).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (powerPoints a f h ≫ ·)
    (Subcomplex.lift_ι _ _)).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (powerPoints_ι a f h)).trans ((lift_whiskerRight _ _ _).trans ?_))))
  exact congrArg (lift · a) (congrArg (fun g => g.left) key)

end Power

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  {W W' : Prestack k} (r : W ⟶ W') (n : ℕ)

/-- Composition with a map keeps the algebras of points. -/
theorem representationMap_toAlgebras :
    (representationMap X r).left ≫ representationPoints.toAlgebras X W' =
      representationPoints.toAlgebras X W :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w (representationMap X r)))

/-- It keeps the operations. -/
theorem representationMap_toOperation :
    (representationMap X r).left ≫ representationPoints.toOperation X W' =
      representationPoints.toOperation X W :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w (representationMap X r)))

/-- Composition with a map, on the points over the one-colour tuple. -/
def restrictedPoints : wholePartPoints X W n ⟶ wholePartPoints X W' n :=
  partPoints.map (dgPointsOverMap (representationMap X r).left (representationMap_toAlgebras X r))
    (by rw [dgPointsOverMap, pullback.lift_fst_assoc, Category.assoc,
      representationMap_toOperation]) (wholeVertex n)

/-- The point of the spaces is composed with the map. -/
theorem restrictedPoints_point : restrictedPoints X r n ≫ wholePartPoints.point X W' n =
    wholePartPoints.point X W n ≫ (representationMap X r).left := by
  simp only [restrictedPoints, partPoints.map, dgPointsOverMap, Category.assoc]
  rw [pullback.lift_snd_assoc, Category.assoc, pullback.lift_fst]

/-- The dg algebra is kept. -/
theorem restrictedPoints_algebra :
    restrictedPoints X r n ≫ wholePartPoints.algebra X W' n = wholePartPoints.algebra X W n := by
  simp only [restrictedPoints, partPoints.map, dgPointsOverMap]
  rw [pullback.lift_snd_assoc, Category.assoc, pullback.lift_snd]

/-- The marked points are kept. -/
theorem restrictedPoints_markedPoint (i : Fin (n + 1)) :
    restrictedPoints X r n ≫ pointMark X W' n i = pointMark X W n i := by
  have := isIso_nerveElementsPrecomp (wholePartChains (k := k) n) (wholePartOperation k n)
    (operationTupleFunctor X)
  have hb : restrictedPoints X r n ≫ wholePartPoints.base X W' n = wholePartPoints.base X W n := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [restrictedPoints, partPoints.map, Category.assoc, lift_fst, pullback.lift_fst]
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans ?_)
      refine Eq.trans ?_ (lift_snd _ _).symm
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (restrictedPoints_point X r n)).trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (representationMap_toAlgebras X r))))
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.hom_ext ?_ ?_))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (hb.trans (pullback.lift_fst _ _ _).symm))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (restrictedPoints_point X r n)).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (Over.w (representationMap X r)))))))

/-- **The value of a composite at a marked point** is the image of the value. -/
theorem restrictedPoints_markedValue (i : Fin (n + 1)) :
    restrictedPoints X r n ≫ markedValue X W' n i =
      markedValue X W n i ≫ Prestack.Hom.points r := by
  let g := (Over.pullback (operationTuples.toAlgebras X)).map r.hom
  let L := pullback.lift (f := (representationPoints X W).hom) (g := (operationIncidence X).hom)
    (wholePartPoints.point X W n) (pointMark X W n i) (pointMark_hom X W n i).symm
  let M := pullback.lift (f := (representationPoints X W').hom) (g := (operationIncidence X).hom)
    (pullback.fst (representationPoints X W).hom (operationIncidence X).hom ≫
      (representationMap X r).left) (pullback.snd _ _) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Over.w (representationMap X r))).trans pullback.condition))
  have e : restrictedPoints X r n ≫ pullback.lift (wholePartPoints.point X W' n)
      (pointMark X W' n i) (pointMark_hom X W' n i).symm = L ≫ M := by
    refine pullback.hom_ext ?_ ?_
    · simp only [L, M, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      exact restrictedPoints_point X r n
    · simp only [L, M, Category.assoc, pullback.lift_snd]
      exact restrictedPoints_markedPoint X r n i
  have h : M ≫ mappingFibration.evalMap (operationIncidence X) _ =
      mappingFibration.evalMap (operationIncidence X) _ ≫ g.left := evalMap_postcomp g
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (L ≫ ·) ?_) (Category.assoc _ _ _).symm)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _) h).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
  exact pullback.lift_fst _ _ _

/-- **Evaluation at the marked points** of a composite is evaluation, followed by the power of the
map. -/
theorem restrictedPoints_markedEvaluation : restrictedPoints X r n ≫ markedEvaluation X W' n =
    markedEvaluation X W n ≫ Prestack.dgPointsMap (powerMap r (n + 1)) := by
  have h (i : Fin (n + 1)) : (markedValue X W n i ≫ Prestack.Hom.points r) ≫ W'.proj =
      wholePartPoints.algebra X W n ≫ toAnimated k := by
    rw [Category.assoc, Prestack.Hom.points_proj, markedValue_proj]
  refine (comp_powerPoints _ _ (markedValue_proj X W' n) _).trans ((powerPoints_congr
    (restrictedPoints_algebra X r n) (restrictedPoints_markedValue X r n) _ h).trans ?_)
  exact (powerPoints_powerMap r _ _ (markedValue_proj X W n) h).symm

end MainEquivalence
