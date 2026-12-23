import Canon.LanglandsStatement.SatakeFunctor.RepresentationFamily
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.SheafEdges
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.UniversalMapFactor
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.ClassEvaluation
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.MappingValues
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.LabelValues

/-!
# The objects given by representations, at the classes of labels

The object given by a representation `V` of `Gⁿ⁺¹`, pulled back to the tuples with a point of
`pt/G` for each class of labels, is the sheaf of `V` at the labels.

## Main definitions and results

* `SatakeTheory.restrictToClasses f`: pullback along a map to the spaces of representations.
* `SatakeTheory.isGivenAtLabels_restrictToClasses`: the objects given by representations.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement ClassicalLanglands InfinityCat.mappingFibration
  CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

section Map

variable (f : spectralSpace X W ⟶ representationPoints X W)

/-- A map to the spaces of representations keeps operations. -/
theorem left_toOperation :
    f.left ≫ representationPoints.toOperation X W = spectralSpace.toOperation X W :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w f))

/-- A map to the spaces of representations keeps algebras. -/
theorem left_toAlgebras :
    f.left ≫ representationPoints.toAlgebras X W = spectralSpace.toAlgebras X W :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w f))

variable [CharZero k]

/-- Pullback of representations to the tuples with a point of `W` for each class of labels. -/
def restrictToClasses : representationFamily X W ⟶
    sheafFamily (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W) :=
  sheafFamily.pullback f.left (left_toOperation f) (left_toAlgebras f)

/-- Pullback lies over the operators. -/
theorem restrictToClasses_proj :
    restrictToClasses f ≫ sheafFamily.proj _ _ = representationFamily.proj X W :=
  sheafFamily.pullback_proj _ _ _

variable (n : ℕ)

omit [CharZero k] in
/-- The map of dg points keeps operations. -/
theorem dgPointsOverMap_toOperation : dgPointsOverMap f.left (left_toAlgebras f) ≫
      pullback.fst _ _ ≫ representationPoints.toOperation X W =
    pullback.fst _ _ ≫ spectralSpace.toOperation X W := by
  rw [dgPointsOverMap, pullback.lift_fst_assoc, Category.assoc, left_toOperation]

/-- The map of points over the one-colour tuple. -/
def wholeMap : wholeClassPoints X W n ⟶ wholePartPoints X W n :=
  partPoints.map (dgPointsOverMap f.left (left_toAlgebras f)) (dgPointsOverMap_toOperation f)
    (wholeVertex n)

/-- The map of dg points of the space. -/
theorem wholeMap_snd : wholeMap f n ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ dgPointsOverMap f.left (left_toAlgebras f) :=
  pullback.lift_snd _ _ _

/-- The map keeps dg algebras. -/
theorem wholeMap_algebra :
    wholeMap f n ≫ wholePartPoints.algebra X W n = wholeClassPoints.algebra X W n := by
  rw [← Category.assoc, wholeMap_snd, Category.assoc, dgPointsOverMap, pullback.lift_snd]

/-- The map on points. -/
theorem wholeMap_point :
    wholeMap f n ≫ wholePartPoints.point X W n = wholeClassPoints.point X W n ≫ f.left := by
  rw [← Category.assoc, wholeMap_snd, Category.assoc, dgPointsOverMap, pullback.lift_fst,
    Category.assoc]

/-- The marked points are the points of the tuple at the labels. -/
theorem wholeMap_markedPoint (i : Fin (n + 1)) : wholeMap f n ≫ pointMark X W n i =
    wholeLabel _ _ (wholeClassPoints.condition X W n) i ≫ (labelIncidence X).left := by
  rw [markedPoint_eq]
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (labelIncidence X).left) ?_)
  rw [comp_wholeLabel]
  refine wholeLabel_congr _ _ _ (pullback.lift_fst _ _ _) ?_ _ i
  rw [← Category.assoc, wholeMap_point, Category.assoc, Over.w f]

omit [CharZero k] in
/-- The value at the point of a tuple at a label. -/
theorem lift_pointValue {K : SSet.{u + 1}} (t : K ⟶ (spectralSpace X W).left)
    (x : K ⟶ (labelsOver X).left) (h : t ≫ (spectralSpace X W).hom = x ≫ (labelsOver X).hom)
    (h' : (t ≫ f.left) ≫ (representationPoints X W).hom =
      (x ≫ (labelIncidence X).left) ≫ (operationIncidence X).hom) :
    pullback.lift t x h ≫ labelledSpace.pointValue f =
      pullback.lift (t ≫ f.left) (x ≫ (labelIncidence X).left) h' ≫
        (mappingFibration.eval _ _).left ≫ pullback.fst _ _ := by
  have e : pullback.lift t x h ≫ pairsEnd (labelIncidence X) (spectralSpace X W) =
      pullback.lift t (x ≫ (labelIncidence X).left)
        (by rw [h, Category.assoc, Over.w (labelIncidence X)]) := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pairsEnd, pullback.lift_fst, pullback.lift_fst, pullback.lift_fst]
    · rw [Category.assoc, pairsEnd, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd_assoc]
  rw [labelledSpace.pointValue, ← Category.assoc, e, ← Category.assoc]
  exact (congrArg (· ≫ pullback.fst _ _) (lift_uncurry f t _ _ h')).trans (Category.assoc _ _ _)

/-- The value at a marked point is that at the point of the tuple at the label. -/
theorem wholeMap_markedValue (i : Fin (n + 1)) : wholeMap f n ≫ markedValue X W n i =
    wholeClassPoints.withLabel X W n i ≫ labelledSpace.pointValue f := by
  have h' : (wholeClassPoints.point X W n ≫ f.left) ≫ (representationPoints X W).hom =
      (wholeLabel _ _ (wholeClassPoints.condition X W n) i ≫ (labelIncidence X).left) ≫
        (operationIncidence X).hom :=
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w f))).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w (labelIncidence X))).trans
        (wholeLabel_hom _ _ _ i))).symm
  refine Eq.trans ?_ (lift_pointValue f _ _ _ h').symm
  refine (Category.assoc _ _ _).symm.trans ?_
  congr 1
  refine pullback.hom_ext ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (wholeMap f n ≫ ·)
      (pullback.lift_fst _ _ _)).trans ((wholeMap_point f n).trans (pullback.lift_fst _ _ _).symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (wholeMap f n ≫ ·)
      (pullback.lift_snd _ _ _)).trans
        ((wholeMap_markedPoint f n i).trans (pullback.lift_snd _ _ _).symm))

end Map

variable [CharZero k] [IsSeparated X.hom]

/-- **The bundles at the marked points** are the points of `W` at the classes of the labels, up to a
homotopy over the dg algebra. -/
theorem areNaturallyEquivalentOver_classEvaluation
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (hP : PreservesFiniteProductsOfPoints W.obj)
    {f : spectralSpace X W ⟶ representationPoints X W}
    (hf : pairsEnd (partι (operationIncidence X) (tightIncidences X)) (spectralSpace X W) ≫
      (mappingFibration.uncurry f).left ≫ pullback.fst _ _ = tightValue X W) (n : ℕ) :
    AreNaturallyEquivalentOver (Prestack.dgPoints.algebra (prestackPower W (n + 1)))
      (wholeMap f n ≫ markedEvaluation X W n) (classEvaluation X W n) := by
  obtain ⟨h, h₀, h₁, hh⟩ := exists_labelHomotopy hT hP hf
  have := quasicategory_dgAlgebra k
  have hH : ∀ i, ((wholeClassPoints.withLabel X W n i ▷ Δ[1]) ≫ h) ≫ W.proj =
      (fst _ _ ≫ wholeClassPoints.algebra X W n) ≫ toAnimated k := fun i => by
    rw [Category.assoc, hh, whiskerRight_fst_assoc, wholeClassPoints.withLabel_toAlgebras]
    exact (Category.assoc _ _ _).symm
  refine SSet.areNaturallyEquivalentOver_of_overHomotopy
    (T := Over.mk (wholeClassPoints.algebra X W n))
    (Q := Over.mk (Prestack.dgPoints.algebra (prestackPower W (n + 1))))
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (Prestack.isPullback_dgPoints _) (prestackPower W (n + 1)).property)
    (powerPoints _ _ hH) ?_ ?_ (powerPoints_algebra _ _ _)
  · refine (comp_powerPoints _ _ _ _).trans (Eq.trans ?_ (comp_powerPoints _ _
      (markedValue_proj X W n) (wholeMap f n)).symm)
    refine powerPoints_congr ?_ (fun i => ?_) _ _
    · exact (SSet.ι₀_fst_assoc _ _).trans (wholeMap_algebra f n).symm
    · rw [SSet.ι₀_comp_assoc, h₀, wholeMap_markedValue]
  · refine (comp_powerPoints _ _ _ _).trans (powerPoints_congr ?_ (fun i => ?_) _ _)
    · exact SSet.ι₁_fst_assoc _ _
    · rw [SSet.ι₁_comp_assoc, h₁, wholeClassPoints.value]

/-- **The object given by a representation** is, over the tuples with a point of `W` for each class
of labels, the sheaf of the representation at the labels. -/
theorem isGivenAtLabels_restrictToClasses (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hP : PreservesFiniteProductsOfPoints W.obj)
    {f : spectralSpace X W ⟶ representationPoints X W}
    (hf : pairsEnd (partι (operationIncidence X) (tightIncidences X)) (spectralSpace X W) ≫
      (mappingFibration.uncurry f).left ≫ pullback.fst _ _ = tightValue X W)
    {H : Type u} [CommRing H] [HopfAlgebra k H] {η : classifyingPoints k H ⟶ W.obj} {n : ℕ}
    {V : PowerRepresentation k H (n + 1)} {F : (representationFamily X W) _⦋0⦌}
    (hF : IsGivenByRepresentation X η n V F) :
    IsGivenAtLabels X η n V ((restrictToClasses f).app _ F) := by
  obtain ⟨h, E, hE, hFE⟩ := hF
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  have := hq.1
  have key : eqToHom (congrArg (partPoints _) h.symm) ≫ ((restrictToClasses f).app _ F).2.1 =
      wholeMap f n ≫ eqToHom (congrArg (partPoints _) h.symm) ≫ F.2.1 := by
    have e : ∀ {σ σ' : ComposableArrows FactorisationOperad.{u + 1} 0} (h : σ = σ'),
        eqToHom (congrArg (partPoints _) h) ≫ partPoints.map (dgPointsOverMap f.left
            (left_toAlgebras f)) (dgPointsOverMap_toOperation f) σ' =
          partPoints.map (dgPointsOverMap f.left (left_toAlgebras f))
            (dgPointsOverMap_toOperation f) σ ≫ eqToHom (congrArg (partPoints _) h) := by
      rintro σ _ rfl
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ F.2.1) (e h.symm)).trans (Category.assoc _ _ _))
  refine ⟨h, E, hE, (congrArg (AreNaturallyEquivalentOver (moduleFamilyProj k) · _) key).mpr ?_⟩
  refine CatTransfer.areNaturallyEquivalentOver_trans hq
    (CatTransfer.areNaturallyEquivalentOver_comp_left (wholeMap f n) hFE) ?_
  rw [← Category.assoc]
  exact (areNaturallyEquivalentOver_classEvaluation hT hP hf n).comp_of_comm
    (Prestack.sectionMap _ E) (lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)))
    (by rw [Prestack.sectionMap_proj, comp_lift, Category.comp_id, SSet.comp_const])

end SatakeTheory
