import Canon.Lemmas.DerivedGeometry.PullbackHomotopyComp
import Canon.Lemmas.DerivedGeometry.PullbackHomotopyInvertible
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.GivenAtLabels
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.TrivialClasses
import Canon.Lemmas.SatakeTheory.Unique.Generation.Proofs.CobarLimits
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.Proofs.PointValue
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.SectionPush

/-!
# The trivial bundles over one label

The values of the trivial bundles at the points of tuples are the trivial torsor, up to homotopy
over the algebras.  So over one label, where a bundle is its value, pullback along the trivial
bundles is pullback along the trivial torsor.

## Main results

* `SatakeTheory.exists_homotopy_valueAtPoint`: the values of the trivial bundles.
* `SatakeTheory.nonempty_iso_sectionAt`: pullback along the trivial bundles.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement CartesianMonoidalCategory SSet LanglandsSpectral
open LanglandsTheory.UnitAssociative (steps)
open DerivedGeometry.Prestack (Hom.points sheafPullback toPoint)

noncomputable section

namespace SatakeTheory

section Homotopy

variable {k : Type u} [Field k] [CharZero k]

/-- Homotopic maps of prestacks have isomorphic pullbacks. -/
theorem nonempty_iso_sheafPullback {U V : Prestack k} {f g : U ⟶ V}
    {H : U.points ⊗ Δ[1] ⟶ V.points} (hH : H ≫ V.proj = fst _ _ ≫ U.proj)
    (h₀ : ι₀ ≫ H = Hom.points f) (h₁ : ι₁ ≫ H = Hom.points g) :
    Nonempty (sheafPullback f ≅ sheafPullback g) := by
  have := quasicategory_dgAlgebra k
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have h : AreNaturallyEquivalent (Prestack.underlyingPullback f) (Prestack.underlyingPullback g) :=
    ⟨Prestack.pullbackHomotopy H hH, Prestack.lift_const_pullbackHomotopy f H hH _ h₀,
      Prestack.lift_const_pullbackHomotopy g H hH _ h₁,
      Prestack.isInvertibleTransformation_pullbackHomotopy
        (isCoCartesianFamily_moduleFamilyProj k) H hH⟩
  have := Prestack.quasicategory_qcoh U
  have := Prestack.quasicategory_qcoh V
  exact h.nonempty_iso_hoFunctor

/-- Homotopic maps have graphs with isomorphic pullbacks. -/
theorem nonempty_iso_sheafPullback_graph {U V : Prestack k} {f g : U ⟶ V}
    {H : U.points ⊗ Δ[1] ⟶ V.points} (hH : H ≫ V.proj = fst _ _ ≫ U.proj)
    (h₀ : ι₀ ≫ H = Hom.points f) (h₁ : ι₁ ≫ H = Hom.points g) :
    Nonempty (sheafPullback (Prestack.prod.lift f (𝟙 U)) ≅
      sheafPullback (Prestack.prod.lift g (𝟙 U))) := by
  refine nonempty_iso_sheafPullback (H := pullback.lift H (fst _ _) hH) ?_ ?_ ?_
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ U.proj) (pullback.lift_snd _ _ _))
  · refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (h₀.trans (pullback.lift_fst _ _ _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((SSet.ι₀_fst _).trans (pullback.lift_snd _ _ _).symm))
  · refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (h₁.trans (pullback.lift_fst _ _ _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((SSet.ι₁_fst _).trans (pullback.lift_snd _ _ _).symm))

end Homotopy

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {i : Fin (FactorisationOperad.toFinPtd.{u + 1}.obj (steps 1)).card}

/-- The value of a constant point at a class. -/
theorem lift_ofPoint_value {K : SSet.{u + 1}} (π : Prestack.point k ⟶ W)
    (t : K ⟶ (operationTuples X).left) (x : K ⟶ (labelsOver X).left)
    (h : (t ≫ spectralSpace.ofPoint X π) ≫ (spectralSpace X W).hom = x ≫ (labelsOver X).hom) :
    pullback.lift (t ≫ spectralSpace.ofPoint X π) x h ≫ labelledSpace.classValue X W =
      t ≫ operationTuples.toAlgebras X ≫ Hom.points π := by
  refine (Category.assoc _ _ _).symm.trans (spectralSpace.ofPoint_value π t ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
    (pullback.lift_fst _ _ _))

/-- The value at a label of a point of the spaces of representations. -/
theorem lift_valueAtLabel {f : spectralSpace X W ⟶ representationPoints X W} {K : SSet.{u + 1}}
    (t : K ⟶ (spectralSpace X W).left) (x : K ⟶ (labelsOver X).left)
    (h : t ≫ (spectralSpace X W).hom = x ≫ (labelsOver X).hom)
    (h' : (t ≫ f.left) ≫ (representationPoints X W).hom = x ≫ (labelsOver X).hom) :
    pullback.lift (t ≫ f.left) x h' ≫ valueAtLabel X W =
      pullback.lift t x h ≫ labelledSpace.pointValue f := by
  have h'' : (t ≫ f.left) ≫ (representationPoints X W).hom =
      (x ≫ (labelIncidence X).left) ≫ (operationIncidence X).hom := by
    rw [h', Category.assoc, Over.w (labelIncidence X)]
  refine Eq.trans ?_ (lift_pointValue f t x h h'').symm
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, mappingFibration.pairsEnd, pullback.lift_fst, pullback.lift_fst,
      pullback.lift_fst]
  · rw [Category.assoc, mappingFibration.pairsEnd, pullback.lift_snd, pullback.lift_snd,
      pullback.lift_snd_assoc]

variable [CharZero k] [IsSeparated X.hom]

/-- **The trivial bundles have the value of the trivial torsor** at the point, up to homotopy. -/
theorem exists_homotopy_valueAtPoint (hP : PreservesFiniteProductsOfPoints W.obj)
    {f : spectralSpace X W ⟶ representationPoints X W}
    (hf : mappingFibration.pairsEnd (partι (operationIncidence X) (tightIncidences X))
      (spectralSpace X W) ≫ (mappingFibration.uncurry f).left ≫ pullback.fst _ _ = tightValue X W)
    (π : Prestack.point k ⟶ W) :
    let K := operationPrestack _ _ (OneLabel.leftFibrations_lift_tuples X)
      (Operation.identity (steps 1) i)
    ∃ h : K.points ⊗ Δ[1] ⟶ W.points,
      ι₀ ≫ h = Hom.points (sectionAt (trivialBundles π f) _ ≫ valueAtPoint X W (i := i)) ∧
      ι₁ ≫ h = Hom.points (Prestack.toPoint K ≫ π) ∧ h ≫ W.proj = fst _ _ ≫ K.proj := by
  intro K
  let := DivisionRing.toRatAlgebra (R := k)
  obtain ⟨h, h₀, h₁, hh⟩ := exists_labelHomotopy (isEquivalence_toAnimated k) hP hf
  obtain ⟨y, hy, e⟩ := exists_points_valueAtPoint X W (i := i)
  let s := trivialBundles π f
  let u : K.points ⟶ (operationTuples X).left := pullback.snd _ _
  let g := operationPointsMap (section_toOperation s) (Operation.identity (steps 1) i)
  have hg : g ≫ pullback.snd _ _ = (u ≫ spectralSpace.ofPoint X π) ≫ f.left :=
    (operationPointsMap_snd _ _).trans (Category.assoc _ _ _).symm
  have h' : ((u ≫ spectralSpace.ofPoint X π) ≫ f.left) ≫ (representationPoints X W).hom =
      (g ≫ y) ≫ (labelsOver X).hom :=
    (congrArg (· ≫ _) hg.symm).trans ((Category.assoc _ _ _).trans ((congrArg (g ≫ ·) hy).trans
      (Category.assoc _ _ _).symm))
  have h'' : (u ≫ spectralSpace.ofPoint X π) ≫ (spectralSpace X W).hom =
      (g ≫ y) ≫ (labelsOver X).hom :=
    ((congrArg (_ ≫ ·) (Over.w f)).symm.trans (Category.assoc _ _ _).symm).trans h'
  have e' : pullback.lift (u ≫ spectralSpace.ofPoint X π) (g ≫ y) h'' ≫
      labelledSpace.classValue X W = Hom.points (Prestack.toPoint K ≫ π) :=
    (lift_ofPoint_value π u _ h'').trans (Category.assoc _ _ _).symm
  refine ⟨(pullback.lift (u ≫ spectralSpace.ofPoint X π) (g ≫ y) h'' ▷ Δ[1]) ≫ h, ?_, ?_, ?_⟩
  · rw [SSet.ι₀_comp_assoc, h₀]
    refine (lift_valueAtLabel _ _ _ h').symm.trans (Eq.trans ?_ (congrArg (g ≫ ·) e).symm)
    refine Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _)
    refine pullback.hom_ext ?_ ?_
    · exact (pullback.lift_fst _ _ _).trans (hg.symm.trans ((congrArg (g ≫ ·)
        (pullback.lift_fst _ _ _)).symm.trans (Category.assoc _ _ _).symm))
    · exact (pullback.lift_snd _ _ _).trans ((congrArg (g ≫ ·)
        (pullback.lift_snd _ _ _)).symm.trans (Category.assoc _ _ _).symm)
  · rw [SSet.ι₁_comp_assoc, h₁]
    exact e'
  · rw [Category.assoc, hh, whiskerRight_fst_assoc]
    rw [← labelledSpace.classValue_proj]
    exact congrArg (fst _ _ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ W.proj) e').trans (Prestack.Hom.points_proj _)))

/-- **The trivial bundles over one label** are the trivial torsor. -/
theorem nonempty_iso_sectionAt (hP : PreservesFiniteProductsOfPoints W.obj)
    {f : spectralSpace X W ⟶ representationPoints X W}
    (hf : mappingFibration.pairsEnd (partι (operationIncidence X) (tightIncidences X))
      (spectralSpace X W) ≫ (mappingFibration.uncurry f).left ≫ pullback.fst _ _ = tightValue X W)
    (π : Prestack.point k ⟶ W) :
    Nonempty (sheafPullback (Prestack.prod.lift (valueAtPoint X W (i := i))
        (representationTuple X W (Operation.identity (steps 1) i))) ⋙
          sheafPullback (sectionAt (trivialBundles π f) _) ≅
      sheafPullback (Prestack.prod.lift (toPoint _ ≫ π) (𝟙 _))) := by
  obtain ⟨h, h₀, h₁, hh⟩ := exists_homotopy_valueAtPoint hP hf π (i := i)
  obtain ⟨e⟩ := nonempty_iso_sheafPullback_graph hh h₀ h₁
  have hs : sectionAt (trivialBundles π f) (Operation.identity (steps 1) i) ≫
      representationTuple X W (Operation.identity (steps 1) i) = 𝟙 _ :=
    (operationPrestackMap_comp _ _ _ _ _ _ _ _ (Over.w (trivialBundles π f)) (Category.id_comp _)
      (Category.id_comp _)).trans (operationPrestackMap_id _ _ rfl _ _)
  refine ⟨eqToIso ?_ ≪≫ e⟩
  rw [← Prestack.sheafPullback_comp]
  refine congrArg sheafPullback (Prestack.prod.hom_ext ?_ ?_)
  · rw [Category.assoc, Prestack.prod.lift_fst, Prestack.prod.lift_fst]
  · rw [Category.assoc, Prestack.prod.lift_snd, Prestack.prod.lift_snd, hs]

end SatakeTheory
