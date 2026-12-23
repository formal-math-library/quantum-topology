import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.ColourValues
import Canon.Lemmas.SatakeTheory.Unique.MappedFibre
import Canon.Lemmas.SatakeTheory.Unique.Representations.Proofs.Functor

/-!
# The sheaves over one label of representations, with their maps

Sheaves over one label on the spaces of bundles are sheaves on the prestack of bundles on the formal
neighbourhood of a moving point.  The one of a representation is its sheaf on the classifying stack,
pulled back along the value at the point, and likewise for maps of representations.

## Main definitions and results

* `SatakeTheory.valueAtPoint X W`: the value at the point.
* `SatakeTheory.nonempty_toFiber_representationFunctor`: the functor on maps.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement CartesianMonoidalCategory SSet LanglandsSpectral
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  {i : Fin (FactorisationOperad.toFinPtd.{u + 1}.obj (steps 1)).card}

/-- The points over the colour with one label have one label. -/
theorem range_le_oneLabelPart : Subcomplex.range (pullback.snd _ _ :
      operationPoints (valuedTuples.toOperation X W) (Operation.identity (steps 1) i) ⟶ _) ≤
    oneLabelPart X W := by
  rintro d _ ⟨x, rfl⟩ θ
  refine existsUnique_label ?_
  let c : (Δ[0] : SSet.{u + 1}) ⟶ nerve FactorisationOperation.{u + 1} :=
    SSet.const (nerveEquiv.symm (Operation.identity (steps 1) i))
  let ω := valuedTuples.toOperation X W
  have h₁ := NatTrans.naturality_apply (pullback.snd c ω ≫ (valuedTuples X W).hom) θ x
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := c) (g := ω))
    _) ((pullback c ω).map θ x)
  exact (congrArg (fun t => FactorisationOperation.colour
    ((((operationTuples X).hom ≫ fst _ _).app _ t).obj 0)) h₁.symm).trans
      (congrArg (fun s : ComposableArrows FactorisationOperation.{u + 1} 0 =>
        FactorisationOperation.colour (s.obj 0)) h₂.symm)

/-- **The value at the point** of a map to `W` from the formal neighbourhood of a moving point. -/
def valueAtPoint : operationPrestack _ _ (leftFibrations_representationPoints X W)
    (Operation.identity (steps 1) i) ⟶ W :=
  operationPrestackMap (evaluateLabels_toOperation X W) (evaluateLabels_toAlgebras X W)
    (leftFibrations_lift_valuedTuples X W) _ _ ≫
      operationValue _ (onlyValue_proj X W) (range_le_oneLabelPart X W)

variable [CharZero k] {W} {H : Type u} [CommRing H] [Bialgebra k H]
  {g : nerve (ComoduleTuple k H) ⟶ (Prestack.QCohTensor W : SSet.{u + 1})}
  (hg : IsSymMonFunctor (ComoduleTuple.proj k H) (Prestack.qcohProj W) g)

/-- **The sheaves over one label of representations, with their maps**, are the sheaves on `W`,
pulled back along the value at the moving point. -/
theorem nonempty_toFiber_representationFunctor (hi : ∀ s, s = i) :
    Nonempty ((representationFunctor X hg).toFiber ≅
      nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map (repObjects hg.1)) ⋙
        mapHomotopyCategory ((truncation 2).map (Prestack.underlyingPullback
          (valueAtPoint X W))) ⋙ colourFiber (leftFibrations_representationPoints X W) hi) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := quasicategory_valuedSheaves X W
  let M := mapHomotopyCategory ((truncation 2).map (repObjects hg.1))
  let v := operationValue (leftFibrations_lift_valuedTuples X W) (onlyValue_proj X W)
    (range_le_oneLabelPart X W (i := i))
  let c := colourObjects (leftFibrations_lift_valuedTuples X W) hi
  let r := fibreMap (pullFromValues X W) (pullFromValues_proj X W) (nerveEquiv.symm (steps 1))
  obtain ⟨e⟩ := nonempty_toFiber_valueFunctor (onlyValue_proj X W)
    (isCoCartesianFibration_moduleFamilyProj k) (hasPartitionExtensions_moduleFamilyProj k)
    (Prestack.isSymmetricMonoidal_qcoh W).isCoCartesianFibration
    (fun h => mem_chainsInto_oneLabelPart h) hg (leftFibrations_valuedPoints X W)
    (liftsAlongOutputs_valuedPoints X W) (hasTuples_valuedSheaves X W)
    (leftFibrations_lift_valuedTuples X W) hi (range_le_oneLabelPart X W)
  obtain ⟨e'⟩ := OneLabelFunctor.nonempty_toFiber_map (pullFromValues_proj X W)
    (valuedFunctor X hg) (pullFromValues_comp_indexFunctor X W) (keepsAt_pullFromValues X W)
    (hasTuples_valuedSheaves X W) (hasTuples_representationFamily X W)
    (L := nerveToHo ⋙ M ⋙ mapHomotopyCategory ((truncation 2).map
      (Prestack.underlyingPullback v)) ⋙ mapHomotopyCategory ((truncation 2).map c)) e
  have h := colourObjects_fibreMap (evaluateLabels_toOperation X W) (evaluateLabels_toAlgebras X W)
    (leftFibrations_lift_valuedTuples X W) (leftFibrations_representationPoints X W) hi
    (G := dgPointsOverMap (evaluateLabels X W).left (evaluateLabels_toAlgebras X W))
    (by rw [dgPointsOverMap, pullback.lift_fst_assoc, Category.assoc, evaluateLabels_toOperation])
    (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)
  have h' : (Prestack.underlyingPullback v ≫ c) ≫ r = Prestack.underlyingPullback
      (valueAtPoint X W) ≫ colourObjects (leftFibrations_representationPoints X W) hi :=
    (Category.assoc _ _ _).trans ((congrArg (Prestack.underlyingPullback v ≫ ·) h).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ colourObjects _ hi)
        (Prestack.underlyingPullback_trans _ v))))
  have h₂ := (congrArg (· ⋙ mapHomotopyCategory ((truncation 2).map r))
    (mapHomotopyCategory_comp (Prestack.underlyingPullback v) c).symm).trans
      ((mapHomotopyCategory_comp _ r).symm.trans ((congrArg (fun f => mapHomotopyCategory
        ((truncation 2).map f)) h').trans (mapHomotopyCategory_comp _ _)))
  exact ⟨e' ≪≫ Functor.isoWhiskerLeft nerveToHo (Functor.isoWhiskerLeft M
    (Functor.isoWhiskerRight (eqToIso h₂)
      (fibreToFiber (representationFamily.proj X W) (nerveEquiv.symm (steps 1)))))⟩

end SatakeTheory
