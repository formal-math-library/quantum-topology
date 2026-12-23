import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.IndependentCounits
import Canon.Lemmas.SatakeTheory.Existence.SeparateTuples
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.TrivialClasses
import Canon.Lemmas.SatakeTheory.Unique.Generation.Proofs.CobarLimits
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.BundleValues
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.SectionFactor
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.TransportSquares

/-!
# Counits along the trivial bundles pull back along joins

The trivial bundles are a section over the tuples of the spaces on which representations live.
Along the operator that joins the labels of a separate object of the factorisation operad, counits
at the steps pull back to a tuple of counits on the points over an output.  For such a point is a
tuple with a value in the classifying stack at every label, and these values are independent.

## Main results

* `SatakeTheory.MainEquivalence.isPointwiseEquivalence_lift_values`: points over separate labels have
  independent values.
* `SatakeTheory.MainEquivalence.pullsCounits_joinLabels`: counits pull back along joins.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite InfinityCat SSet DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement ClassicalLanglands CartesianMonoidalCategory
  LanglandsSpectral
open Limits (pullback pullback.fst pullback.snd pullback.lift pullback.condition Fan IsLimit)
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.LocalHecke (colourIdentity)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

section Labels

variable {V : SSet.{u + 1}} {ω : V ⟶ nerve FactorisationOperation.{u + 1}}
  {a : V ⟶ animatedAlgebras k} {hV : leftFibrations (lift ω a)} {Y : FactorisationOperad.{u + 1}}
  {c : Fin Y.index.card}
  (M : OutputMaps (π := FactorisationOperad.toFinPtd.{u + 1}) hV (joinLabels Y) c)

/-- The only label of an input. -/
def inputLabel (i : Fin M.card) : labelPresheaf.{u}.obj
    (op (colourIdentity (steps.{u + 1} (labelCount Y)) (M.input i))) :=
  ⟨⟨(0 : Fin 1), rfl⟩⟩

/-- **The labels of an output** are the labels that join to it. -/
theorem bijective_inputLabel : Function.Bijective fun i => labelPresheaf.{u}.map
    (toInputPosition (π := FactorisationOperad.toFinPtd.{u + 1}) (f := joinLabels Y)
      ((M.mem_range (M.input i)).2 ⟨i, rfl⟩)).op (inputLabel M i) := by
  have hi : ∀ i, joinIndex Y (M.input i) = some c := fun i =>
    (M.mem_range (M.input i)).2 ⟨i, rfl⟩
  constructor
  · intro i i' h
    have h' : joinLabel Y (M.input i) c (hi i) (0 : Fin 1) =
        joinLabel Y (M.input i') c (hi i') (0 : Fin 1) := congrArg (fun l => l.down.1) h
    refine M.strictMono.injective ((eq_numberOf (hi i) (0 : Fin 1)).trans (Eq.trans ?_
      (eq_numberOf (hi i') (0 : Fin 1)).symm))
    rw [h']
  · rintro ⟨⟨l, hl⟩⟩
    obtain ⟨i, hi'⟩ := (M.mem_range (numberOf c hl l)).1
      (congrArg some (labelPosition_numberOf hl l))
    have key : ∀ a (h : joinIndex Y a = some c), a = numberOf c hl l →
        joinLabel Y a c h (0 : Fin 1) = l := by
      rintro _ h rfl
      exact joinLabel_numberOf hl l h (0 : Fin 1)
    exact ⟨i, congrArg ULift.up (Subtype.ext (key _ (hi i) hi'))⟩

end Labels

variable {ρ : FactorisationOperation.{u + 1}}

/-- The trivial bundles have one value at every label. -/
theorem ofPoint_spectralValue (π : point k ⟶ W) (j : labelPresheaf.{u}.obj (op ρ)) :
    spectralPrestack.ofPoint X π ρ ≫ spectralValue X W j = toPoint _ ≫ π := by
  let p : operationPoints ((operationTuples X).hom ≫ fst _ _) ρ ⟶ _ := pullback.snd _ _
  let F : operationPoints ((operationTuples X).hom ≫ fst _ _) ρ ⟶
    operationPoints (spectralSpace.toOperation X W) ρ :=
      operationPointsMap (spectralSpace.ofPoint_toOperation (X := X) π) ρ
  have hF : F ≫ pullback.snd _ _ = p ≫ spectralSpace.ofPoint X π :=
    operationPointsMap_snd (spectralSpace.ofPoint_toOperation (X := X) π) ρ
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  refine (comp_spectralValue F j).trans ((spectralSpace.ofPoint_value π p ?_).trans
    (Category.assoc _ _ _).symm)
  exact (pullback.lift_fst _ _ _).trans hF

section

variable [IsSeparated X.hom] [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hW : PreservesFiniteProductsOfPoints W.obj) {φ : spectralSpace X W ⟶ representationPoints X W}
  (hφ : mappingFibration.pairsEnd (partι (operationIncidence X) (tightIncidences X))
    (spectralSpace X W) ≫ (mappingFibration.uncurry φ).left ≫ pullback.fst _ _ = tightValue X W)
include hT hW hφ

/-- **Over separate labels** the spaces of representations are the product of the tuples with the
values, and with maps that agree with these up to homotopy. -/
theorem isPointwiseEquivalence_lift_values (hρ : (FactorisationOperation.colour ρ).cluster = ⊥)
    {n : ℕ} (e : Fin n ≃ labelPresheaf.{u}.obj (op ρ))
    {u : Fin n → (representationPrestack X W ρ ⟶ W)}
    (hu : ∀ i, AreNaturallyEquivalentOver W.proj (Hom.points (bundleValueAt X W (e i)))
      (Hom.points (u i))) :
    IsPointwiseEquivalence (prod.lift (toPrestackPower u) (representationTuple X W ρ)) := by
  refine isPointwiseEquivalence_lift_representationTuple hT hW hφ hρ (powerIsLimit W n) e
    (v' := toPrestackPower fun i => spectralValue X W (e i)) (toPrestackPower_powerMember _)
      (areNaturallyEquivalentOver_power fun i => ?_)
  have h₁ : (toRepresentationPrestack ρ φ ≫ toPrestackPower u) ≫ powerMember W n i =
      toRepresentationPrestack ρ φ ≫ u i := by rw [Category.assoc, toPrestackPower_powerMember]
  have h₂ := toPrestackPower_powerMember (fun i => spectralValue X W (e i)) i
  have := animatedAlgebras.quasicategory k
  have := W.property.innerFibration
  have : Quasicategory W.points := quasicategory_of_innerFibration W.proj
  have h₃ := areNaturallyEquivalentOver_trans (areNaturallyEquivalentOver_symm
    (CatTransfer.areNaturallyEquivalentOver_comp_left (Hom.points (toRepresentationPrestack ρ φ))
      (hu i))) (areNaturallyEquivalentOver_bundleValueAt hT hW hφ (e i))
  exact (congrArg₂ (fun a b : spectralPrestack X W ρ ⟶ W => AreNaturallyEquivalentOver W.proj
    (Hom.points a) (Hom.points b)) h₁ h₂).mpr h₃

end

section

variable {π : point k ⟶ W} {φ : spectralSpace X W ⟶ representationPoints X W}
  {hω : (trivialBundles π φ).left ≫ representationPoints.toOperation X W =
    operationTuples.toOperation X}
  {ha : (trivialBundles π φ).left ≫ representationPoints.toAlgebras X W =
    operationTuples.toAlgebras X}

/-- The values of the trivial bundles. -/
theorem areNaturallyEquivalentOver_trivialBundles [IsSeparated X.hom] [Algebra ℚ k]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (hW : PreservesFiniteProductsOfPoints W.obj)
    (hφ : mappingFibration.pairsEnd (partι (operationIncidence X) (tightIncidences X))
      (spectralSpace X W) ≫ (mappingFibration.uncurry φ).left ≫ pullback.fst _ _ = tightValue X W)
    (j : labelPresheaf.{u}.obj (op ρ)) :
    AreNaturallyEquivalentOver W.proj (Hom.points (operationPrestackMap hω ha
      (leftFibrations_representationPoints X W) (leftFibrations_lift_operationTuples X) ρ ≫
        bundleValueAt X W j)) (Hom.points (toPoint (tuplePrestack X ρ) ≫ π)) := by
  have h := CatTransfer.areNaturallyEquivalentOver_comp_left
    (Hom.points (spectralPrestack.ofPoint X π ρ))
    (areNaturallyEquivalentOver_bundleValueAt hT hW hφ j)
  have e : spectralPrestack.ofPoint X π ρ ≫ toRepresentationPrestack ρ φ =
      operationPrestackMap hω ha (leftFibrations_representationPoints X W)
        (leftFibrations_lift_operationTuples X) ρ :=
    operationPrestackMap_comp (left_toOperation φ) (left_toAlgebras φ) _ _ _ _ _ ρ rfl _ _
  rw [← e, Category.assoc, ← ofPoint_spectralValue π j]
  exact h

end

attribute [local instance] DivisionRing.toRatAlgebra

variable [CharZero k] [IsSeparated X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {η : classifyingPoints k H ⟶ W.obj} (hη : IsClassifyingStack k H η)
  {π : point k ⟶ W} {φ : spectralSpace X W ⟶ representationPoints X W}
  (hφ : mappingFibration.pairsEnd (partι (operationIncidence X) (tightIncidences X))
    (spectralSpace X W) ≫ (mappingFibration.uncurry φ).left ≫ pullback.fst _ _ = tightValue X W)
  {hω : (trivialBundles π φ).left ≫ representationPoints.toOperation X W =
    operationTuples.toOperation X}
  {ha : (trivialBundles π φ).left ≫ representationPoints.toAlgebras X W =
    operationTuples.toAlgebras X}
  {Y : FactorisationOperad.{u + 1}} (hY : IsSeparate Y) {c : Fin Y.index.card}
  {M : OutputMaps (π := FactorisationOperad.toFinPtd.{u + 1})
    (leftFibrations_representationPoints X W) (joinLabels Y) c}
  (N : LiftedMaps (leftFibrations_representationPoints X W) (leftFibrations_lift_operationTuples X)
    hω ha M)

include hη hφ hY in
/-- **Counits along the trivial bundles** pull back to a tuple of counits along the joins of
separate labels. -/
theorem pullsCounits_joinLabels : N.PullsCounits := by
  have hT := isEquivalence_toAnimated k
  have hW := hη.2.1.2.1
  obtain ⟨E, l, p, hl, hp, hpa, hlp⟩ := exists_affine_factor (q := toPoint W)
    W.property (hasAffineDiagonal_of_isClassifyingStack hη) (s := π) (toPoint_ext _ _)
  have hE : IsPointwiseEquivalence (toPoint E) := hl.of_comp_left (by
    rw [toPoint_ext (l ≫ toPoint E) (𝟙 _)]
    exact isPointwiseEquivalence_id _)
  have := animatedAlgebras.quasicategory k
  have := W.property.innerFibration
  have : Quasicategory W.points := quasicategory_of_innerFibration W.proj
  let ρ : FactorisationOperation.{u + 1} := ⟨_, Y, joinLabels Y, c⟩
  have hρ : (FactorisationOperation.colour ρ).cluster = ⊥ := hY c
  have hs : ∀ σ, IsPointwiseEquivalence (operationPrestackMap hω ha
      (leftFibrations_representationPoints X W) (leftFibrations_lift_operationTuples X) σ ≫
        representationTuple X W σ) := fun σ => by
    rw [section_representationTuple]
    exact isPointwiseEquivalence_id _
  constructor
  · intro x y θ hθ
    let u := fun i => M.toInput i ≫ bundleValueAt X W (inputLabel M i)
    have hv : IsPointwiseEquivalence (prod.lift (toPrestackPower u) (representationTuple X W ρ)) :=
      isPointwiseEquivalence_lift_values hT hW hφ hρ (Equiv.ofBijective _ (bijective_inputLabel M))
        fun i => (M.isOperationMap_toInput i).bundleValueAt (inputLabel M i)
    refine areCounits_of_pulledCounits hp hE hpa (Fin M.card) (hs ρ) (powerIsLimit W _) hv _ id
      Function.injective_id (fun i hi => absurd rfl (hi i)) fun i => Nonempty.some ?_
    -- the points over the step are the tuples with one value
    let σ := colourIdentity (steps.{u + 1} (labelCount Y)) (M.input i)
    have hσ : (FactorisationOperation.colour σ).cluster = ⊥ := Setoid.ext fun a b => by
      obtain rfl : a = b := Subsingleton.elim (α := Fin 1) a b
      exact iff_of_true (Setoid.refl' _ _) (Setoid.refl' _ _)
    let e : Unit ≃ labelPresheaf.{u}.obj (op σ) := Equiv.ofBijective (fun _ => inputLabel M i)
      ⟨fun _ _ _ => rfl, fun ⟨⟨l, hl⟩⟩ =>
        ⟨(), congrArg ULift.up (Subtype.ext (Subsingleton.elim (α := Fin 1) _ _))⟩⟩
    have hlim : IsLimit (Fan.mk W fun _ : Unit => 𝟙 W) := Fan.IsLimit.mk _ (fun s => s.proj ())
      (fun s j => Category.comp_id _) fun s m hm => (Category.comp_id m).symm.trans (hm ())
    have hu : IsPointwiseEquivalence (prod.lift (bundleValueAt X W (inputLabel M i))
        (representationTuple X W σ)) :=
      isPointwiseEquivalence_lift_representationTuple hT hW hφ hσ (P := W) (J := Unit)
        (v' := spectralValue X W (inputLabel M i)) hlim e (fun _ => Category.comp_id _)
          (areNaturallyEquivalentOver_bundleValueAt hT hW hφ _)
    -- the value of the trivial bundles lifts to `E`
    have hw : toPoint (tuplePrestack X σ) ≫ π = (toPoint _ ≫ l) ≫ p := by
      rw [Category.assoc, hlp]
    obtain ⟨z, hz⟩ := exists_lift_of_equivalent hp (z := toPoint _ ≫ l)
      (g := operationPrestackMap hω ha (leftFibrations_representationPoints X W)
        (leftFibrations_lift_operationTuples X) σ ≫ bundleValueAt X W (inputLabel M i))
          (hw ▸ areNaturallyEquivalentOver_symm
            (areNaturallyEquivalentOver_trivialBundles hT hW hφ (inputLabel M i)))
    exact nonempty_pulledCounit (hθ i) (N.toInput_comp i) (toPrestackPower_powerMember u i).symm hp
      hE (hs σ) hu hz
  · intro x y θ hθ
    have : IsIso N.toOutput :=
      isIso_of_isOperationMap (keepsLabelsAt_id Y _) N.isOperationMap_toOutput
    exact isCounit_pulledArrow N.toOutput_comp (isPointwiseEquivalence_of_isOperationMap
      M.isOperationMap_toOutput (keepsLabelsAt_id Y _))
        (isPointwiseEquivalence_of_isIso N.toOutput) hθ

end SatakeTheory.MainEquivalence

end
