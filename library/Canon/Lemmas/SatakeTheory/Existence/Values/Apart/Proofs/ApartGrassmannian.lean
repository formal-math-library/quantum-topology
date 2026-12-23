import Canon.Lemmas.SatakeTheory.Existence.Strata.DiagonalSupport
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ApartSteps
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.FirstGrassmannian
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.DisjointClasses

/-!
# Steps at disjoint labels and the Grassmannian

A step of a tuple with a frame is a point of the Grassmannian, and so is a chain with one step at
disjoint labels.  So the chains with a frame and a step for each of several disjoint labels map to
the Grassmannian of these labels, and to copies of that of one label, of which their maps are
families.

## Main definitions and results

* `SatakeTheory.LocalHecke.stepGrassmannian`, `SatakeTheory.LocalHecke.labelsGrassmannian`: steps as
  points of the Grassmannian.
* `SatakeTheory.LocalHecke.apartPoint`, `SatakeTheory.LocalHecke.apartJoin`: the steps, and their join.
* `SatakeTheory.LocalHecke.isJoint_apartPoint`: maps are families.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperation (colour heckeInputs labelMap Label)
open DerivedGeometry.ClassicalPrestack (restrictPointsLift)

namespace SatakeTheory.LocalHecke

section Operations

variable (n : ℕ) (a : Fin (n + 1))

/-- A step of a tuple has no order. -/
theorem isParallel_colourIdentity (Y : FactorisationOperad.{u + 1}) (r : Fin Y.index.card)
    (hr : (Y.colour r).isHecke = true) : IsParallel (colourIdentity Y r) :=
  isParallel_of_isUnaryMap (isUnaryMap_id Y) r hr

/-- The operation that singles out a step. -/
@[reducible] def memberOperation : FactorisationOperation.{u + 1} :=
  ⟨steps (n + 1), _, SatakeTheory.positionMap (steps (n + 1)) a, (0 : Fin 1)⟩

theorem isParallel_memberOperation : IsParallel (memberOperation.{u} n a) :=
  isParallel_of_isUnaryMap (isUnaryMap_positionMap (steps (n + 1)) a) (0 : Fin 1) rfl

/-- The step that is singled out. -/
@[reducible] def memberStep : memberOperation.{u} n a ⟶ colourIdentity (steps (n + 1)) a :=
  toInputIdentity (positionIndex_self a 0)

/-- The step that is singled out, alone. -/
@[reducible] def aloneStep :
    memberOperation.{u} n a ⟶ FactorisationOperation.identity (heckeColour.{u} 0) :=
  toOutputIdentity (0 : Fin 1) (SatakeTheory.positionMap (steps.{u + 1} (n + 1)) a)

theorem reachesSteps_memberStep : ReachesSteps (memberStep.{u} n a) :=
  (isUnaryMap_positionMap (steps (n + 1)) a).reachesSteps_toInputIdentity (positionIndex_self a 0)

theorem reachesSteps_aloneStep : ReachesSteps (aloneStep.{u} n a) :=
  (isUnaryMap_positionMap (steps (n + 1)) a).reachesSteps_toOutputIdentity (0 : Fin 1)

/-- The operation that makes labels disjoint. -/
@[reducible] def separateOperation : FactorisationOperation.{u + 1} :=
  ⟨_, _, separateLabels n, (0 : Fin 1)⟩

theorem isParallel_separateOperation : IsParallel (separateOperation.{u} n) :=
  isParallel_of_isUnaryMap (isUnaryMap_separateLabels n) (0 : Fin 1) rfl

/-- The step before its labels are made disjoint. -/
@[reducible] def joinedStep :
    separateOperation.{u} n ⟶ FactorisationOperation.identity (heckeColour.{u} n) :=
  toInputIdentity (f := separateLabels.{u + 1} n) (r := (0 : Fin 1)) rfl

/-- The step with disjoint labels. -/
@[reducible] def separateStep : separateOperation.{u} n ⟶
    colourIdentity (FactorisationOperad.single ⟨n, ⊥, true⟩) (0 : Fin 1) :=
  toOutputIdentity (0 : Fin 1) (separateLabels.{u + 1} n)

theorem reachesSteps_joinedStep : ReachesSteps (joinedStep.{u} n) :=
  (isUnaryMap_separateLabels n).reachesSteps_toInputIdentity rfl

theorem reachesSteps_separateStep : ReachesSteps (separateStep.{u} n) :=
  (isUnaryMap_separateLabels n).reachesSteps_toOutputIdentity (0 : Fin 1)

end Operations

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H)

include hH in
/-- **Chains with a frame over a part with the same labels** are those over the whole. -/
theorem isPointEquivalence_firstTransport {ρ σ : FactorisationOperation.{u + 1}}
    (hρ : IsParallel ρ) (hσ : IsParallel σ) {f : ρ ⟶ σ} (hr : ReachesSteps f)
    (hi : Function.Injective (labelMap f))
    (hc : ∀ {i j}, (colour σ).cluster i j → (colour ρ).cluster (labelMap f i) (labelMap f j)) :
    IsPointEquivalence (firstTransport hL hρ hσ f) :=
  ⟨bijective_map_firstTransport hL hH hρ hσ hr, fun y => exists_hom_firstTransport hL hH hρ hσ hr
    ⟨fun _ _ h => congrArg (fun i => (labelledPoints hL σ).point i y.1) (hi h), fun _ _ h =>
      isDisjoint_labelledPoints hL (fun h' => h (hc h')) y.1⟩⟩

section Steps

variable (n : ℕ) (a : Fin (n + 1))

include hH in
theorem isPointEquivalence_memberStep : IsPointEquivalence (firstTransport hL
    (isParallel_memberOperation n a) (isParallel_colourIdentity (steps (n + 1)) a rfl)
      (memberStep n a)) :=
  isPointEquivalence_firstTransport hL hH _ _ (reachesSteps_memberStep n a)
    (fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _) fun _ => trivial

include hH in
theorem exists_stepGrassmannian :
    ∃ E : (firstChains hL (isParallel_colourIdentity (steps (n + 1)) a rfl)).toBasedCategory ⥤ᵇ
      (grassmannianGerbe k H X 0).toBasedCategory, IsPointEquivalence E ∧
        Nonempty ((firstTransport hL (isParallel_memberOperation n a) _ (memberStep n a)).comp E ⟶
          (firstTransport hL (isParallel_memberOperation n a) (isParallel_identity 0)
            (aloneStep n a)).comp (firstGrassmannian hL hH 0)) :=
  (isPointEquivalence_memberStep hL hH n a).exists_extension
    ((isPointEquivalence_firstTransport hL hH (isParallel_memberOperation n a)
      (isParallel_identity 0) (reachesSteps_aloneStep n a)
        (fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _) fun _ => trivial).comp
          (isPointEquivalence_firstGrassmannian hL hH 0))

/-- A step of a tuple as a point of the Grassmannian. -/
def stepGrassmannian :
    (firstChains hL (isParallel_colourIdentity (steps (n + 1)) a rfl)).toBasedCategory ⥤ᵇ
      (grassmannianGerbe k H X 0).toBasedCategory :=
  (exists_stepGrassmannian hL hH n a).choose

/-- **A step at disjoint labels as a point of the Grassmannian.** -/
def apartPoint : (firstChains hL (isParallel_apartSteps n)).toBasedCategory ⥤ᵇ
    (grassmannianGerbe k H X 0).toBasedCategory :=
  (firstTransport hL _ (isParallel_colourIdentity (steps (n + 1)) a rfl) (toStep n a)).comp
    (stepGrassmannian hL hH n a)

/-- **Maps of steps at disjoint labels** are families of maps of points of the Grassmannian. -/
theorem isJoint_apartPoint : IsJoint (apartPoint hL hH n) :=
  isJoint_of_subtype (S := heckeInputs (apartSteps.{u} n)) (fun _ => ⟨rfl, rfl⟩)
    ((isJoint_firstTransport hL hH (isParallel_apartSteps n)
      (fun a => isParallel_colourIdentity (steps (n + 1)) a.1 rfl)
      fun a => isInputPart_toStep n a.1).comp (fun a => stepGrassmannian hL hH n a.1)
        fun a => (exists_stepGrassmannian hL hH n a.1).choose_spec.1.1)

end Steps

variable (n : ℕ)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- A step has disjoint labels when it comes from one with disjoint labels. -/
theorem localTransport_joinedStep_mem (b : (localFibre hL (separateOperation.{u} n)).obj) :
    (localTransport hL (joinedStep.{u} n)).obj b ∈ (labelledPoints hL _).locus ⊥ ⊥ :=
  ⟨fun i _ e => congrArg (fun i => (labelledPoints hL _).point i _) (e : i = _), fun i j e =>
    (operationTransport_mem_locus hL (joinedStep.{u} n) b).2 i j e⟩

/-- The labels of a chain with a frame are those of the point of the Grassmannian. -/
theorem firstGrassmannian_mem_iff (z : (firstChains hL (isParallel_identity.{u} n)).obj) :
    (firstGrassmannian hL hH n).obj z ∈ (grassmannianLabels k H X n).locus ⊥ ⊥ ↔
      z.1 ∈ (labelledPoints hL _).locus ⊥ ⊥ :=
  Iff.rfl

/-- A step before its labels are made disjoint as a point of the Grassmannian. -/
@[reducible]
def joinedGrassmannian : (firstChains hL (isParallel_separateOperation n)).toBasedCategory ⥤ᵇ
    (grassmannianGerbe k H X n).toBasedCategory :=
  (firstTransport hL _ (isParallel_identity n) (joinedStep n)).comp (firstGrassmannian hL hH n)

theorem joinedGrassmannian_mem (b : (firstChains hL (isParallel_separateOperation.{u} n)).obj) :
    (joinedGrassmannian hL hH n).obj b ∈ (grassmannianLabels k H X n).locus ⊥ ⊥ :=
  (firstGrassmannian_mem_iff hL hH n _).2 ((congrArg (· ∈ (labelledPoints hL _).locus ⊥ ⊥)
    (obj_elementsTransport_fst (localTransport hL (joinedStep.{u} n)) _ b)).mpr
      (localTransport_joinedStep_mem hL n b.1))

/-- A step whose labels are made disjoint as a point of the Grassmannian. -/
def separateGrassmannian : (firstChains hL (isParallel_separateOperation n)).toBasedCategory ⥤ᵇ
    (disjointGrassmannian k H X n).toBasedCategory :=
  restrictPointsLift (hP := fun {_ _} φ => PointLabels.locus_of_hom φ) (joinedGrassmannian hL hH n)
    (joinedGrassmannian_mem hL hH n)

/-- Chains with joined labels have the maps of their points of the Grassmannian. -/
theorem bijective_map_joinedGrassmannian (a b) :
    Function.Bijective ((joinedGrassmannian hL hH n).map : (a ⟶ b) → _) :=
  have h (a b) : Function.Bijective ((firstTransport hL (isParallel_separateOperation n)
      (isParallel_identity n) (joinedStep n)).map : (a ⟶ b) → _) :=
    bijective_map_firstTransport hL hH _ _ (reachesSteps_joinedStep n) a b
  have e : joinedGrassmannian hL hH n = (firstTransport hL (isParallel_separateOperation n)
    (isParallel_identity n) (joinedStep n)).comp (firstGrassmannian hL hH n) := rfl
  (congrArg (fun F : (firstChains hL (isParallel_separateOperation n)).toBasedCategory ⥤ᵇ
    (grassmannianGerbe k H X n).toBasedCategory =>
      ∀ a b, Function.Bijective (F.map : (a ⟶ b) → _)) e).mpr
        (bijective_map_comp h (isPointEquivalence_firstGrassmannian hL hH n).1) a b

theorem isPointEquivalence_separateGrassmannian :
    IsPointEquivalence (separateGrassmannian hL hH n) := by
  refine isPointEquivalence_restrictPointsLift (hL := fun {_ _} φ => PointLabels.locus_of_hom φ)
    (F := joinedGrassmannian hL hH n) (bijective_map_joinedGrassmannian hL hH n)
      (joinedGrassmannian_mem hL hH n) fun y hy => ?_
  let z : (firstChains hL (isParallel_identity.{u} n)).obj :=
    ⟨⟨y.obj.point, y.obj.operation_eq⟩, ⟨y.obj.frame, y.obj.frame_proj⟩⟩
  obtain ⟨b, φ, hφ⟩ := exists_hom_firstTransport hL hH (isParallel_separateOperation n)
    (isParallel_identity n) (reachesSteps_joinedStep n) (y := z)
      ⟨fun i j e => hy.1 i j e, fun i j e => hy.2 i j e⟩
  exact ⟨b, (firstGrassmannian hL hH n).map φ,
    ((firstGrassmannian hL hH n).isHomLift_iff _ φ).2 hφ⟩

include hH in
theorem isPointEquivalence_separateStep : IsPointEquivalence (firstTransport hL
    (isParallel_separateOperation n) (isParallel_colourIdentity (FactorisationOperad.single
      ⟨n, ⊥, true⟩) (0 : Fin 1) rfl) (separateStep n)) :=
  isPointEquivalence_firstTransport hL hH _ _ (reachesSteps_separateStep n) (fun _ _ h => h)
    fun h => h

include hH in
theorem exists_labelsGrassmannian :
    ∃ E : (firstChains hL (isParallel_colourIdentity (FactorisationOperad.single ⟨n, ⊥, true⟩)
      (0 : Fin 1) rfl)).toBasedCategory ⥤ᵇ (disjointGrassmannian k H X n).toBasedCategory,
      IsPointEquivalence E ∧ Nonempty ((firstTransport hL (isParallel_separateOperation n) _
        (separateStep n)).comp E ⟶ separateGrassmannian hL hH n) :=
  (isPointEquivalence_separateStep hL hH n).exists_extension
    (isPointEquivalence_separateGrassmannian hL hH n)

/-- A step with disjoint labels as a point of the Grassmannian. -/
def labelsGrassmannian : (firstChains hL (isParallel_colourIdentity (FactorisationOperad.single
    ⟨n, ⊥, true⟩) (0 : Fin 1) rfl)).toBasedCategory ⥤ᵇ
      (disjointGrassmannian k H X n).toBasedCategory :=
  (exists_labelsGrassmannian hL hH n).choose

/-- **The join of steps at disjoint labels as a point of the Grassmannian.** -/
def apartJoin : (firstChains hL (isParallel_apartSteps n)).toBasedCategory ⥤ᵇ
    (disjointGrassmannian k H X n).toBasedCategory :=
  (firstTransport hL _ (isParallel_colourIdentity (FactorisationOperad.single ⟨n, ⊥, true⟩)
    (0 : Fin 1) rfl) (toOutputIdentity (0 : Fin 1) (separateSteps n))).comp
      (labelsGrassmannian hL hH n)

end SatakeTheory.LocalHecke

end
