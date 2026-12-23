/-
Isometries of sections as turns of the operators over a cylinder.
-/
import Canon.Lemmas.MonopoleFloer.Signs.PlacedTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Commuting
import Canon.Lemmas.SeibergWitten.VortexSurface.AdjointPaths

/-!
# Gauge transformations and the complex structure as turns

Gauge transformations of a slice and the complex structure of functions, one-forms and spinors act
on the square integrable sections.  They commute with the linearised monopole equations over the
cylinder up to bounded terms, so they are turns of these operators.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.sectionUnit`: isometries of sections as operators.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isTurn_turnSection`: **gauge transformations.**
* `FurtherProofs.MonopoleKnot.SliceDatum.isTurn_sections`: **the complex structure.**
* `FurtherProofs.MonopoleKnot.SliceDatum.turnedLimit_turnSection`,
  `FurtherProofs.MonopoleKnot.SliceDatum.turnedLimit_sections`: the limits of turned operators.
-/

open scoped BoundedContinuousFunction
open MeasureTheory UniformSpace
open ContinuousLinearMap (adjoint)
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)
open FloerAnalysis (fibreMul coeFn_fibreMul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : PathOperator H}
  {ι : Type*} {f r : ι → SquarePaths H} {j : ι → ι} {v : (H →L[ℝ] H)ˣ} {b b' : H →L[ℝ] H}

/-- Terms which carry the values of an operator along. -/
private theorem commutesUpTo_of_forall (hf : Function.Surjective f) (hR : ∀ J, R (f J) = r J)
    (hr : ∀ J, r (j J) = turnValues (constTurn v) (r J))
    (hj : ∀ J, greenOperator R (.const ℝ b') (f (j J)) =
      turnValues (constTurn v) (greenOperator R (.const ℝ b) (f J))) :
    CommutesUpTo R (constTurn v).1 (.const ℝ (v.1 * b - b' * v.1)) := fun x => by
  obtain ⟨J, rfl⟩ := hf x
  have h1 : f (j J) + fibreMul volume 2 (.const ℝ b') (R (f (j J))) =
    fibreMul volume 2 (constTurn v).1 (f J + fibreMul volume 2 (.const ℝ b) (R (f J))) := hj J
  have h2 : r (j J) = fibreMul volume 2 (constTurn v).1 (r J) := hr J
  have h3 : (.const ℝ (v.1 * b - b' * v.1) : ℝ →ᵇ H →L[ℝ] H) =
    (constTurn v).1 * .const ℝ b - .const ℝ b' * (constTurn v).1 := rfl
  rw [h3, map_sub, sub_apply, fibreMul_mul, fibreMul_mul, hR, ← h2, add_sub_left_comm,
    ← add_sub_assoc]
  rw [hR, hR, map_add (fibreMul volume 2 (constTurn v).1)] at h1
  rw [add_comm (fibreMul volume 2 (constTurn v).1 (fibreMul volume 2 (.const ℝ b) (r J))), ← h1,
    add_sub_cancel_right, hR]

end Abstract

variable {D : SliceDatum} {β : D.ZeroTerm}

/-- The inverse of the constant operator is injective with a dense range. -/
theorem isInverse_fieldGreen (hβ : (D.line (.const ℝ β)).IsInvertible) :
    IsInverse (D.fieldGreen β) := by
  have h := (isInverse_adjoint_fieldGreen hβ).adjoint
  rwa [ContinuousLinearMap.adjoint_adjoint] at h

/-- An isometry of smooth sections as one of square integrable sections. -/
def sectionUnit (U : SmoothSection D.pairs ≃ₗᵢ[ℝ] SmoothSection D.pairs) : (D.ZeroTerm)ˣ :=
  (completionCongr U).toContinuousLinearEquiv.toUnit

private theorem sectionUnit_one : sectionUnit (1 : SmoothSection D.pairs ≃ₗᵢ[ℝ] _) = 1 :=
  Units.ext (ContinuousLinearMap.ext fun x => Completion.induction_on x (isClosed_eq
    (sectionUnit (D := D) 1).1.continuous continuous_id) fun v => completionCongr_coe _ v)

private theorem sectionUnit_mul (U U' : SmoothSection D.pairs ≃ₗᵢ[ℝ] SmoothSection D.pairs) :
    sectionUnit (U * U') = sectionUnit U * sectionUnit U' := by
  refine Units.ext (ContinuousLinearMap.ext fun x => Completion.induction_on x
    (isClosed_eq (sectionUnit (U * U')).1.continuous ((sectionUnit U).1 ∘L
      (sectionUnit U').1).continuous) fun v => ?_)
  change completionCongr (U * U') v = completionCongr U (completionCongr U' v)
  rw [completionCongr_coe, completionCongr_coe, completionCongr_coe]
  rfl

private theorem sectionUnit_inv (U : SmoothSection D.pairs ≃ₗᵢ[ℝ] SmoothSection D.pairs) :
    (sectionUnit U)⁻¹ = sectionUnit U⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [← sectionUnit_mul, mul_inv_cancel, sectionUnit_one])

/-- Isometries are equal to the inverses of their adjoints. -/
theorem sectionUnit_eq_adjoint (U : SmoothSection D.pairs ≃ₗᵢ[ℝ] SmoothSection D.pairs) :
    (sectionUnit U).1 = adjoint (sectionUnit U)⁻¹.1 := by
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  obtain ⟨z, rfl⟩ := (completionCongr U).surjective y
  have h : (sectionUnit U)⁻¹.1 (completionCongr U z) = z := (completionCongr U).symm_apply_apply z
  rw [h]
  exact (completionCongr U).inner_map_map x z

section Gauge

theorem sectionPaths_lpTurns (g : D.turns) (f : Lp PairSpace 2 D.metric.cylinder.volume) :
    D.sectionPaths (D.lpTurns g f) =
      turnValues (constTurn (sectionUnit (D.turnSection g))) (D.sectionPaths f) := by
  have h := sliceEquiv_compLpL
    (Ψ := D.metric.cylinderEnd 1 (by norm_num)) (F := D.pairs) (F' := D.spinc.pairs)
    (ρ := slicePair.toContinuousLinearEquiv) (σ := slicePair.toContinuousLinearEquiv)
    D.isParallel_slicePair (U := D.turnSection g) (Z := fun y => turnTriple (g.1 y))
    (turnSection_apply g)
    (A := fun y => turnPair (g.1 y)) (fun y p => (turnTriple_slicePair (g.1 y) p).symm)
    (B := fun y => turnPair (g.1 y)) (fun y p => (turnTriple_slicePair (g.1 y) p).symm)
    (a := (D.jetTurns g).toContinuousLinearMap) (isJet_jetTurns g)
    (b := (D.lpTurns g).toContinuousLinearMap) (coeFn_lpTurns g) f
  refine h.trans (Lp.ext ?_)
  filter_upwards [coeFn_fibreMul (constTurn (sectionUnit (D.turnSection g))).1 (D.sectionPaths f),
    (completionCongr (D.turnSection g)).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL
      (p := 2) (D.sectionPaths f)] with t h1 h2
  exact h2.trans h1.symm

private theorem commutesUpTo_turnSection (hβ : (D.line (.const ℝ β)).IsInvertible) (g : D.turns) :
    CommutesUpTo (D.fieldGreen β) (constTurn (sectionUnit (D.turnSection g))).1
      (.const ℝ ((sectionUnit (D.turnSection g)).1 * (β - β) -
        (turnTerm g β - β) * (sectionUnit (D.turnSection g)).1)) :=
  commutesUpTo_of_forall (f := fun J => D.sectionPaths (D.line (.const ℝ β) J))
    (r := fun J => D.sectionPaths (D.spinc.pairs.jetValue J)) (j := D.jetTurns g)
    (D.sectionPaths.surjective.comp hβ.bijective.surjective) (fieldGreen_line hβ)
    (fun J => (congrArg D.sectionPaths (jetValue_jetTurns g J)).trans (sectionPaths_lpTurns g _))
    fun J => (greenOperator_fieldGreen_line hβ (.const ℝ (turnTerm g β)) _).trans <|
      (congrArg D.sectionPaths (line_jetTurns g (c := .const ℝ β) (c' := .const ℝ (turnTerm g β))
        (fun _ => carriesTerm_turnTerm g β) J)).trans <| (sectionPaths_lpTurns g _).trans <|
          congrArg _ (greenOperator_fieldGreen_line hβ (.const ℝ β) J).symm

/-- **Gauge transformations** are turns of the operators over the cylinder. -/
theorem isTurn_turnSection (hβ : (D.line (.const ℝ β)).IsInvertible) (g : D.turns) :
    IsTurn (D.fieldGreen β) (constTurn (sectionUnit (D.turnSection g)))
      (.const ℝ ((β - turnTerm g β) * (sectionUnit (D.turnSection g)).1)) := by
  have h1 : (β - turnTerm g β) * (sectionUnit (D.turnSection g)).1 =
      (sectionUnit (D.turnSection g)).1 * (β - β) -
        (turnTerm g β - β) * (sectionUnit (D.turnSection g)).1 := by
    rw [sub_self, mul_zero, zero_sub, ← neg_mul, neg_sub]
  have h2 : (constTurn (sectionUnit (D.turnSection g)))⁻¹.1 =
      (constTurn (sectionUnit (D.turnSection g⁻¹))).1 :=
    congrArg (fun v : (D.ZeroTerm)ˣ => (constTurn v).1) <|
      (sectionUnit_inv _).trans (congrArg sectionUnit (map_inv D.turnSection g).symm)
  have h3 := commutesUpTo_turnSection hβ g⁻¹
  rw [← h2] at h3
  rw [h1]
  exact (commutesUpTo_turnSection hβ g).isTurn h3 (isInverse_fieldGreen hβ)

/-- The limits of turned operators. -/
theorem turnedLimit_turnSection (g : D.turns) (s : D.Limit) :
    turnedLimit (sectionUnit (D.turnSection g))
      ((β - turnTerm g β) * (sectionUnit (D.turnSection g)).1) (s.term - β) =
        Limit.term (g • s) - β := by
  have h1 : (turnTerm g s.term - turnTerm g β) * (sectionUnit (D.turnSection g)).1 =
      (sectionUnit (D.turnSection g)).1 * (s.term - β) := ContinuousLinearMap.ext fun x =>
    (carriesTerm_turnTerm g s.term).sub_apply (carriesTerm_turnTerm g β) x
  rw [turnedLimit, ← h1, ← sub_mul, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    mul_one, Limit.term_smul]
  abel

end Gauge

section Complex

theorem sectionPaths_lpI (f : Lp PairSpace 2 D.metric.cylinder.volume) :
    D.sectionPaths (D.lpI f) =
      turnValues (constTurn (sectionUnit D.isComplexField.sections)) (D.sectionPaths f) := by
  rw [sectionPaths_apply, ← lpI_pairLp]
  exact D.pairs.sliceEquiv.apply_symm_apply _

private theorem commutesUpTo_complex (hβ : (D.line (.const ℝ β)).IsInvertible) {c : D.ZeroTerm}
    (hc : D.IsComplexTerm c) : CommutesUpTo (D.fieldGreen β)
      (constTurn (sectionUnit D.isComplexField.sections)).1
      (.const ℝ ((sectionUnit D.isComplexField.sections).1 * (c - β) -
        (c - β) * (sectionUnit D.isComplexField.sections).1)) :=
  commutesUpTo_of_forall (f := fun J => D.sectionPaths (D.line (.const ℝ β) J))
    (r := fun J => D.sectionPaths (D.spinc.pairs.jetValue J)) (j := D.jetsI)
    (D.sectionPaths.surjective.comp hβ.bijective.surjective) (fieldGreen_line hβ)
    (fun J => (congrArg D.sectionPaths (jetValue_jetsI J)).trans (sectionPaths_lpI _))
    fun J => (greenOperator_fieldGreen_line hβ (.const ℝ c) _).trans <|
      (congrArg D.sectionPaths (DFunLike.congr_fun (line_comp_jetsI hc) J)).trans <|
        (sectionPaths_lpI _).trans <|
          congrArg _ (greenOperator_fieldGreen_line hβ (.const ℝ c) J).symm

/-- The square of the complex structure. -/
theorem sectionUnit_sections_mul_self :
    (sectionUnit D.isComplexField.sections).1 * (sectionUnit D.isComplexField.sections).1 = -1 :=
  D.isComplexField.term_comp_term

/-- **The complex structure** is a turn of the operators over the cylinder. -/
theorem isTurn_sections (hβ : (D.line (.const ℝ β)).IsInvertible) {c : D.ZeroTerm}
    (hc : D.IsComplexTerm c) :
    IsTurn (D.fieldGreen β) (constTurn (sectionUnit D.isComplexField.sections))
      (.const ℝ ((sectionUnit D.isComplexField.sections).1 * (c - β) -
        (c - β) * (sectionUnit D.isComplexField.sections).1)) := by
  have h1 := commutesUpTo_complex hβ hc
  have h2 : (constTurn (sectionUnit D.isComplexField.sections))⁻¹.1 =
      (-1 : ℝ) • (constTurn (sectionUnit D.isComplexField.sections)).1 := by
    refine BoundedContinuousFunction.ext fun _ => ?_
    change (sectionUnit D.isComplexField.sections)⁻¹.1 =
      (-1 : ℝ) • (sectionUnit D.isComplexField.sections).1
    rw [neg_one_smul]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [mul_neg, sectionUnit_sections_mul_self, neg_neg]
  have h3 := h1.smul (-1)
  rw [← h2] at h3
  exact h1.isTurn h3 (isInverse_fieldGreen hβ)

/-- The limits of terms which are complex linear. -/
theorem turnedLimit_sections {c c' : D.ZeroTerm} (hc : D.IsComplexTerm c)
    (hc' : D.IsComplexTerm c') : turnedLimit (sectionUnit D.isComplexField.sections)
      ((sectionUnit D.isComplexField.sections).1 * (c - β) -
        (c - β) * (sectionUnit D.isComplexField.sections).1) (c' - β) = c' - β := by
  have h1 : (c' - c) * (sectionUnit D.isComplexField.sections).1 =
      (sectionUnit D.isComplexField.sections).1 * (c' - c) := ContinuousLinearMap.ext fun x =>
    CarriesTerm.sub_apply (U := D.isComplexField.sections) hc' hc x
  have h2 : (sectionUnit D.isComplexField.sections).1 * (c' - β) -
      ((sectionUnit D.isComplexField.sections).1 * (c - β) -
        (c - β) * (sectionUnit D.isComplexField.sections).1) =
          (c' - β) * (sectionUnit D.isComplexField.sections).1 := by
    rw [← sub_add, ← mul_sub, sub_sub_sub_cancel_right, ← h1, ← add_mul, sub_add_sub_cancel]
  rw [turnedLimit, h2, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

end Complex

end FurtherProofs.MonopoleKnot.SliceDatum
