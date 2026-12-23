/-
The linearised monopole equations over a slice after a multiplication of the one-forms.
-/
import Canon.Lemmas.MonopoleFloer.Levels.TurnedFields
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CarriedLegs
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Flow

/-!
# Multiplied one-forms over a slice

The one-forms over a slice are multiplied by unit quaternions, for example by those of several
turns one after the other.  Then the linearised monopole equations have another part of order zero.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.formPart D q T`: the part of order zero.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_takesOperator_formPart`: **the equations.**
* `FurtherProofs.MonopoleKnot.SliceDatum.adjoint_formPart`: they stay symmetric.
-/

open Manifold MeasureTheory MonopoleFloer Set
open SeibergWitten SeibergWitten.VortexSurface UniformSpace
open ContinuousLinearMap (adjoint)
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion
open private formMul_comp_formMul formMul_pathSymbol isSteady_formMul from
  Canon.Lemmas.SeibergWitten.VortexSurface.FormTurns
open private adjoint_unitaryLimit isTurn_neg mul_eq_one_of_formMul from
  Canon.Lemmas.MonopoleFloer.Levels.TurnedFields

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

/-- The part `T` of order zero of the linearised equations, after the one-forms are multiplied by
the unit quaternions `q`. -/
def formPart (D : SliceDatum) (q : D.Slice → ℍ[ℝ]) (T : D.Slice → SpinorPair →L[ℝ] SpinorPair)
    (y : D.Slice) : SpinorPair →L[ℝ] SpinorPair :=
  formMul (star (q y)) ∘L
    (valueCommutator D.isLocalFrameOn D.field 1 (fun _ y => formMul (q y)) 0 y +
      T y ∘L formMul (q y))

/-- Turns are multiplications. -/
theorem turnedPart_eq_formPart {D : SliceDatum} (v w : D.Slice → Fin 3 → ℝ)
    (T : D.Slice → SpinorPair →L[ℝ] SpinorPair) (r : ℝ) :
    D.turnedPart v w T r = D.formPart (fun y => VortexSurface.turnPath (v y) (w y) r) T := rfl

variable {D : SliceDatum} {β : D.ZeroTerm} {q : D.Slice → ℍ[ℝ]}
  {M T T' : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)}

/-- Turns take operators with a term to others. -/
private theorem exists_takesOperator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {R : PathOperator H} {U U' c N β T T' : H →L[ℝ] H} (h : IsTurn R (.const ℝ U') (.const ℝ c))
    (hU : U' = U) (hc : c = N + (β ∘L U - U ∘L β)) (hT : U ∘L T' = N + T ∘L U) :
    ∃ L : H ≃L[ℝ] H, (L : H →L[ℝ] H) = U ∧ TakesOperator (-R) (-R) L (β - T') (β - T) := by
  subst hU
  refine TakesOperator.exists_of_isTurn (isTurn_neg h) ?_
  rw [hc, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, hT]
  abel

/-- Turned terms stay symmetric. -/
private theorem adjoint_eq_of_isTurn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {R : PathOperator H} {U U' c N β T T' : H →L[ℝ] H}
    (h : IsTurn R (.const ℝ U') (.const ℝ c)) (hU : U' = U) (hc : c = N + (β ∘L U - U ∘L β))
    (hT : U ∘L T' = N + T ∘L U) (hn : ∀ x, ‖U x‖ = ‖x‖) (hR : adjoint (oppositeOperator R) = -R)
    (hR₁ : DenseRange R) (hR₂ : Function.Injective R) (ha : adjoint (β - T) = β - T) :
    adjoint (β - T') = β - T' := by
  subst hU
  have h1 := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self U').1 hn
  have h2 : unitaryLimit (U', -c) (β - T) = β - T' := by
    have h2 : -c + (β - T) ∘L U' = U' ∘L (β - T') := by
      rw [hc, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, hT]
      abel
    rw [unitaryLimit, h2, ← ContinuousLinearMap.comp_assoc, h1]
    exact ContinuousLinearMap.id_comp _
  exact h2 ▸ adjoint_unitaryLimit h hn hR hR₁ hR₂ ha

/-- Unit quaternions turn the one-forms of a slice. -/
private theorem isTurn_formMul (hβ : (D.line (.const ℝ β)).IsInvertible)
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) (hq1 : ∀ y, ‖q y‖ = 1) :
    IsTurn (D.green β) (.const ℝ (D.fieldPath (fun _ y => formMul (q y)) 0))
      (.const ℝ (D.fieldCommutator β (fun _ y => formMul (q y)) 0)) := by
  have h1 : IsSteady D.frame fun _ => q := .const D.isLocalFrameOn hq
  have h2 := isTurn_fieldPath hβ (A' := fun _ y => formMul (star (q y)))
    (isSteady_formMul D.isLocalFrameOn h1)
    (isSteady_formMul D.isLocalFrameOn (h1.clm D.isLocalFrameOn starQuaternionCLM))
    (fun _ _ _ V => formMul_pathSymbol _ _ _ V) (fun _ _ _ V => formMul_pathSymbol _ _ _ V)
    (fun _ y => formMul_comp_formMul ?_) (fun _ y => formMul_comp_formMul ?_)
  · rwa [fieldPath_const, fieldCommutator_const] at h2
  · rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hq1, mul_one,
      Quaternion.coe_one]
  · rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hq1, mul_one,
      Quaternion.coe_one]

/-- The terms of multiplications of the one-forms. -/
private theorem exists_formPart_eq (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) (hq1 : ∀ y, ‖q y‖ = 1)
    (hM : ∀ y, M y = formMul (q y)) (hT : ∀ y, T' y = D.formPart q T y) (β : D.ZeroTerm) :
    ∃ N : D.ZeroTerm, D.fieldPath (fun _ y => formMul (q y)) 0 = D.fieldTerm M ∧
      D.fieldCommutator β (fun _ y => formMul (q y)) 0 =
        N + (β ∘L D.fieldTerm M - D.fieldTerm M ∘L β) ∧
      D.fieldTerm M ∘L D.fieldTerm T' = N + D.fieldTerm T ∘L D.fieldTerm M := by
  have hs : IsSteady D.frame fun _ => q := .const D.isLocalFrameOn hq
  have h1 : IsSteady D.frame fun _ y => formMul (q y) := isSteady_formMul D.isLocalFrameOn hs
  have h2 : IsSteady D.frame
      (valueCommutator D.isLocalFrameOn D.field 1 fun _ y => formMul (q y)) :=
    h1.valueCommutator
      (contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero)
  have h3 := isSteady_formMul D.isLocalFrameOn (hs.clm D.isLocalFrameOn starQuaternionCLM)
  have e1 : D.fieldPath (fun _ y => formMul (q y)) 0 = D.fieldTerm M :=
    (congrArg (· 0) (fieldPath_eq h1)).trans (congrArg D.fieldTerm (ContinuousMap.ext fun y =>
      (h1.boundedPath_apply 0 y).trans (hM y).symm))
  obtain ⟨e3, -⟩ := mul_eq_one_of_formMul hq1 hM (h3.boundedPath_apply 0)
  have e4 : M * T' = h2.boundedPath 0 + T * M := by
    have e4 : T' = h3.boundedPath 0 * (h2.boundedPath 0 + T * M) := ContinuousMap.ext fun y => by
      have e4 : (h3.boundedPath 0 * (h2.boundedPath 0 + T * M)) y = h3.boundedPath 0 y ∘L
        (h2.boundedPath 0 y + T y ∘L M y) := rfl
      rw [hT, formPart, e4, h3.boundedPath_apply, h2.boundedPath_apply, hM]
      rfl
    rw [e4, ← mul_assoc, e3, one_mul]
  exact ⟨D.fieldTerm (h2.boundedPath 0), e1, congrArg₂ (fun a b : D.ZeroTerm =>
    a + (β ∘L b - b ∘L β)) (congrArg (· 0) (fieldPath_eq h2)) e1,
      (fieldTerm_mul M T').symm.trans ((congrArg D.fieldTerm e4).trans
        ((map_add D.fieldTerm _ _).trans (congrArg (D.fieldTerm (h2.boundedPath 0) + ·)
          (fieldTerm_mul T M))))⟩

/-- **Multiplications of the one-forms** take the linearised equations to others. -/
theorem exists_takesOperator_formPart (hβ : (D.line (.const ℝ β)).IsInvertible)
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) (hq1 : ∀ y, ‖q y‖ = 1) (hM : ∀ y, M y = formMul (q y))
    (hT : ∀ y, T' y = D.formPart q T y) :
    ∃ L : Completion (SmoothSection D.pairs) ≃L[ℝ] Completion (SmoothSection D.pairs),
      (L : D.ZeroTerm) = D.fieldTerm M ∧ TakesOperator (-D.green β) (-D.green β) L
        (β - D.fieldTerm T') (β - D.fieldTerm T) := by
  obtain ⟨N, e1, e2, e3⟩ := exists_formPart_eq hq hq1 hM hT β
  exact exists_takesOperator (isTurn_formMul hβ hq hq1) e1 e2 e3

/-- **The linearised equations stay symmetric** after a multiplication of the one-forms. -/
theorem adjoint_formPart (hβ : (D.line (.const ℝ β)).IsInvertible)
    (hs : β.toLinearMap.IsSymmetric) (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) (hq1 : ∀ y, ‖q y‖ = 1)
    (hT : ∀ y, T' y = D.formPart q T y) (ha : adjoint (β - D.fieldTerm T) = β - D.fieldTerm T) :
    adjoint (β - D.fieldTerm T') = β - D.fieldTerm T' := by
  have h1 := isSteady_formMul D.isLocalFrameOn (.const D.isLocalFrameOn hq)
  obtain ⟨N, e1, e2, e3⟩ := exists_formPart_eq hq hq1 (h1.boundedPath_apply 0) hT β
  exact adjoint_eq_of_isTurn (isTurn_formMul hβ hq hq1) e1 e2 e3
    (norm_fieldTerm fun y W => by rw [h1.boundedPath_apply, norm_formMul (hq1 y)])
    (D.adjoint_oppositeOperator_green hs hβ) (denseRange_green hβ) (injective_green hβ) ha

end FurtherProofs.MonopoleKnot.SliceDatum
