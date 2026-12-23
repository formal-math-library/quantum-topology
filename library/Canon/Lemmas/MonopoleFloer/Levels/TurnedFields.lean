/-
The linearised monopole equations over a slice after a turn of the one-forms.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ChangedCouplings
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.OppositeTurns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedMass
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.OppositeGreen
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedEquations

/-!
# Turned equations over a slice

The one-forms over a slice are turned from the direction `v` towards the direction `w`.  After a
part `r` of this turn the linearised monopole equations have another part of order zero.  They stay
symmetric and invertible, and they keep their mass.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.turnedPart D v w T r`: the part of order zero.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isPairOperator_turnedPart`: **the equations.**
* `FurtherProofs.MonopoleKnot.SliceDatum.isInvertible_turnedPart`: they stay invertible.
* `FurtherProofs.MonopoleKnot.SliceDatum.adjoint_turnedPart`: they stay symmetric.
* `FurtherProofs.MonopoleKnot.DataPath.HasLargeMass.turnedPart`: their mass.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open SeibergWitten SeibergWitten.VortexSurface UniformSpace
open ContinuousLinearMap (adjoint)
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion
open private fibreMul_turnEnd from
  Canon.Lemmas.SeibergWitten.VortexSurface.TurnedEquations
open private formMul_comp_formMul isSteady_formMul from
  Canon.Lemmas.SeibergWitten.VortexSurface.FormTurns
open private isInvertible_of_comp from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.UnitaryTurns

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

/-- The part `T` of order zero of the linearised equations, after a part `r` of the turn of the
one-forms from `v` to `w`. -/
def turnedPart (D : SliceDatum) (v w : D.Slice → Fin 3 → ℝ)
    (T : D.Slice → SpinorPair →L[ℝ] SpinorPair) (r : ℝ) (y : D.Slice) :
    SpinorPair →L[ℝ] SpinorPair :=
  formMul (star (VortexSurface.turnPath (v y) (w y) r)) ∘L
    (valueCommutator D.isLocalFrameOn D.field 1 (turnForms (fun _ => v) w r) 0 y +
      T y ∘L turnForms (fun _ => v) w r 0 y)

variable {D : SliceDatum} {β : D.ZeroTerm}

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem adjoint_eq_of_comp {U U' : H →L[ℝ] H} (h : ∀ x, ‖U x‖ = ‖x‖)
    (h' : U ∘L U' = .id ℝ H) : adjoint U = U' := by
  have h1 := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self U).1 h
  exact left_inv_eq_right_inv h1 h'

private theorem unitaryLimit_eq {U U' N T β : H →L[ℝ] H} (h : adjoint U = U')
    (h' : U' ∘L U = .id ℝ H) : unitaryLimit (U, -(N + (β ∘L U - U ∘L β))) (β - T) =
      β - U' ∘L (N + T ∘L U) := by
  have h1 (x : H) : U' (U x) = x := DFunLike.congr_fun h' x
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [unitaryLimit, h, ContinuousLinearMap.comp_apply, add_apply, sub_apply, neg_apply,
    map_add, map_sub, map_neg, h1]
  abel

/-- Static terms. -/
private theorem unitaryTerm_const (U c b : H →L[ℝ] H) :
    unitaryTerm (.const ℝ U) (.const ℝ c) (.const ℝ b) = .const ℝ (unitaryLimit (U, c) b) := rfl

private theorem isPairOperator_of_eq {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
    {R : PathOperator H} {A φ : ℝ → Y → ℍ[ℝ]} {U c b b' : H →L[ℝ] H}
    (h : IsPairOperator he u ι R (unitaryTerm (.const ℝ U) (.const ℝ c) (.const ℝ b)) A φ)
    (hb : unitaryLimit (U, c) b = b') : IsPairOperator he u ι R (.const ℝ b') A φ := by
  rwa [unitaryTerm_const, hb] at h

private theorem isInvertible_unitaryLimit {R : PathOperator H} {U c b : H →L[ℝ] H}
    (h : IsTurn R (.const ℝ U) (.const ℝ c))
    (hU : ∀ x, ‖U x‖ = ‖x‖) (hb : (greenOperator R (.const ℝ b)).IsInvertible) :
    (greenOperator R (.const ℝ (unitaryLimit (U, c) b))).IsInvertible :=
  isInvertible_of_comp h.isInvertible_fibreMul hb h.isInvertible_turnUnknowns
    (h.comp_unitaryTerm (b := .const ℝ b) fun _ => hU)

private theorem adjoint_unitaryLimit {R : PathOperator H} {U c b : H →L[ℝ] H}
    (h : IsTurn R (.const ℝ U) (.const ℝ c))
    (hU : ∀ x, ‖U x‖ = ‖x‖) (hR : adjoint (oppositeOperator R) = -R) (hR₁ : DenseRange R)
    (hR₂ : Function.Injective R) (hb : adjoint b = b) :
    adjoint (unitaryLimit (U, -c) b) = unitaryLimit (U, -c) b := by
  have h1 := h.opposite.adjoint_of_norm_eq fun _ => hU
  rw [hR] at h1
  have h2 : U ∘L adjoint (-c) ∘L U = -c := HasCommutator.eq
    (neg_surjective.denseRange.comp hR₁ continuous_neg) (neg_injective.comp hR₂)
    (isTurn_const_iff.1 h1).1 (HasCommutator.neg_left (isTurn_const_iff.1 h).1)
  have h3 : adjoint (-c) ∘L U = adjoint U ∘L (-c) := by
    have h3 := congrArg (adjoint U ∘L ·) h2
    rw [← ContinuousLinearMap.comp_assoc,
      (ContinuousLinearMap.norm_map_iff_adjoint_comp_self U).1 hU] at h3
    exact h3
  rw [unitaryLimit, ContinuousLinearMap.adjoint_comp, map_add, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, hb, ContinuousLinearMap.add_comp, h3,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_assoc]

omit [CompleteSpace H] in
private theorem isTurn_neg {R : PathOperator H} {U c : H →L[ℝ] H}
    (h : IsTurn R (.const ℝ U) (.const ℝ c)) : IsTurn (-R) (.const ℝ U) (.const ℝ (-c)) := by
  obtain ⟨h0, g', c', h1, h2, h3, h4⟩ := isTurn_const_iff.1 h
  refine isTurn_const_iff.2 ⟨h0.neg_left, g', -c', h1, h2, ?_, h4.neg_left⟩
  rw [ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp, ← neg_add, h3, neg_zero]

end Abstract

/-- Multiplications with unit quaternions and their inverses. -/
private theorem mul_eq_one_of_formMul {Y : Type*} [TopologicalSpace Y] {q : Y → ℍ[ℝ]}
    {M M' : C(Y, SpinorPair →L[ℝ] SpinorPair)} (hq : ∀ y, ‖q y‖ = 1)
    (hM : ∀ y, M y = formMul (q y)) (hM' : ∀ y, M' y = formMul (star (q y))) :
    M * M' = 1 ∧ M' * M = 1 := by
  refine ⟨ContinuousMap.ext fun y => ?_, ContinuousMap.ext fun y => ?_⟩
  · rw [ContinuousMap.mul_apply, hM, hM']
    exact formMul_comp_formMul (by rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
      hq, mul_one, Quaternion.coe_one])
  · rw [ContinuousMap.mul_apply, hM, hM']
    exact formMul_comp_formMul (by rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
      hq, mul_one, Quaternion.coe_one])

variable {v w : D.Slice → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
  (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) {c : ℝ} (hc : 0 < c) (h : ∀ y, c ≤ 1 + w y ⬝ᵥ v y)
include hv hw hc h

/-- The terms of the static turns are fields of linear maps. -/
private theorem exists_turnEnd_eq (β : D.ZeroTerm) (r : unitInterval) :
    ∃ M M' N : C(D.Slice, SpinorPair →L[ℝ] SpinorPair),
      (∀ y, M y = formMul (VortexSurface.turnPath (v y) (w y) r)) ∧
      (∀ y, M' y = formMul (star (VortexSurface.turnPath (v y) (w y) r))) ∧
      (∀ y, N y = valueCommutator D.isLocalFrameOn D.field 1 (turnForms (fun _ => v) w r) 0 y) ∧
      (turnEnd D β v w r).1 = D.fieldTerm M ∧
      (turnEnd D β v w r).2 = D.fieldTerm N + (β ∘L D.fieldTerm M - D.fieldTerm M ∘L β) := by
  obtain ⟨hs, -⟩ := continuous_turnForms D.isLocalFrameOn (.const D.isLocalFrameOn hv) hw hc
    fun _ => h
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  obtain ⟨h1, -⟩ := IsSteady.turnPath D.isLocalFrameOn (.const D.isLocalFrameOn hv) hw hc
    (fun _ => h) (g := fun r _ y => VortexSurface.turnPath (v y) (w y) r) fun _ _ _ => rfl
  have h2 := isSteady_formMul D.isLocalFrameOn
    ((h1 r r.2).clm D.isLocalFrameOn starQuaternionCLM)
  have h3 : IsSteady D.frame
      (valueCommutator D.isLocalFrameOn D.field 1 (turnForms (fun _ => v) w r)) :=
    (hs r).valueCommutator hn
  have e1 := congrArg (· 0) (fieldPath_eq (hs r))
  have e2 := congrArg (· 0) (fieldPath_eq h3)
  refine ⟨(hs r).boundedPath 0, h2.boundedPath 0, h3.boundedPath 0, (hs r).boundedPath_apply 0,
    h2.boundedPath_apply 0, h3.boundedPath_apply 0, e1, ?_⟩
  have e3 : (turnEnd D β v w r).2 =
      D.fieldPath (valueCommutator D.isLocalFrameOn D.field 1 (turnForms (fun _ => v) w r)) 0 +
        (β ∘L D.fieldPath (turnForms (fun _ => v) w r) 0 -
          D.fieldPath (turnForms (fun _ => v) w r) 0 ∘L β) := rfl
  exact e3.trans (congrArg₂ (fun a b : D.ZeroTerm => a + (β ∘L b - b ∘L β)) e2 e1)

omit hv hw hc h in
private theorem unitaryLimit_fieldTerm {M M' N T : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)}
    (hM : ∀ y W, ‖M y W‖ = ‖W‖) (h : M * M' = 1) (h' : M' * M = 1) :
    unitaryLimit (D.fieldTerm M, -(D.fieldTerm N + (β ∘L D.fieldTerm M - D.fieldTerm M ∘L β)))
      (β - D.fieldTerm T) = β - D.fieldTerm (M' * (N + T * M)) := by
  have h1 : D.fieldTerm M ∘L D.fieldTerm M' = .id ℝ _ := by rw [← fieldTerm_mul, h, fieldTerm_one]
  have h2 : D.fieldTerm M' ∘L D.fieldTerm M = .id ℝ _ := by rw [← fieldTerm_mul, h', fieldTerm_one]
  have h3 : adjoint (D.fieldTerm M) = D.fieldTerm M' := adjoint_eq_of_comp (norm_fieldTerm hM) h1
  have h4 := unitaryLimit_eq (N := D.fieldTerm N) (T := D.fieldTerm T) (β := β) h3 h2
  have h5 : D.fieldTerm (M' * (N + T * M)) =
      D.fieldTerm M' ∘L (D.fieldTerm N + D.fieldTerm T ∘L D.fieldTerm M) := by
    rw [fieldTerm_mul, map_add, fieldTerm_mul]
  exact h4.trans (congrArg (β - ·) h5.symm)

/-- **The turned term** is the part of order zero of the equations in turned coordinates. -/
theorem unitaryLimit_turnEnd {T T' : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)} {r : unitInterval}
    (hT : ∀ y, T' y = D.turnedPart v w T r y) :
    unitaryLimit ((turnEnd D β v w r).1, -(turnEnd D β v w r).2) (β - D.fieldTerm T) =
      β - D.fieldTerm T' := by
  have h0 (y : D.Slice) := norm_turnPath (hc.trans_le (h y)) r.2
  obtain ⟨M, M', N, hM, hM', hN, e1, e2⟩ := exists_turnEnd_eq hv hw hc h β r
  obtain ⟨e3, e4⟩ := mul_eq_one_of_formMul h0 hM hM'
  have e5 : T' = M' * (N + T * M) := ContinuousMap.ext fun y => (hT y).trans <| by
    have e5 : (M' * (N + T * M)) y = M' y ∘L (N y + T y ∘L M y) := rfl
    rw [e5, hM, hM', hN, turnedPart, turnForms]
  rw [e1, e2, e5]
  exact unitaryLimit_fieldTerm (fun y W => by rw [hM, norm_formMul (h0 y)]) e3 e4

section Turn

variable (hβ : (D.line (.const ℝ β)).IsInvertible)
include hβ

/-- Static turns of the one-forms. -/
private theorem isTurn_turnEnd (r : unitInterval) : IsTurn (D.green β)
    (.const ℝ (turnEnd D β v w r).1) (.const ℝ (turnEnd D β v w r).2) :=
  (isTurnPath_turnEnd hβ hw hc (one_mul (1 : ℝ)) hv h).isTurn r

omit hβ in
private theorem norm_turnEnd (r : unitInterval) (x : Completion (SmoothSection D.pairs)) :
    ‖(turnEnd D β v w r).1 x‖ = ‖x‖ := by
  obtain ⟨M, -, -, hM, -, -, e1, -⟩ := exists_turnEnd_eq hv hw hc h β r
  rw [e1]
  refine norm_fieldTerm (fun y W => ?_) x
  rw [hM, norm_formMul (norm_turnPath (hc.trans_le (h y)) r.2)]

variable {T T' : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)} {r : unitInterval}
  (hT : ∀ y, T' y = D.turnedPart v w T r y)
include hT

/-- **The linearised equations in turned coordinates.** -/
theorem isPairOperator_turnedPart {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : D.Slice) → TangentSpace (𝓡 3) y} {A φ : ℝ → D.Slice → ℍ[ℝ]} {g : D.Slice → ℂ}
    (hg : g ∈ gaugeGroup D.Slice) (hp : IsPairOperator he u (D.oppositePath g)
      (oppositeOperator (D.green β)) (.const ℝ (β - D.fieldTerm T)) A φ)
    (hP : ∀ s V, IsTestField univ V → IsTestField univ (pathHessian he u s A φ V)) :
    IsPairOperator he u (fun V => D.oppositePath g (turnBack (fun _ => v) w r V))
      (oppositeOperator (D.green β)) (.const ℝ (β - D.fieldTerm T')) A φ := by
  have h1 := (isTurn_turnEnd hv hw hc h hβ r).opposite
  have h2 := hp.turned h1 (fun _ => norm_turnEnd (β := β) hv hw hc h r)
    (fun V hV => fibreMul_turnEnd (β := β) hw hc (.const D.isLocalFrameOn hv) (fun _ => h)
      (.inl rfl) (fun _ => tendsto_const_nhds) hg r hV) hP
  exact isPairOperator_of_eq h2 (unitaryLimit_turnEnd hv hw hc h hT)

/-- **Turned equations** have unique solutions. -/
theorem isInvertible_turnedPart (hi : (greenOperator (oppositeOperator (D.green β))
      (.const ℝ (β - D.fieldTerm T))).IsInvertible) :
    (greenOperator (oppositeOperator (D.green β))
      (.const ℝ (β - D.fieldTerm T'))).IsInvertible := by
  have h1 := isInvertible_unitaryLimit (isTurn_turnEnd hv hw hc h hβ r).opposite
    (norm_turnEnd (β := β) hv hw hc h r) hi
  rwa [unitaryLimit_turnEnd hv hw hc h hT] at h1

/-- **Turned equations** stay symmetric. -/
theorem adjoint_turnedPart (hs : β.toLinearMap.IsSymmetric)
    (ha : adjoint (β - D.fieldTerm T) = β - D.fieldTerm T) :
    adjoint (β - D.fieldTerm T') = β - D.fieldTerm T' := by
  have h1 := adjoint_unitaryLimit (isTurn_turnEnd hv hw hc h hβ r)
    (norm_turnEnd (β := β) hv hw hc h r) (D.adjoint_oppositeOperator_green hs hβ)
    (denseRange_green hβ) (injective_green hβ) ha
  rwa [unitaryLimit_turnEnd hv hw hc h hT] at h1

end Turn

end FurtherProofs.MonopoleKnot.SliceDatum

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Turned equations** have the same mass. -/
theorem HasLargeMass.turnedPart {P : DataPath Y V} {θ : C(Y, ℝ)} {ε : ℝ} {s : V}
    {β : (P.datum s).ZeroTerm} (hβ : ((P.datum s).line (.const ℝ β)).IsInvertible)
    {v w : Y → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) {c : ℝ} (hc : 0 < c) (h : ∀ y, c ≤ 1 + w y ⬝ᵥ v y)
    {T T' : C(Y, SpinorPair →L[ℝ] SpinorPair)} {r : unitInterval}
    (hT : ∀ y, T' y = (P.datum s).turnedPart v w T r y)
    (hm : P.HasLargeMass θ ε β (β - (P.datum s).fieldTerm T)) :
    P.HasLargeMass θ ε β (β - (P.datum s).fieldTerm T') := by
  obtain ⟨M, -, -, -, -, -, h0, -⟩ :=
    SliceDatum.exists_turnEnd_eq (D := P.datum s) hv hw hc h β r
  have h1 := SliceDatum.isTurn_neg (SliceDatum.isTurn_turnEnd (D := P.datum s) hv hw hc h hβ r)
  have h2 := h1.norm_compLpL_le (SliceDatum.norm_turnEnd (D := P.datum s) (β := β) hv hw hc h r)
    (M := P.functionTerm θ s) (h0 ▸ P.functionTerm_comp_fieldTerm θ M s) hm
  rwa [SliceDatum.unitaryLimit_turnEnd (D := P.datum s) hv hw hc h hT] at h2

end FurtherProofs.MonopoleKnot.DataPath
