/-
Gauge transformations and the signs of the linearised monopole equations, read backwards.
-/
import Canon.Lemmas.MonopoleFloer.Signs.OppositeLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointStatics
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.OppositeTurns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LinearParts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PathTurns

/-!
# Gauge transformations and opposite signs

The linearised monopole equations on a cylinder, read backwards, have coherent signs as well.  Gauge
transformations of the slice act on the values by isometries, and they keep these signs.  The same
is so for the adjoint operators.  If a path of gauge transformations begins at the identity, then it
carries a limit along, and the signs of the adjoint operators do not jump.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsPathLine.keepsGreenSigns_opposite`: **gauge
  transformations keep opposite signs.**
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isComplexFor_opposite`: the complex structure, and
  the complex signs.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsPathLine.exists_isComplexTurn`: gauge transformations
  as turns which commute with the complex structure.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsPathLine.isStaticSign_adjoint`: **the signs of adjoint
  operators do not jump** along gauge transforms of a limit.
-/

open ContinuousLinearMap (adjoint)
open MeasureTheory UniformSpace WithLp
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)
open private norm_term from Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LinearParts

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {U T β b b' : H →L[ℝ] H}

private theorem neg_sub_comp : -((β - T) ∘L U) = (T - β) ∘L U := by
  rw [← ContinuousLinearMap.neg_comp, neg_sub]

private theorem comp_sub_of_comp_sub (h : U ∘L (b - β) = (β - T) ∘L U + (b' - β) ∘L U) :
    U ∘L (β - b) = (T - β) ∘L U + (β - b') ∘L U := by
  rw [← neg_sub b β, ContinuousLinearMap.comp_neg, h, neg_add, neg_sub_comp, neg_sub_comp]

end Abstract

section Opposite

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : PathOperator H}

/-- The values of opposite operators are dense. -/
private theorem denseRange_opposite (h : DenseRange R) : DenseRange (oppositeOperator R) :=
  (backwardPath.surjective.denseRange.comp h backwardPath.continuous).mono <| by
    rintro _ ⟨f, rfl⟩
    exact ⟨_, oppositeOperator_neg_backwardPath R f⟩

/-- Opposite operators are injective. -/
private theorem injective_opposite (h : Function.Injective R) :
    Function.Injective (oppositeOperator R) := fun f g hfg => by
  have h1 (f : SquarePaths H) : oppositeOperator R f = backwardPath (R (-backwardPath f)) := by
    have h2 : -backwardPath (-backwardPath f) = f := by
      rw [map_neg, neg_neg, backwardPath_backwardPath]
    exact (congrArg _ h2).symm.trans (oppositeOperator_neg_backwardPath R _)
  rw [h1, h1] at hfg
  exact backwardPath.injective (neg_injective (h (backwardPath.injective hfg)))

end Opposite

variable {D : SliceDatum} {β : D.ZeroTerm}

/-! ### The action on the values -/

/-- Gauge transformations are isometries. -/
private theorem norm_turnValues (g : D.turns) (x : Completion (SmoothSection D.pairs)) :
    ‖turnValues g x‖ = ‖x‖ := (completionCongr (D.turnSection g)).norm_map x

private theorem turnValues_one : turnValues (1 : D.turns) = .id ℝ _ :=
  ContinuousLinearMap.ext fun x => by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (turnValues 1).continuous continuous_id
    | ih v => exact (completionCongr_coe (D.turnSection 1) v).trans (by rw [map_one]; rfl)

/-- Transforms of triples by two numbers. -/
private theorem norm_turnTriple_sub_le (z w : ℂ) (p : SlicePair) :
    ‖turnTriple z p - turnTriple w p‖ ≤ ‖z - w‖ * ‖p‖ := by
  have h : turnTriple z p - turnTriple w p = toLp 2 (0, phase (z - w) p.snd) := by
    refine ofLp_injective 2 (Prod.ext (sub_self _) ?_)
    change phase z p.snd - phase w p.snd = phase (z - w) p.snd
    rw [map_sub, LinearMap.sub_apply]
  rw [h, norm_toLp_snd, norm_phase, mul_comm]
  exact mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ p) (norm_nonneg _)

/-- Gauge transformations which are uniformly close act in almost the same way. -/
private theorem norm_turnValues_sub_le {g h : D.turns} {C : ℝ} (h₀ : 0 ≤ C)
    (hC : ∀ y, ‖(g.1 y : ℂ) - h.1 y‖ ≤ C) : ‖turnValues g - turnValues h‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ h₀ fun x => ?_
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_le (turnValues g - turnValues h).continuous.norm
      (continuous_const.mul continuous_norm)
  | ih v =>
    have h1 : (turnValues g - turnValues h) v =
        (D.turnSection g v - D.turnSection h v : SmoothSection D.pairs) :=
      (congrArg₂ (· - ·) (completionCongr_coe (D.turnSection g) v)
        (completionCongr_coe (D.turnSection h) v)).trans (Completion.coe_sub _ _).symm
    rw [h1, Completion.norm_coe, Completion.norm_coe]
    exact SmoothSection.norm_le_mul fun y => (norm_turnTriple_sub_le (g.1 y) (h.1 y) (v y)).trans
      (mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _))

/-- Gauge transformations which move continuously. -/
private theorem continuous_turnValues {u : unitInterval → D.turns}
    (hu : Continuous fun p : unitInterval × D.Slice => ((u p.1).1 p.2 : ℂ)) :
    Continuous fun z => turnValues (u z) := by
  let f : C(unitInterval, C(D.Slice, ℂ)) := ContinuousMap.curry ⟨_, hu⟩
  refine continuous_iff_continuousAt.2 fun w => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  exact squeeze_zero (fun _ => norm_nonneg _) (fun z => norm_turnValues_sub_le
    (norm_nonneg (f z - f w)) fun y => (f z - f w).norm_coe_le_norm y)
      (tendsto_iff_norm_sub_tendsto_zero.1 (f.continuous.tendsto w))

/-! ### Opposite signs -/

/-- Gauge transformations carry the opposite limits to each other. -/
theorem turnValues_comp_opposite (u : D.turns) (s : D.Limit) : turnValues u ∘L (β - s.term) =
    (turnTerm u β - β) ∘L turnValues u + (β - Limit.term (u • s)) ∘L turnValues u :=
  comp_sub_of_comp_sub (turnValues_comp u s)

variable (hβ : (D.line (.const ℝ β)).IsInvertible)
include hβ

/-- **Gauge transformations** are turns for the opposite operators. -/
theorem isTurn_opposite (u : D.turns) :
    IsTurn (H := Completion (SmoothSection D.pairs)) (oppositeOperator (D.green β))
      (.const ℝ (turnValues u)) (.const ℝ ((turnTerm u β - β) ∘L turnValues u)) := by
  rw [← neg_sub_comp]
  exact (isTurn_turnValues hβ u).opposite

variable {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  {τ : D.Limit → D.Limit → BorderFunction (SquarePaths (Completion (SmoothSection D.pairs)))
    (SquarePaths (Completion (SmoothSection D.pairs)))}

/-- **Gauge transformations keep opposite signs.** -/
theorem IsPathLine.keepsGreenSigns_opposite (h : IsPathLine β ρ τ) (hρ : D.IsLimitLine ρ)
    (u : D.turns) (s t : D.Limit) :
    KeepsGreenSigns (H := Completion (SmoothSection D.pairs)) 1 (oppositeOperator (D.green β))
      (turnValues u) ((turnTerm u β - β) ∘L turnValues u) (β - s.term) (β - t.term)
        (oppositeSigns τ s t) (oppositeSigns τ (u • s) (u • t)) := by
  have h1 : KeepsGreenSigns (H := Completion (SmoothSection D.pairs)) (-1) (D.green β)
      (turnValues u) ((β - turnTerm u β) ∘L turnValues u) (s.term - β) (t.term - β) (τ s t)
        (τ (u • s) (u • t)) := fun {p q S S'} hS hSi hSS' => h.eq_of_turned hβ hρ u hS hSi hSS'
  have h2 : KeepsGreenSigns (H := Completion (SmoothSection D.pairs)) 1
      (oppositeOperator (D.green β)) (turnValues u) (-((β - turnTerm u β) ∘L turnValues u))
        (-(s.term - β)) (-(t.term - β)) (oppositeSigns τ s t) (oppositeSigns τ (u • s) (u • t)) :=
    h1.opposite (neg_neg 1).symm
  rwa [neg_sub_comp, neg_sub, neg_sub] at h2

/-- **The complex structure** for the opposite operators. -/
theorem exists_isComplexFor_opposite : ∃ C, IsComplexFor (H := Completion (SmoothSection D.pairs))
      (oppositeOperator (D.green β)) D.isComplexField.term C ∧
    (∀ s : D.ComplexTerm, conjugateTerm D.isComplexField.term C (β - s.1) = β - s.1) ∧
    ∀ {ρ : D.Limit → D.Limit →
        BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
      {τ : D.Limit → D.Limit → BorderFunction (SquarePaths (Completion (SmoothSection D.pairs)))
        (SquarePaths (Completion (SmoothSection D.pairs)))}, IsPathLine β ρ τ → D.IsLimitLine ρ →
      ∀ s t : D.ComplexTerm, IsMultiple 1 (greenHull (H := Completion (SmoothSection D.pairs)) 1
        (oppositeOperator (D.green β)) (β - s.1) (β - t.1))
          (complexSigns (onUnknowns (H := Completion (SmoothSection D.pairs))
            (oppositeOperator (D.green β)) D.isComplexField.term C)
              (D.isComplexField.term.compLpL 2 volume)) (oppositeSigns τ (.inr s) (.inr t)) := by
  refine (exists_isComplexFor_green hβ).elim fun C hC => ?_
  refine ⟨-C, hC.1.opposite, fun s => ?_, fun {ρ τ} h hρ s t => ?_⟩
  · have h1 := conjugateTerm_neg_neg (J := D.isComplexField.term) (C := C) (β := s.1 - β)
    rwa [hC.2 s, neg_sub] at h1
  · have h1 := hC.1.isMultiple_complexSigns_opposite (σ' := 1)
      (h.isGreenLine.isSignedLine.isOperatorClass (.inr s) (.inr t)) (hC.2 s) (hC.2 t)
      (h.isMultiple_complexSigns hβ hρ hC.1 s t) (neg_neg 1).symm
    rw [neg_sub, neg_sub] at h1
    exact h1

/-! ### Signs of adjoint operators -/

variable {𝓛 : Type*} {ℓ : 𝓛 → D.Limit} {x x' y y' : 𝓛} {b : D.ComplexTerm}

/-- **Gauge transformations as turns** of the opposite operators, which keep the signs and commute
with the complex structure. -/
theorem IsPathLine.exists_isComplexTurn (h : IsPathLine β ρ τ) (hρ : D.IsLimitLine ρ) (u : D.turns)
    (hx' : ℓ x' = u • ℓ x) (hy : ℓ y = .inr b) (hy' : ℓ y' = u • ℓ y) :
    ∃ C, IsComplexTurn (H := Completion (SmoothSection D.pairs)) (oppositeOperator (D.green β)) 1
      (fun l => β - (ℓ l).term) (fun l m => oppositeSigns τ (ℓ l) (ℓ m)) (turnValues u)
        ((turnTerm u β - β) ∘L turnValues u) D.isComplexField.term C x x' y y' := by
  refine (exists_isComplexFor_opposite hβ).elim fun C hC => ⟨C, ?_⟩
  have h6 : ℓ y' = .inr (u • b) := by
    rw [hy', hy]
    rfl
  have h7 := hC.2.1 b
  have h8 := hC.2.1 (u • b)
  have h9 := hC.2.2 h hρ b (u • b)
  have h1 := turnValues_comp_opposite (β := β) u (ℓ x)
  have h2 := turnValues_comp_opposite (β := β) u (ℓ y)
  refine ⟨isTurn_opposite hβ u, norm_turnValues u, by rw [hx']; exact h1, by rw [hy']; exact h2, ?_,
    hC.1, norm_term D.isComplexField, term_comp_turnValues u, by rw [hy]; exact h7,
    by rw [h6]; exact h8, by rw [hy, h6]; exact h9⟩
  rw [hx', hy']
  exact h.keepsGreenSigns_opposite hβ hρ u (ℓ x) (ℓ y)

variable {d : 𝓛 → ZMod 2} {υ : 𝓛 → 𝓛 → BorderFunction
    (SquarePaths (Completion (SmoothSection D.pairs)))
    (SquarePaths (Completion (SmoothSection D.pairs)))}

/-- **The signs of adjoint operators do not jump** if gauge transformations carry a limit along. -/
theorem IsPathLine.isStaticSign_adjoint (h : IsPathLine β ρ τ) (hρ : D.IsLimitLine ρ)
    (hυ : AreAdjointSigns (H := Completion (SmoothSection D.pairs)) (one_mul (1 : ℝ))
      (oppositeOperator (D.green β)) (fun l => β - (ℓ l).term) d
        (fun l m => oppositeSigns τ (ℓ l) (ℓ m)) υ) {u : unitInterval → D.turns} (hu0 : u 0 = 1)
    (hu : Continuous fun p : unitInterval × D.Slice => ((u p.1).1 p.2 : ℂ))
    (hx : Continuous fun z => Limit.term (u z • ℓ x)) (hx' : ℓ x' = u 1 • ℓ x) (hy : ℓ y = .inr b)
    (hy' : ℓ y' = u 1 • ℓ y) : IsStaticSign (H := Completion (SmoothSection D.pairs)) 1
      (adjoint (oppositeOperator (D.green β)))
        (fun z => adjoint (β - Limit.term (u z • ℓ x))) (υ x x') := by
  refine (h.exists_isComplexTurn hβ hρ (u 1) hx' hy hy').elim fun C hC => ?_
  have h1 := continuous_turnValues hu
  have h2 (z) := turnValues_comp_opposite (β := β) (u z) (ℓ x)
  have h3 : Continuous fun z => (turnTerm (u z) β - β) ∘L turnValues (u z) := by
    have h3 : (fun z => (turnTerm (u z) β - β) ∘L turnValues (u z)) = fun z =>
        turnValues (u z) ∘L (β - (ℓ x).term) - (β - Limit.term (u z • ℓ x)) ∘L turnValues (u z) :=
      funext fun z => eq_sub_of_add_eq (h2 z).symm
    rw [h3]
    exact (h1.clm_comp continuous_const).sub ((continuous_const.sub hx).clm_comp h1)
  have h4 : turnValues (u 0) = .id ℝ _ := hu0.symm ▸ turnValues_one
  have h5 : (turnTerm (u 0) β - β) ∘L turnValues (u 0) = 0 := by
    have h5 := h2 0
    rw [h4, hu0, one_smul] at h5
    rw [h4, hu0]
    exact add_eq_right.1 h5.symm
  exact hυ.isStaticSign (H := Completion (SmoothSection D.pairs))
    (injective_opposite (injective_green hβ)) (denseRange_opposite (denseRange_green hβ))
    (g := fun z => turnValues (u z)) (c := fun z => (turnTerm (u z) β - β) ∘L turnValues (u z)) hC
    h1 h3 h4 h5 (fun z => isTurn_opposite hβ (u z)) (fun z => norm_turnValues (u z))
    (fun z => term_comp_turnValues (u z)) h2 (by rw [hx'])

end FurtherProofs.MonopoleKnot.SliceDatum
