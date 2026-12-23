/-
Operators over a cylinder which are connected by a segment.
-/
import Canon.Lemmas.MonopoleFloer.Signs.PathSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WithForms
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Operators which are connected by a segment

Two operators over the cylinder are connected by a segment.  If the limits stay invertible, and if
no solution on the way satisfies finitely many conditions, then the second operator is invertible
with these conditions if the first one is, and its sign is known.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.continuous_line`: the operators depend continuously on
  their terms.
* `FurtherProofs.MonopoleKnot.SliceDatum.Limit.isFredholm_of_mem_lines`: they are Fredholm.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsPathSign.eq_of_segment`: **the signs**.
-/

open scoped BoundedContinuousFunction Topology
open Set Filter MeasureTheory MonopoleFloer UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

/-- **The operators over the cylinder depend continuously on their terms.** -/
theorem continuous_line : Continuous (D.line) := by
  have h1 (b b' : ℝ →ᵇ D.ZeroTerm) (v : D.spinc.pairs.jets) := MetricBundle.norm_lineOperator_sub_le
    (Ψ := D.metric.cylinderEnd 1 (by norm_num)) (F := D.pairs) (F' := D.spinc.pairs)
    (γ := pairSymbol) (L := slicePair.toContinuousLinearEquiv.toContinuousLinearMap)
    (L' := slicePair.symm.toContinuousLinearEquiv.toContinuousLinearMap) isOpen_empty
    (ε := ‖b' - b‖) (norm_nonneg _) (b := b) (b' := b') (fun t _ => (b' - b).norm_coe_le_norm t)
    (G := v) (by simp)
  refine continuous_iff_continuousAt.2 fun b => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_id (x := 𝓝 b))).const_mul
    (‖slicePair.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ *
      ‖slicePair.toContinuousLinearEquiv.toContinuousLinearMap‖)
  rw [mul_zero] at h2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun b' => ?_) h2
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine (h1 b b' v).trans_eq ?_
  rw [mul_right_comm _ ‖b' - b‖]
  rfl

/-- An operator over the cylinder with given limits. -/
theorem line_mem_lines_of_tendsto {b : ℝ →ᵇ D.ZeroTerm} {β₀ β₁ : D.ZeroTerm}
    (h₀ : Tendsto b atBot (𝓝 β₀)) (h₁ : Tendsto b atTop (𝓝 β₁)) :
    D.line b ∈ D.lines (-1) (by norm_num) β₁ β₀ := by
  have h2 : Tendsto (fun t : ℝ => (-1 : ℝ) * t) atBot atTop :=
    tendsto_neg_atBot_atTop.congr fun t => (neg_one_mul t).symm
  have h3 : Tendsto (fun t : ℝ => (-1 : ℝ) * t) atTop atBot :=
    tendsto_neg_atTop_atBot.congr fun t => (neg_one_mul t).symm
  exact ⟨b, h₁.comp h2, h₀.comp h3, rfl⟩

private theorem segment_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (b b' : X) :
    (1 - ((0 : unitInterval) : ℝ)) • b + ((0 : unitInterval) : ℝ) • b' = b ∧
      (1 - ((1 : unitInterval) : ℝ)) • b + ((1 : unitInterval) : ℝ) • b' = b' := by
  simp

/-- **Operators with invertible limits** are Fredholm operators. -/
theorem Limit.isFredholm_of_mem_lines {r s : D.Limit}
    {K : D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
    (hK : K ∈ D.lines (-1) (by norm_num) r.term s.term) : K.IsFredholm := by
  have h := MetricBundle.isFredholm_of_mem_lineOperators
    (Ψ := D.metric.cylinderEnd (-1) (by norm_num)) (F := D.pairs) (F' := D.spinc.pairs)
    (γ := pairSymbol) (L := slicePair.toContinuousLinearEquiv)
    (L' := slicePair.symm.toContinuousLinearEquiv) D.isIdentification_pairs
    (β₀ := r.term) (β₁ := s.term)
  exact h r.isInvertible_line s.isInvertible_line hK

variable {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  {e : D.LimitPath → ℤ}

set_option maxHeartbeats 400000 in
/-- **The signs of operators which are connected by a segment.** -/
theorem IsPathSign.eq_of_segment (he : IsPathSign ρ e) {p q : D.LimitPath} {b b' : ℝ →ᵇ D.ZeroTerm}
    (hp : ∀ z : unitInterval, Tendsto (fun t => (1 - z : ℝ) • b t + (z : ℝ) • b' t) atTop
      (𝓝 (p.1 z).term))
    (hq : ∀ z : unitInterval, Tendsto (fun t => (1 - z : ℝ) • b t + (z : ℝ) • b' t) atBot
      (𝓝 (q.1 z).term)) {k : ℕ} {ℓ : D.spinc.pairs.jets →L[ℝ] Fin k → ℝ}
    (hi : (withForms (D.line b) ℓ).IsInvertible)
    (h : ∀ z ∈ Icc (0 : ℝ) 1, ∀ v, D.line ((1 - z) • b + z • b') v = 0 → ℓ v = 0 → v = 0) :
    (withForms (D.line b') ℓ).IsInvertible ∧ ρ (p.1 1) (q.1 1) (withForms (D.line b') ℓ) =
      e p * e q * ρ (p.1 0) (q.1 0) (withForms (D.line b) ℓ) := by
  let L (z : unitInterval) := D.line ((1 - z : ℝ) • b + (z : ℝ) • b')
  have hL : Continuous L := continuous_line.comp (by fun_prop)
  have h0 : L 0 = D.line b := congrArg D.line (segment_eq b b').1
  have h1 : L 1 = D.line b' := congrArg D.line (segment_eq b b').2
  have hm (z : unitInterval) : L z ∈ D.lines (-1) (by norm_num) (p.1 z).term (q.1 z).term :=
    line_mem_lines_of_tendsto (hq z) (hp z)
  obtain ⟨R, hR, hR'⟩ : ∃ R : D.spinc.pairs.jets × (Fin 0 → ℝ) →L[ℝ]
      Lp PairSpace 2 D.metric.cylinder.volume × (Fin (0 + k) → ℝ), R.IsInvertible ∧
        corner R = L 0 := by
    rw [Nat.zero_add]
    exact ⟨_, hi, (corner_withForms _ _).trans h0.symm⟩
  have h2 := isInvertible_withForms hL (ℓ := fun _ => ℓ)
    (fun z => Limit.isFredholm_of_mem_lines (hm z)) hR hR' fun z v hv => h z z.2 v hv
  have h3 := he.eq_of_continuous (p := p) (q := q) (continuous_withForms hL continuous_const)
    (fun z => by rw [corner_withForms]; exact hm z) h2
  rw [h0, h1] at h3
  exact ⟨h1 ▸ h2 1, h3⟩

end FurtherProofs.MonopoleKnot.SliceDatum
