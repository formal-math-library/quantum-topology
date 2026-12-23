/-
Linearised equations which differ in the direction normal to the boundary.
-/
import Canon.Lemmas.MonopoleFloer.Push.FarTerms

/-!
# Terms which change in the normal direction

If an equation over the cylinder is bounded below, then so are the equations which differ from it in
the direction normal to the boundary, and those near them, as soon as they bound the component in
this direction.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_norm_line_sub_le_mul`: terms which are near each
  other.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_norm_le_of_normal`: **the bound**.
-/

open scoped BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

variable (D) in
/-- **Equations whose terms are near each other.** -/
theorem exists_norm_line_sub_le_mul : ∃ C, 0 ≤ C ∧ ∀ {ε : ℝ} {b b' : ℝ →ᵇ D.ZeroTerm},
    (∀ t, ‖b' t - b t‖ ≤ ε) → ∀ v, ‖D.line b' v - D.line b v‖ ≤ C * ε * ‖v‖ := by
  refine ⟨‖slicePair.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ *
    ‖slicePair.toContinuousLinearEquiv.toContinuousLinearMap‖, by positivity,
    fun {ε b b'} h v => ?_⟩
  have h1 := MetricBundle.norm_lineOperator_sub_le (Ψ := D.metric.cylinderEnd 1 (by norm_num))
    (F := D.pairs) (F' := D.spinc.pairs) (γ := pairSymbol)
    (L := slicePair.toContinuousLinearEquiv.toContinuousLinearMap)
    (L' := slicePair.symm.toContinuousLinearEquiv.toContinuousLinearMap) isOpen_empty
    ((norm_nonneg _).trans (h 0)) (b := b) (b' := b') (fun t _ => h t) (G := v) (by simp)
  rw [mul_right_comm _ _ ε]
  exact h1

/-- **Equations which differ in the direction `N`** are bounded below if one of them is and if they
bound the component in this direction. -/
theorem exists_norm_le_of_normal {b₀ N c₀ : ℝ →ᵇ D.ZeroTerm} {f : ℝ → ℝ} {M : ℝ}
    (hf : ∀ t, |f t| ≤ M) (hc₀ : ∀ t, c₀ t = b₀ t + f t • N t) {g : D.spinc.pairs.jets → ℝ}
    (hg : ∀ v, 0 ≤ g v) {K₀ : ℝ} (h₀ : ∀ v, ‖v‖ ≤ K₀ * (‖D.line c₀ v‖ + g v)) (K₁ : ℝ) :
    ∃ κ > 0, ∃ K, ∀ {m : ℝ → ℝ} {b c' : ℝ →ᵇ D.ZeroTerm}, (∀ t, |m t| ≤ M) →
      (∀ t, b t = b₀ t + m t • N t) → (∀ t, ‖c' t - b t‖ ≤ κ) → ∀ v,
        ‖D.line (b₀ + N) v - D.line b₀ v‖ ≤ K₁ * (‖D.line b v‖ + g v) →
          ‖v‖ ≤ K * (‖D.line c' v‖ + g v) := by
  obtain ⟨C, hC, h⟩ := exists_norm_line_sub_le_mul D
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf 0)
  set L := |K₀| * (1 + 2 * M * |K₁|)
  have hL : 0 ≤ L := by positivity
  refine ⟨(2 * (L * C + 1))⁻¹, by positivity, 2 * L, fun {m b c'} hm hb hc' v hv => ?_⟩
  set κ := (2 * (L * C + 1))⁻¹
  have h0 : 0 ≤ ‖D.line b v‖ + g v := add_nonneg (norm_nonneg _) (hg v)
  have h1 := norm_le_norm_add_norm_sub (D.line c' v) (D.line b v)
  have h2 := h hc' v
  have h3 := norm_le_norm_add_norm_sub' (D.line c₀ v) (D.line b₀ v)
  have h4 := norm_le_norm_add_norm_sub (D.line b v) (D.line b₀ v)
  have h5 := norm_line_sub_le hf hc₀ v
  have h6 := norm_line_sub_le hm hb v
  have h7 := mul_le_mul_of_nonneg_left
    (hv.trans (mul_le_mul_of_nonneg_right (le_abs_self K₁) h0)) hM
  have h8 : ‖v‖ ≤ L * (‖D.line b v‖ + g v) :=
    calc ‖v‖ ≤ |K₀| * (‖D.line c₀ v‖ + g v) := (h₀ v).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (add_nonneg (norm_nonneg _) (hg v)))
      _ ≤ |K₀| * ((1 + 2 * M * |K₁|) * (‖D.line b v‖ + g v)) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = L * (‖D.line b v‖ + g v) := (mul_assoc _ _ _).symm
  have h9 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right h2 _)) hL
  have h10 : (L * C + 1) * κ * ‖v‖ = ‖v‖ / 2 := by
    simp only [κ]
    field_simp
  have h11 : 0 ≤ κ * ‖v‖ := by positivity
  linarith

end FurtherProofs.MonopoleKnot.SliceDatum
