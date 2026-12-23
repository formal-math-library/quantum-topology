import Canon.Lemmas.Supplements.CobordismAction.RegionFrames

/-!
# The frames of the strand region next to its core lines

Next to the lines over the centres of the gaps the frame of the strand region with its positions is
diagonal and positive, and the collapse of the region has a diagonal derivative which forgets the
first two coordinates.

## Main results

* `Supplements.exists_regionFrameMatrix_eq_diagonal`: the frame next to a core line.
* `Supplements.exists_fderiv_regionCollapse_eq`: the derivative of the collapse there.
-/

open CobordismSingularities HigherBord
open scoped ContDiff Topology

noncomputable section

namespace Supplements

/-- Where the upper half of the rise vanishes it is stationary. -/
theorem deriv_upperRise_eq_zero {r : ℝ} (h : upperRise r = 0) : deriv upperRise r = 0 :=
  IsLocalMin.deriv_eq_zero (.of_forall fun s => h.trans_le (upperRise_nonneg s))

/-- The derivative of the coordinates round a bead next to a core line. -/
theorem fderiv_coreChart {z : Fin 3 → ℝ} (hz : (100 * z 0) ^ 2 + (100 * z 1) ^ 2 ≤ Real.exp 1 ^ 2)
    (u : Fin 3 → ℝ) :
    fderiv ℝ coreChart z u 2 + fderiv ℝ coreChart z u 1 * coreChart z 2 =
        100 * Real.exp (-coreChart z 1) * u 0 ∧
      fderiv ℝ coreChart z u 3 + fderiv ℝ coreChart z u 1 * coreChart z 3 =
        100 * Real.exp (-coreChart z 1) * u 1 ∧
      fderiv ℝ coreChart z u 4 + fderiv ℝ coreChart z u 0 * coreChart z 4 =
        Real.exp (-coreChart z 0) * (deriv coreHeight (z 2) * u 2) := by
  have hd := fderiv_beadSystem_coreChart z u
  rw [fderiv_beadSystem] at hd
  have hU : upperRise (coreChart z 1) = 0 := upperRise_eq_zero ((beadChart_one_le_iff _).2 hz)
  have e₂ := congrFun hd 2
  have e₃ := congrFun hd 3
  have e₄ := congrFun hd 4
  simp only [Matrix.cons_val, beadScale, hU, deriv_upperRise_eq_zero hU] at e₂ e₃ e₄
  have hexp : ∀ r : ℝ, Real.exp (-r) * Real.exp r = 1 := fun r => by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  set c := coreChart z
  set d := fderiv ℝ coreChart z u
  refine ⟨?_, ?_, ?_⟩
  · linear_combination Real.exp (-c 1) * e₂ - (d 2 + d 1 * c 2) * hexp (c 1)
  · linear_combination Real.exp (-c 1) * e₃ - (d 3 + d 1 * c 3) * hexp (c 1)
  · linear_combination Real.exp (-c 0) * e₄ - (d 4 + d 0 * c 4) * hexp (c 0)

/-- Next to a core line the collapse moves a point to the line, at a height that depends on its
height alone. -/
theorem regionCollapse_one_eq {q : Fin 3 → ℝ}
    (h : gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2 ≤ 1 / 4) : regionCollapse 1 q =
      ![q 0 - gapOffset (q 0), q 1 - gapOffset (q 1),
        q 2 - coreWeight (gapOffset (q 2) ^ 2) * gapOffset (q 2)] := by
  have hw : coreWeight (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [regionCollapse, coreDisplacement, hw]
  ext i
  fin_cases i <;> simp

/-- The collapse moves a point next to a core line to where the framing is that of the links. -/
theorem strandWeight_regionCollapse_one {q : Fin 3 → ℝ}
    (h : gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2 ≤ 1 / 4) :
    strandWeight (regionCollapse 1 q) = 1 := by
  rw [regionCollapse_one_eq h]
  refine Real.smoothTransition.one_of_one_le ?_
  simp [gapOffset_sub_self]

/-- **The derivative of the collapse next to a core line.**  It keeps the height of vectors, or the
point is moved to the neighbourhood of a bead. -/
theorem exists_fderiv_regionCollapse_eq {q : Fin 3 → ℝ}
    (h' : gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2 < 1 / 4) :
    ∃ c : ℝ, (∀ u, fderiv ℝ (regionCollapse 1) q u = ![0, 0, c * u 2]) ∧
      (c = 1 ∨ gapOffset (regionCollapse 1 q 2) ^ 2 ≤ 1 / 2) := by
  have hF := contDiff_regionCollapse_one.differentiable (by simp)
  have hc : ∀ i : Fin 3, Continuous fun y : Fin 3 → ℝ => gapOffset (y i) ^ 2 := fun i =>
    continuous_gapOffset_sq.comp (continuous_apply i)
  have hev : ∀ᶠ y : Fin 3 → ℝ in 𝓝 q, gapOffset (y 0) ^ 2 + gapOffset (y 1) ^ 2 < 1 / 4 :=
    ((hc 0).add (hc 1)).continuousAt.eventually_lt_const h'
  let f : ℝ → ℝ := fun t => regionCollapse 1 ![q 0, q 1, t] 2
  have hf : Differentiable ℝ f := by
    refine (differentiable_pi.1 hF 2).comp (differentiable_pi.2 fun i => ?_)
    fin_cases i
    exacts [differentiable_const _, differentiable_const _, differentiable_id]
  have key : ∀ i : Fin 3, gapOffset (q i) ^ 2 < 1 / 4 → ∀ᶠ y : Fin 3 → ℝ in 𝓝 q,
      y i - gapOffset (y i) = 4 * (round (q i / 4) : ℝ) := fun i hi => by
    have h₁ : |q i - 4 * (round (q i / 4) : ℝ)| < 1 :=
      (sq_lt_one_iff_abs_lt_one _).1 (hi.trans (by norm_num))
    have h₂ : Continuous fun y : Fin 3 → ℝ => |y i - 4 * (round (q i / 4) : ℝ)| := by fun_prop
    filter_upwards [(continuous_apply i).continuousAt.eventually (eventually_gapOffset (q i)),
      h₂.continuousAt.eventually_lt_const h₁] with y hy hy'
    rw [hy.resolve_right fun h => not_le.2 hy' h.2, sub_sub_cancel]
  have key₀ : ∀ᶠ y : Fin 3 → ℝ in 𝓝 q, regionCollapse 1 y 0 = 4 * (round (q 0 / 4) : ℝ) := by
    filter_upwards [hev, key 0 (by linarith [sq_nonneg (gapOffset (q 1))])] with y hy hy'
    exact (congrFun (regionCollapse_one_eq hy.le) 0).trans hy'
  have key₁ : ∀ᶠ y : Fin 3 → ℝ in 𝓝 q, regionCollapse 1 y 1 = 4 * (round (q 1 / 4) : ℝ) := by
    filter_upwards [hev, key 1 (by linarith [sq_nonneg (gapOffset (q 0))])] with y hy hy'
    exact (congrFun (regionCollapse_one_eq hy.le) 1).trans hy'
  have hd : ∀ u, fderiv ℝ (regionCollapse 1) q u = ![0, 0, deriv f (q 2) * u 2] := fun u =>
      funext fun i => by
    have hi := hasFDerivAt_pi'.1 (hF q).hasFDerivAt i
    fin_cases i
    · exact congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L u)
        (hi.unique ((hasFDerivAt_const _ q).congr_of_eventuallyEq key₀))
    · exact congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L u)
        (hi.unique ((hasFDerivAt_const _ q).congr_of_eventuallyEq key₁))
    · have h₂ : HasFDerivAt (fun y : Fin 3 → ℝ => f (y 2)) _ q :=
        ((hf (q 2)).hasDerivAt.comp_hasFDerivAt q
          (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) 2 q) :)
      refine congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L u)
        (hi.unique (h₂.congr_of_eventuallyEq ?_))
      filter_upwards [hev] with y hy
      rw [regionCollapse_one_eq hy.le]
      exact (congrFun (regionCollapse_one_eq (q := ![q 0, q 1, y 2]) h'.le) 2).symm
  refine ⟨_, hd, ?_⟩
  obtain ⟨-, hB, -⟩ := fderiv_regionCollapse q (Pi.single 2 1)
  rw [hd] at hB
  refine hB.symm.imp (fun h => by simpa using h) fun h => ?_
  rw [strandWeight_regionCollapse_one h'.le, one_mul] at h
  linarith [Real.smoothTransition.eq_one_iff_one_le.1 h]

/-- **The frame of the strand region next to a core line** is diagonal and positive. -/
theorem exists_regionFrameMatrix_eq_diagonal {q : Fin 3 → ℝ}
    (h : gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2 ≤ 1 / 10000) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ regionFrameMatrix q = Matrix.diagonal ![a, a, b] := by
  have hz : (100 * gapVector q 0) ^ 2 + (100 * gapVector q 1) ^ 2 ≤ Real.exp 1 ^ 2 := by
    have h₁ : (100 * gapVector q 0) ^ 2 + (100 * gapVector q 1) ^ 2 ≤ 1 := by
      change (100 * gapOffset (q 0)) ^ 2 + (100 * gapOffset (q 1)) ^ 2 ≤ 1
      linarith
    exact h₁.trans (one_le_pow₀ (Real.one_le_exp zero_le_one))
  have hz' : gapVector q 0 ^ 2 + gapVector q 1 ^ 2 < 5 / 8 := h.trans_lt (by norm_num)
  have hS : strandWeight (regionCollapse 1 q) = 1 :=
    strandWeight_regionCollapse_one (h.trans (by norm_num))
  set c := coreChart (gapVector q) with hc
  set B := beadWeight (regionCollapse 1 q) with hB
  have hU : upperRise (c 1) = 0 := upperRise_eq_zero ((beadChart_one_le_iff _).2 hz)
  have hy : cutPosition q = _ := offsetPosition_of_le hz'.le
  have key : ∀ u, regionFrame q u 0 = 100 * Real.exp (-c 1) * u 0 ∧
      regionFrame q u 1 = 100 * Real.exp (-c 1) * u 1 ∧
      regionFrame q u 2 = (1 - B + B * (100 * Real.exp (-c 0))) * u 2 := fun u => by
    obtain ⟨p₀, p₁, p₃, p₄, p₆⟩ := fderiv_offsetPosition hz' u
    rw [← fderiv_cutPosition] at p₀ p₁ p₃ p₄ p₆
    obtain ⟨e₀, e₁, e₂⟩ := fderiv_coreChart hz u
    obtain ⟨-, hF, hb⟩ := fderiv_regionCollapse q u
    have k₀ : regionFrame q u 0 =
      (1 - strandWeight (regionCollapse 1 q)) * fderiv ℝ (regionCollapse 1) q u 0 +
        strandWeight (regionCollapse 1 q) * (fderiv ℝ cutPosition q u 3 +
          (fderiv ℝ cutPosition q u 1 +
            upperRise (cutPosition q 1) * fderiv ℝ cutPosition q u 0) * cutPosition q 3) := rfl
    have k₁ : regionFrame q u 1 =
      (1 - strandWeight (regionCollapse 1 q)) * fderiv ℝ (regionCollapse 1) q u 1 +
        strandWeight (regionCollapse 1 q) * (fderiv ℝ cutPosition q u 4 +
          (fderiv ℝ cutPosition q u 1 +
            upperRise (cutPosition q 1) * fderiv ℝ cutPosition q u 0) * cutPosition q 4) := rfl
    have k₂ : regionFrame q u 2 =
      (1 - strandWeight (regionCollapse 1 q) * beadWeight (regionCollapse 1 q)) *
          fderiv ℝ (regionCollapse 1) q u 2 +
        strandWeight (regionCollapse 1 q) * beadWeight (regionCollapse 1 q) *
          (fderiv ℝ cutPosition q u 6 + fderiv ℝ cutPosition q u 0 * cutPosition q 6) := rfl
    rw [hS] at k₀ k₁ k₂ hF
    rw [hy] at k₀ k₁ k₂
    simp only [Matrix.cons_val, ← hc, hU] at k₀ k₁ k₂
    rw [← hc] at e₀ e₁ e₂
    rw [p₀, p₁, p₃] at k₀
    rw [p₀, p₁, p₄] at k₁
    rw [p₀] at k₂
    refine ⟨by linear_combination k₀ + e₀, by linear_combination k₁ + e₁, ?_⟩
    rcases hb with hb | hb
    · rw [p₆ hb, heightWeight_eq_one hb.le, ← hB] at k₂
      rw [deriv_coreHeight hb] at e₂
      rw [one_mul, ← hB] at hF
      rcases hF with hF | hF
      · rw [hF] at k₂ ⊢
        linear_combination k₂ + e₂
      · rw [hF] at k₂
        linear_combination k₂ + B * e₂
    · rw [one_mul, hb] at hF
      rw [hb] at k₂
      rw [hB, hb]
      linear_combination k₂ + hF.resolve_left zero_ne_one
  have hB₀ : 0 ≤ B := Real.smoothTransition.nonneg _
  have hB₁ : B ≤ 1 := Real.smoothTransition.le_one _
  refine ⟨100 * Real.exp (-c 1), 1 - B + B * (100 * Real.exp (-c 0)), by positivity, ?_, ?_⟩
  · rcases hB₀.eq_or_lt with h₀ | h₀
    · rw [← h₀]
      norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hB₁) (by positivity)
  · ext i j
    obtain ⟨k₀, k₁, k₂⟩ := key (Pi.single j 1)
    fin_cases i
    · exact k₀.trans (by fin_cases j <;> simp)
    · exact k₁.trans (by fin_cases j <;> simp)
    · exact k₂.trans (by fin_cases j <;> simp)

end Supplements
