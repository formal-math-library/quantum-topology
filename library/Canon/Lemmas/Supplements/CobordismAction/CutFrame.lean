import Canon.Lemmas.Supplements.CobordismAction.CutModel

/-!
# The framing of the cut region is injective

The regular part of the strand region, cut open along its strands and beads, has a framing that near
the strands is the one of the links and away from them the one of space.  At every point it is
injective, and so are the maps on the straight path from the identity to it.

## Main results

* `Supplements.eq_zero_of_cutFrame_path`: the maps on the straight path are injective.
* `Supplements.eq_zero_of_cutFrame`: the framing is injective.
-/

open CobordismSingularities HigherBord
open scoped ContDiff Topology

noncomputable section

namespace Supplements

/-! ### Derivatives of the position and of the collapse -/

/-- If a component of a map agrees with a component of another one near a point, so do their
derivatives there. -/
theorem fderiv_apply_eq_of_eventually {m n k : ℕ} {f : (Fin k → ℝ) → Fin m → ℝ}
    {g : (Fin k → ℝ) → Fin n → ℝ} {z : Fin k → ℝ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) {i : Fin m} {j : Fin n} (h : ∀ᶠ y in 𝓝 z, f y i = g y j)
    (u : Fin k → ℝ) : fderiv ℝ f z u i = fderiv ℝ g z u j :=
  congrArg (fun L : (Fin k → ℝ) →L[ℝ] ℝ => L u) ((hasFDerivAt_pi'.1 hf.hasFDerivAt i).unique
    ((hasFDerivAt_pi'.1 hg.hasFDerivAt j).congr_of_eventuallyEq h))

/-- The derivative of the position is that of the position as a function of the offsets. -/
theorem fderiv_cutPosition (q : Fin 3 → ℝ) :
    fderiv ℝ cutPosition q = fderiv ℝ offsetPosition (gapVector q) := by
  have h : cutPosition =ᶠ[𝓝 q] fun q' => offsetPosition (q' - gapCentreAt q) := by
    filter_upwards [Filter.eventually_all.2 fun i : Fin 3 =>
      (continuous_apply i).continuousAt.eventually (eventually_gapOffset (q i))] with q' hq'
    refine offsetPosition_congr fun i => ?_
    have e : (q' - gapCentreAt q) i = q' i - 4 * (round (q i / 4) : ℝ) := by
      simp [gapCentreAt, gapVector, gapOffset]
    rw [e]
    exact hq' i
  rw [h.fderiv_eq, fderiv_comp_sub, gapCentreAt, sub_sub_cancel]

/-- The derivative of the position near a strand. -/
theorem fderiv_offsetPosition {z : Fin 3 → ℝ} (hz : z 0 ^ 2 + z 1 ^ 2 < 5 / 8) (u : Fin 3 → ℝ) :
    fderiv ℝ offsetPosition z u 0 = fderiv ℝ coreChart z u 0 ∧
      fderiv ℝ offsetPosition z u 1 = fderiv ℝ coreChart z u 1 ∧
      fderiv ℝ offsetPosition z u 3 = fderiv ℝ coreChart z u 2 ∧
      fderiv ℝ offsetPosition z u 4 = fderiv ℝ coreChart z u 3 ∧
      (z 2 ^ 2 < 17 / 32 → fderiv ℝ offsetPosition z u 6 = fderiv ℝ coreChart z u 4) := by
  have hp : DifferentiableAt ℝ offsetPosition z :=
    contDiff_offsetPosition.differentiable (by simp) z
  have hc : DifferentiableAt ℝ coreChart z := contDiff_coreChart.differentiable (by simp) z
  have hev : ∀ᶠ y : Fin 3 → ℝ in 𝓝 z, y 0 ^ 2 + y 1 ^ 2 < 5 / 8 :=
    (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).continuousAt.eventually_lt_const
      hz
  refine ⟨?_, ?_, ?_, ?_, fun h₂ => ?_⟩
  · exact fderiv_apply_eq_of_eventually hp hc
      (hev.mono fun y hy => by rw [offsetPosition_of_le hy.le]; rfl) u
  · exact fderiv_apply_eq_of_eventually hp hc
      (hev.mono fun y hy => by rw [offsetPosition_of_le hy.le]; rfl) u
  · exact fderiv_apply_eq_of_eventually hp hc
      (hev.mono fun y hy => by rw [offsetPosition_of_le hy.le]; rfl) u
  · exact fderiv_apply_eq_of_eventually hp hc
      (hev.mono fun y hy => by rw [offsetPosition_of_le hy.le]; rfl) u
  · have hev' : ∀ᶠ y : Fin 3 → ℝ in 𝓝 z, y 2 ^ 2 < 17 / 32 :=
      ((continuous_apply 2).pow 2).continuousAt.eventually_lt_const h₂
    refine fderiv_apply_eq_of_eventually hp hc ?_ u
    filter_upwards [hev, hev'] with y hy hy'
    rw [offsetPosition_of_le hy.le, heightWeight_eq_one hy'.le, one_mul]
    rfl

/-- Near a bead the height is the offset in the scale of the coordinates. -/
theorem deriv_coreHeight {z : ℝ} (hz : z ^ 2 < 17 / 32) : deriv coreHeight z = 100 := by
  have h : coreHeight =ᶠ[𝓝 z] fun y => 100 * y := by
    filter_upwards [(continuous_pow 2).continuousAt.eventually_lt_const hz] with y hy
    rw [coreHeight, heightWeight_eq_one hy.le, one_mul, sub_self, zero_mul, add_zero]
  rw [h.deriv_eq]
  simp

/-- The derivative of the coordinates round a bead. -/
theorem fderiv_beadSystem_coreChart (z u : Fin 3 → ℝ) :
    fderiv ℝ beadSystem (coreChart z) (fderiv ℝ coreChart z u) =
      ![0, 0, 100 * u 0, 100 * u 1, deriv coreHeight (z 2) * u 2] := by
  have hs : DifferentiableAt ℝ beadSystem (coreChart z) :=
    contDiff_beadSystem.differentiable (by simp) _
  have hc : DifferentiableAt ℝ coreChart z := contDiff_coreChart.differentiable (by simp) z
  have h₁ : beadSystem ∘ coreChart = fun z => ![1, 1, 100 * z 0, 100 * z 1, coreHeight (z 2)] :=
    funext fun z => mem_beadSpace_iff.2 ⟨beadChart_mem _, beadMap_beadChart _⟩
  have hl : ∀ i : Fin 3, HasDerivAt (fun s : ℝ => (z + s • u) i) (u i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u i)).const_add (z i)
  have hh : HasDerivAt coreHeight (deriv coreHeight (z 2)) ((z + (0 : ℝ) • u) 2) := by
    rw [zero_smul, add_zero]
    exact (contDiff_coreHeight.differentiable (by simp) (z 2)).hasDerivAt
  have h₂ := fderiv_comp z hs hc
  rw [← ContinuousLinearMap.comp_apply, ← h₂]
  refine fderiv_apply_eq_of_forall_hasDerivAt_line (hs.comp z hc) fun i => ?_
  rw [h₁]
  fin_cases i
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact (hl 0).const_mul 100
  · exact (hl 1).const_mul 100
  · exact hh.comp (0 : ℝ) (hl 2)

/-- At every point the collapse does not move the vectors, or the point is moved to the core, where
the framing is that of the links. -/
theorem fderiv_regionCollapse (q u : Fin 3 → ℝ) :
    (strandWeight (regionCollapse 1 q) = 1 ∨ fderiv ℝ (regionCollapse 1) q u = u) ∧
      (strandWeight (regionCollapse 1 q) * beadWeight (regionCollapse 1 q) = 1 ∨
        fderiv ℝ (regionCollapse 1) q u 2 = u 2) ∧
      (gapVector q 2 ^ 2 < 17 / 32 ∨ beadWeight (regionCollapse 1 q) = 0) := by
  have hF : DifferentiableAt ℝ (regionCollapse 1) q :=
    ((contDiff_regionCollapse.comp (contDiff_prodMk_right (1 : ℝ))).differentiable (by simp) q)
  have hg := gapVector_regionCollapse zero_le_one le_rfl q
  have hsq : ∀ {θ x : ℝ}, 0 ≤ θ → θ ≤ 1 → ((1 - θ) * x) ^ 2 ≤ x ^ 2 := fun {θ x} h h' => by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg x) (pow_le_one₀ (by linarith) (by linarith))
  have hc : ∀ i : Fin 3, Continuous fun y : Fin 3 → ℝ => gapOffset (y i) ^ 2 := fun i =>
    continuous_gapOffset_sq.comp (continuous_apply i)
  obtain ⟨w₀, w₁⟩ := coreWeight_mem (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2)
  obtain ⟨v₀, v₁⟩ := coreWeight_mem (gapOffset (q 2) ^ 2)
  have hB : gapOffset (regionCollapse 1 q 2) = gapOffset (q 2) →
      gapVector q 2 ^ 2 < 17 / 32 ∨ beadWeight (regionCollapse 1 q) = 0 := fun h => by
    rcases lt_or_ge (gapVector q 2 ^ 2) (17 / 32) with h₂ | h₂
    · exact Or.inl h₂
    · refine Or.inr (Real.smoothTransition.zero_of_nonpos ?_)
      rw [h]
      change _ ≤ gapOffset (q 2) ^ 2 at h₂
      linarith
  rcases lt_or_ge (1 / 2) (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2) with h | h
  · have hev : regionCollapse 1 =ᶠ[𝓝 q] id := by
      filter_upwards [((hc 0).add (hc 1)).continuousAt.eventually_const_lt h] with y hy
      exact regionCollapse_of_le hy.le 1
    have e : fderiv ℝ (regionCollapse 1) q u = u := by
      rw [hev.fderiv_eq, fderiv_id]
      rfl
    exact ⟨Or.inr e, Or.inr (by rw [e]), hB (by rw [regionCollapse_of_le h.le])⟩
  · set w := coreWeight (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2)
    set v := coreWeight (gapOffset (q 2) ^ 2) with hv
    have e₀ : gapOffset (regionCollapse 1 q 0) = (1 - 1 * w) * gapOffset (q 0) := congrFun hg 0
    have e₁ : gapOffset (regionCollapse 1 q 1) = (1 - 1 * w) * gapOffset (q 1) := congrFun hg 1
    have e₂ : gapOffset (regionCollapse 1 q 2) = (1 - 1 * w * v) * gapOffset (q 2) := congrFun hg 2
    rw [one_mul] at e₀ e₁ e₂
    have hS : strandWeight (regionCollapse 1 q) = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      rw [e₀, e₁]
      linarith [hsq (x := gapOffset (q 0)) w₀ w₁, hsq (x := gapOffset (q 1)) w₀ w₁]
    refine ⟨Or.inl hS, ?_⟩
    rcases lt_or_ge (1 / 2) (gapOffset (q 2) ^ 2) with h₂ | h₂
    · refine ⟨Or.inr ?_, hB ?_⟩
      · have hev : ∀ᶠ y : Fin 3 → ℝ in 𝓝 q, regionCollapse 1 y 2 = id y 2 := by
          filter_upwards [(hc 2).continuousAt.eventually_const_lt h₂] with y hy
          have hy' : coreWeight (gapOffset (y 2) ^ 2) = 0 := coreWeight_of_le hy.le
          simp [regionCollapse, coreDisplacement, hy']
        rw [fderiv_apply_eq_of_eventually hF differentiableAt_id hev u, fderiv_id]
        rfl
      · rw [e₂, hv, coreWeight_of_le h₂.le, mul_zero, sub_zero, one_mul]
    · refine ⟨Or.inl ?_, Or.inl (lt_of_le_of_lt h₂ (by norm_num))⟩
      rw [hS, one_mul]
      refine Real.smoothTransition.one_of_one_le ?_
      rw [e₂]
      linarith [hsq (x := gapOffset (q 2)) (mul_nonneg w₀ v₀) (mul_le_one₀ w₁ v₀ v₁)]

/-- Let the point with the offsets `z` be near a strand.  A vector vanishes if the components across
the strand and along it of a frame between the identity and the framing of the links do. -/
theorem eq_zero_of_coreChart {z u : Fin 3 → ℝ} {a b : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb₀ : 0 ≤ b)
    (hb₁ : b ≤ 1)
    (h₀ : a * u 0 + (1 - a) * (fderiv ℝ coreChart z u 2 + (fderiv ℝ coreChart z u 1 +
      upperRise (coreChart z 1) * fderiv ℝ coreChart z u 0) * coreChart z 2) = 0)
    (h₁ : a * u 1 + (1 - a) * (fderiv ℝ coreChart z u 3 + (fderiv ℝ coreChart z u 1 +
      upperRise (coreChart z 1) * fderiv ℝ coreChart z u 0) * coreChart z 3) = 0)
    (h₂ : u 2 = 0 ∨ z 2 ^ 2 < 17 / 32 ∧ b * u 2 + (1 - b) * (fderiv ℝ coreChart z u 4 +
      fderiv ℝ coreChart z u 0 * coreChart z 4) = 0) : u = 0 := by
  have hv : coreChart z ∈ beadSpace := beadChart_mem _
  have hd := fderiv_beadSystem_coreChart z u
  rw [fderiv_beadSystem] at hd
  set c := coreChart z
  set d := fderiv ℝ coreChart z u
  have e₀ := congrFun hd 0
  have e₁ := congrFun hd 1
  have e₂ := congrFun hd 2
  have e₃ := congrFun hd 3
  have e₄ := congrFun hd 4
  simp only [Matrix.cons_val] at e₀ e₁ e₂ e₃ e₄
  have hE₀ := Real.exp_pos (c 0)
  have hE₁ := Real.exp_pos (c 1)
  have hk := beadScale_pos c
  have hU' : 0 ≤ deriv upperRise (c 1) := monotone_upperRise.deriv_nonneg
  have hpos : ∀ {t x : ℝ}, 0 ≤ t → t ≤ 1 → 0 < x → 0 < t * x + (1 - t) := fun {t x} h h' hx => by
    rcases h.eq_or_lt with rfl | h
    · simp
    · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (by linarith)
  -- the height
  obtain ⟨hu, hx⟩ : u 2 = 0 ∧ d 4 + c 4 * d 0 = 0 := by
    rcases h₂ with h₂ | ⟨hz, h₂⟩
    · refine ⟨h₂, mul_left_cancel₀ hE₀.ne' ?_⟩
      rw [h₂, mul_zero] at e₄
      linear_combination e₄
    · rw [deriv_coreHeight hz] at e₄
      have hX : (b * (Real.exp (c 0) / 100) + (1 - b)) * (d 4 + c 4 * d 0) = 0 := by
        linear_combination h₂ + b / 100 * e₄
      have hX' := (mul_eq_zero.1 hX).resolve_left (hpos hb₀ hb₁ (by positivity)).ne'
      exact ⟨by linear_combination Real.exp (c 0) / 100 * hX' - e₄ / 100, hX'⟩
  have h : d = 0 := by
    refine eq_zero_of_tangent hv (α := a * (beadScale c / 100) + (1 - a))
      (β := a * (Real.exp (c 1) * deriv upperRise (c 1) * Real.exp (c 0) / 100))
      (γ := a * (Real.exp (c 1) * Real.exp (c 0) / 100) + (1 - a)) (hpos ha₀ ha₁ (by positivity))
      (by positivity) (hpos ha₀ ha₁ (by positivity)) (by linear_combination e₀ / 2)
      (by linear_combination e₁ / 2) ?_ ?_ hx
    · unfold beadScale at e₂ ⊢
      linear_combination h₀ + a / 100 * e₂
    · unfold beadScale at e₃ ⊢
      linear_combination h₁ + a / 100 * e₃
  simp only [h, Pi.zero_apply, mul_zero, zero_mul, add_zero] at e₂ e₃
  ext i
  fin_cases i
  · show u 0 = 0
    linarith
  · show u 1 = 0
    linarith
  · exact hu

/-- **The maps on the straight path from the identity to the framing of the cut region are
injective** at every point. -/
theorem eq_zero_of_cutFrame_path {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1) {q u : Fin 3 → ℝ}
    (h : ∀ i, (1 - s) * u i + s * cutFrame (cutPosition q) (regionCollapse 1 q)
      (fderiv ℝ cutPosition q u, fderiv ℝ (regionCollapse 1) q u) i = 0) : u = 0 := by
  obtain ⟨hS, hB, hz⟩ := fderiv_regionCollapse q u
  have hS₀ : 0 ≤ strandWeight (regionCollapse 1 q) := Real.smoothTransition.nonneg _
  have hS₁ : strandWeight (regionCollapse 1 q) ≤ 1 := Real.smoothTransition.le_one _
  have hB₀ : 0 ≤ beadWeight (regionCollapse 1 q) := Real.smoothTransition.nonneg _
  have hB₁ : beadWeight (regionCollapse 1 q) ≤ 1 := Real.smoothTransition.le_one _
  have k₀ : (1 - s) * u 0 + s * ((1 - strandWeight (regionCollapse 1 q)) * _ +
    strandWeight (regionCollapse 1 q) * _) = 0 := h 0
  have k₁ : (1 - s) * u 1 + s * ((1 - strandWeight (regionCollapse 1 q)) * _ +
    strandWeight (regionCollapse 1 q) * _) = 0 := h 1
  have k₂ : (1 - s) * u 2 + s * ((1 - strandWeight (regionCollapse 1 q) *
    beadWeight (regionCollapse 1 q)) * _ +
      strandWeight (regionCollapse 1 q) * beadWeight (regionCollapse 1 q) * _) = 0 := h 2
  dsimp only at k₀ k₁ k₂
  set S := strandWeight (regionCollapse 1 q)
  set B := beadWeight (regionCollapse 1 q)
  set F := fderiv ℝ (regionCollapse 1) q u
  have f₀ : (1 - S) * F 0 = (1 - S) * u 0 := by
    rcases hS with hS | hS <;> rw [hS]
    ring
  have f₁ : (1 - S) * F 1 = (1 - S) * u 1 := by
    rcases hS with hS | hS <;> rw [hS]
    ring
  have f₂ : (1 - S * B) * F 2 = (1 - S * B) * u 2 := by
    rcases hB with hB | hB <;> rw [hB]
    ring
  rcases lt_or_ge (gapVector q 0 ^ 2 + gapVector q 1 ^ 2) (5 / 8) with hq | hq
  · obtain ⟨p₀, p₁, p₃, p₄, p₆⟩ := fderiv_offsetPosition hq u
    rw [← fderiv_cutPosition] at p₀ p₁ p₃ p₄ p₆
    have hy : cutPosition q = _ := offsetPosition_of_le hq.le
    rw [hy] at k₀ k₁ k₂
    simp only [Matrix.cons_val] at k₀ k₁ k₂
    rw [p₀, p₁, p₃] at k₀
    rw [p₀, p₁, p₄] at k₁
    rw [p₀] at k₂
    have hSB : 0 ≤ S * B := mul_nonneg hS₀ hB₀
    have hSB' : S * B ≤ 1 := mul_le_one₀ hS₁ hB₀ hB₁
    refine eq_zero_of_coreChart (z := gapVector q) (a := 1 - s * S) (b := 1 - s * (S * B))
      (sub_nonneg.2 (mul_le_one₀ h₁ hS₀ hS₁)) (sub_le_self 1 (mul_nonneg h₀ hS₀))
      (sub_nonneg.2 (mul_le_one₀ h₁ hSB hSB')) (sub_le_self 1 (mul_nonneg h₀ hSB))
      (by linear_combination k₀ - s * f₀) (by linear_combination k₁ - s * f₁) ?_
    rcases hz with hz | hz
    · rw [p₆ hz, heightWeight_eq_one hz.le] at k₂
      exact Or.inr ⟨hz, by linear_combination k₂ - s * f₂⟩
    · rw [hz] at k₂ f₂
      exact Or.inl (by linear_combination k₂ - s * f₂)
  · have hS0 : S = 0 := by
      refine Real.smoothTransition.zero_of_nonpos ?_
      rw [regionCollapse_of_le (show 1 / 2 ≤ gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2 from
        le_trans (by norm_num) hq)]
      change 5 / 8 ≤ gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2 at hq
      linarith
    rw [hS0] at k₀ k₁ k₂ f₀ f₁ f₂
    ext i
    fin_cases i
    · show u 0 = 0
      linear_combination k₀ - s * f₀
    · show u 1 = 0
      linear_combination k₁ - s * f₁
    · show u 2 = 0
      linear_combination k₂ - s * f₂

/-- The framing of the cut region is injective: at every point it vanishes at the vector of no
motion alone. -/
theorem eq_zero_of_cutFrame {q u : Fin 3 → ℝ} (h : cutFrame (cutPosition q) (regionCollapse 1 q)
    (fderiv ℝ cutPosition q u, fderiv ℝ (regionCollapse 1) q u) = 0) : u = 0 :=
  eq_zero_of_cutFrame_path zero_le_one le_rfl fun i => by rw [h]; simp

end Supplements
