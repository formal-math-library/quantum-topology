/-
Homeomorphisms with bounded support preserve orientation.
-/
import Canon.Lemmas.Topology.OrientationPreserving

/-!
# Homeomorphisms with bounded support

A homeomorphism of a finite-dimensional space that rests outside a ball preserves orientation: its
support shrinks to the origin.

## Main result

* `isOrientationPreservingAt_of_eq_off_ball`
-/

open Filter Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A homeomorphism that rests outside a ball preserves orientation. -/
theorem isOrientationPreservingAt_of_eq_off_ball (T : E ≃ₜ E) {r : ℝ}
    (hT : ∀ y, r ≤ ‖y‖ → T y = y) (x : E) : IsOrientationPreservingAt T x := by
  let d : E → E := fun y => T y - y
  have hd : Continuous d := T.continuous.sub continuous_id
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn hd.continuousOn
  have hbound : ∀ y, ‖d y‖ ≤ max C 0 := fun y => by
    rcases le_total ‖y‖ r with h | h
    · exact (hC y (mem_closedBall_zero_iff.2 h)).trans (le_max_left _ _)
    · simp [d, hT y h]
  -- the support of the member at time `t` is `t` times as large
  let F : ℝ × E → E := fun p => p.2 + p.1 • d (p.1⁻¹ • p.2)
  have hF0 : ∀ y, F (0, y) = y := fun y => by simp [F]
  have hFt : ∀ {t : ℝ}, t ≠ 0 → ∀ y, F (t, y) = t • T (t⁻¹ • y) := fun {t} ht y => by
    simp only [F, d, smul_sub]
    rw [smul_smul, mul_inv_cancel₀ ht, one_smul]
    abel
  have hinj : ∀ t, Function.Injective fun y => F (t, y) := fun t => by
    rcases eq_or_ne t 0 with rfl | ht
    · exact fun a b h => by simpa only [hF0] using h
    · simp only [hFt ht]
      exact (smul_right_injective E ht).comp
        (T.injective.comp (smul_right_injective E (inv_ne_zero ht)))
  have hF : Continuous F := by
    refine continuous_snd.add (continuous_iff_continuousAt.2 ?_)
    rintro ⟨t, y⟩
    rcases eq_or_ne t 0 with rfl | ht
    · show Tendsto (fun p : ℝ × E => p.1 • d (p.1⁻¹ • p.2)) (𝓝 (0, y))
        (𝓝 ((0 : ℝ) • d ((0 : ℝ)⁻¹ • y)))
      rw [zero_smul]
      exact Filter.Tendsto.zero_smul_isBoundedUnder_le (continuous_fst.tendsto' _ _ rfl)
        (isBoundedUnder_of ⟨max C 0, fun p => hbound _⟩)
    · exact continuousAt_fst.smul (hd.continuousAt.comp
        (((continuousAt_inv₀ ht).comp continuousAt_fst).smul continuousAt_snd))
  refine isOrientationPreservingAt_of_homotopy T.continuous.continuousAt one_pos
    (fun s y => F (1 - s, y) - F (1 - s, x)) ?_ ?_ ?_ ?_
  · exact ((hF.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)).sub
      (hF.comp ((continuous_const.sub continuous_fst).prodMk continuous_const))).continuousOn
  · intro y _
    simp [hFt one_ne_zero]
  · intro y _
    simp [hF0]
  · intro s _ y hy
    exact sub_ne_zero.2 ((hinj (1 - s)).ne hy.2)
