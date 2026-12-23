import Canon.Lemmas.Port.Notions.Manifold.SolidTorus
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.UnitInterval

/-!
# The disc as a square, radially

Radial rescaling makes the closed disc a square, so that the sides correspond to the quarters of
the circle.

## Main results

* `Port.exists_homeomorph_square`
-/

noncomputable section

open Set Metric Topology
open scoped unitInterval

namespace Port

/-- The disc is a square, the circle going to the four sides, each quarter to the side it
faces. -/
theorem exists_homeomorph_square :
    ∃ D : ClosedDisc ≃ₜ I × I,
      (∀ w : ClosedDisc, ‖(w : ℂ)‖ = 1 ↔
        ((D w).1 = 0 ∨ (D w).1 = 1) ∨ ((D w).2 = 0 ∨ (D w).2 = 1)) ∧
      (∀ w : ClosedDisc, (D w).2 = 1 → |(w : ℂ).re| ≤ (w : ℂ).im) ∧
      (∀ w : ClosedDisc, (D w).2 = 0 → (w : ℂ).im < 0) ∧
      ∀ w : ClosedDisc, (D w).1 = 0 ∨ (D w).1 = 1 → |(w : ℂ).im| ≤ |(w : ℂ).re| := by
  let L : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  let s : Set ℂ := closedBall 0 1
  let t : Set ℂ := L ⁻¹' closedBall 0 1
  have hsc : Convex ℝ s := convex_closedBall 0 1
  have hs₀ : s ∈ 𝓝 0 := closedBall_mem_nhds _ one_pos
  have hsb : Bornology.IsVonNBounded ℝ s :=
    NormedSpace.isVonNBounded_of_isBounded ℝ isBounded_closedBall
  have htc : Convex ℝ t := (convex_closedBall (0 : ℝ × ℝ) 1).linear_preimage L.toLinearMap
  have ht₀ : t ∈ 𝓝 0 :=
    L.continuous.continuousAt.preimage_mem_nhds (by simpa using closedBall_mem_nhds _ one_pos)
  have htk : IsCompact t := L.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _)
  have htb : Bornology.IsVonNBounded ℝ t :=
    NormedSpace.isVonNBounded_of_isBounded ℝ htk.isBounded
  let e := gaugeRescaleHomeomorph s t hsc hs₀ hsb htc ht₀ htb
  have hcl : e '' s = t := by
    have := image_gaugeRescaleHomeomorph_closure hsc hs₀ hsb htc ht₀ htb
    rwa [isClosed_closedBall.closure_eq, htk.isClosed.closure_eq] at this
  have hti : interior t = L ⁻¹' ball 0 1 := by
    rw [show t = L.toHomeomorph ⁻¹' closedBall 0 1 from rfl, ← L.toHomeomorph.preimage_interior,
      interior_closedBall _ one_ne_zero]
    rfl
  have hint : ∀ w : ℂ, ‖L (e w)‖ < 1 ↔ ‖w‖ < 1 := fun w => by
    rw [← mem_ball_zero_iff, ← mem_ball_zero_iff, ← interior_closedBall (0 : ℂ) one_ne_zero,
      ← mem_preimage (f := L), ← hti, ← image_gaugeRescaleHomeomorph_interior hsc hs₀ hsb htc ht₀
        htb, e.injective.mem_set_image]
  let A : t ≃ₜ I × I :=
    { toFun := fun v => (⟨(1 + (L v).1) / 2, by
          have h := (norm_fst_le (L v)).trans (mem_closedBall_zero_iff.1 v.2)
          rw [Real.norm_eq_abs, abs_le] at h
          constructor <;> linarith⟩,
        ⟨(1 + (L v).2) / 2, by
          have h := (norm_snd_le (L v)).trans (mem_closedBall_zero_iff.1 v.2)
          rw [Real.norm_eq_abs, abs_le] at h
          constructor <;> linarith⟩)
      invFun := fun q => ⟨L.symm (2 * (q.1 : ℝ) - 1, 2 * (q.2 : ℝ) - 1), by
        rw [mem_preimage, L.apply_symm_apply, mem_closedBall_zero_iff, Prod.norm_def]
        simp only [Real.norm_eq_abs, max_le_iff, abs_le]
        exact ⟨⟨by linarith [q.1.2.1], by linarith [q.1.2.2]⟩, by linarith [q.2.2.1],
          by linarith [q.2.2.2]⟩⟩
      left_inv := fun v => Subtype.ext (L.injective (by
        rw [L.apply_symm_apply]
        refine Prod.ext ?_ ?_ <;> simp only <;> ring))
      right_inv := fun q => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
          simp only [L.apply_symm_apply] <;> ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let D : ClosedDisc ≃ₜ I × I := ((e.image s).trans (Homeomorph.setCongr hcl)).trans A
  have hD : ∀ w, ((D w).1 : ℝ) = (1 + (L (e w)).1) / 2 ∧
      ((D w).2 : ℝ) = (1 + (L (e w)).2) / 2 := fun w => ⟨rfl, rfl⟩
  have hrad : ∀ w : ClosedDisc, ∃ c : ℝ, 0 ≤ c ∧
      ((D w).1 : ℝ) = (1 + c * (w : ℂ).re) / 2 ∧ ((D w).2 : ℝ) = (1 + c * (w : ℂ).im) / 2 ∧
      |c * (w : ℂ).re| ≤ 1 ∧ |c * (w : ℂ).im| ≤ 1 := fun w => by
    set c := gauge s (w : ℂ) / gauge t (w : ℂ)
    have he : L (e w) = (c * (w : ℂ).re, c * (w : ℂ).im) := by
      show L (c • (w : ℂ)) = _
      rw [map_smul]
      rfl
    have hle := mem_closedBall_zero_iff.1 (hcl.subset ⟨w, w.2, rfl⟩ : e w ∈ t)
    rw [he, Prod.norm_def, max_le_iff] at hle
    obtain ⟨h₁, h₂⟩ := hD w
    rw [he] at h₁ h₂
    exact ⟨c, div_nonneg (gauge_nonneg _) (gauge_nonneg _), h₁, h₂, hle⟩
  refine ⟨D, fun w => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have hle : ‖(L (e w) : ℝ × ℝ)‖ ≤ 1 :=
      mem_closedBall_zero_iff.1 (hcl.subset ⟨w, w.2, rfl⟩ : e w ∈ t)
    have h1 : ‖(w : ℂ)‖ = 1 ↔ ‖L (e w)‖ = 1 := by
      have h := mem_closedBall_zero_iff.1 w.2
      constructor <;> intro h'
      · exact le_antisymm hle (not_lt.1 fun h'' => ((hint w).1 h'').ne h')
      · exact le_antisymm h (not_lt.1 fun h'' => ((hint w).2 h'').ne h')
    rw [h1]
    obtain ⟨h₁, h₂⟩ := hD w
    simp only [← Icc.coe_eq_zero, ← Icc.coe_eq_one, h₁, h₂]
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hle ⊢
    obtain ⟨ha, hb⟩ := max_le_iff.1 hle
    rw [abs_le] at ha hb
    rcases max_choice |(L (e w)).1| |(L (e w)).2| with h | h <;> constructor <;> intro hh
    · rcases abs_cases (L (e w)).1 with hc | hc
      · exact .inl (.inr (by linarith))
      · exact .inl (.inl (by linarith))
    · refine le_antisymm (max_le (abs_le.2 ha) (abs_le.2 hb)) ?_
      rcases hh with (hh | hh) | (hh | hh)
      · exact le_max_of_le_left (le_abs.2 (.inr (by linarith)))
      · exact le_max_of_le_left (le_abs.2 (.inl (by linarith)))
      · exact le_max_of_le_right (le_abs.2 (.inr (by linarith)))
      · exact le_max_of_le_right (le_abs.2 (.inl (by linarith)))
    · rcases abs_cases (L (e w)).2 with hc | hc
      · exact .inr (.inr (by linarith))
      · exact .inr (.inl (by linarith))
    · refine le_antisymm (max_le (abs_le.2 ha) (abs_le.2 hb)) ?_
      rcases hh with (hh | hh) | (hh | hh)
      · exact le_max_of_le_left (le_abs.2 (.inr (by linarith)))
      · exact le_max_of_le_left (le_abs.2 (.inl (by linarith)))
      · exact le_max_of_le_right (le_abs.2 (.inr (by linarith)))
      · exact le_max_of_le_right (le_abs.2 (.inl (by linarith)))
  · obtain ⟨c, hc, -, h₂, hre, -⟩ := hrad w
    rw [hw, Icc.coe_one] at h₂
    have him : c * (w : ℂ).im = 1 := by linarith
    rw [abs_mul, abs_of_nonneg hc] at hre
    exact le_of_mul_le_mul_left (hre.trans him.ge) (hc.lt_of_ne fun h0 => by simp [← h0] at him)
  · obtain ⟨c, hc, -, h₂, -⟩ := hrad w
    rw [hw, Icc.coe_zero] at h₂
    refine not_le.1 fun h => ?_
    nlinarith [mul_nonneg hc h]
  · obtain ⟨c, hc, h₁, -, -, him⟩ := hrad w
    have hre : |c * (w : ℂ).re| = 1 := by
      rcases hw with hw | hw <;> rw [hw] at h₁ <;> simp only [Icc.coe_zero, Icc.coe_one] at h₁
      · rw [show c * (w : ℂ).re = -1 by linarith]; norm_num
      · rw [show c * (w : ℂ).re = 1 by linarith]; norm_num
    rw [abs_mul, abs_of_nonneg hc] at hre him
    exact le_of_mul_le_mul_left (him.trans hre.ge) (hc.lt_of_ne fun h0 => by simp [← h0] at hre)

end Port

end
