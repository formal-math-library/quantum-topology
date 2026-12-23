import Canon.Other.Proofs.Braid.PuncturedDisc

/-!
# The Alexander isotopy of a homeomorphism of the disc

A homeomorphism of the disc fixing the boundary extends by the identity to the plane; shrinking
this extension towards the centre is an isotopy to the identity, which moves the punctures.
-/

noncomputable section

open scoped unitInterval

namespace Canon.PuncturedDisc

variable {n : ℕ}

/-- The retraction of the plane on the closed disc along radii. -/
def retract (z : ℂ) : ClosedDisc :=
  ⟨(max 1 ‖z‖)⁻¹ • z, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_le_one₀ (by positivity)]
    exact le_max_right _ _⟩

theorem continuous_retract : Continuous retract :=
  Continuous.subtype_mk (((continuous_const.max continuous_norm).inv₀ fun _ =>
    (lt_max_of_lt_left one_pos).ne').smul continuous_id) _

/-- The displacement of a homeomorphism of the disc, extended to the plane. -/
def displacement (h : homeoGroup n) (z : ℂ) : ℂ := h.1 (retract z) - retract z

theorem displacement_of_one_le (h : homeoGroup n) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    displacement h z = 0 := by
  rw [displacement, h.2.1 _ ?_, sub_self]
  rw [show (retract z : ℂ) = (max 1 ‖z‖)⁻¹ • z from rfl, norm_smul, max_eq_right hz, norm_inv,
    norm_norm, inv_mul_cancel₀ (by linarith)]

theorem retract_coe (x : ClosedDisc) : retract x = x :=
  Subtype.ext (by simp [retract, max_eq_left (mem_closedBall_zero_iff.1 x.2)])

theorem injective_add_displacement (h : homeoGroup n) :
    Function.Injective fun z : ℂ => z + displacement h z := by
  have inside : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ hz : z ∈ Metric.closedBall (0 : ℂ) 1,
      z + displacement h z = (h.1 ⟨z, hz⟩ : ℂ) := fun z _ hz => by
    simp [displacement, retract_coe ⟨z, hz⟩]
  intro z w e
  simp only at e
  by_cases hz : ‖z‖ ≤ 1 <;> by_cases hw : ‖w‖ ≤ 1
  · rw [inside z hz (mem_closedBall_zero_iff.2 hz), inside w hw (mem_closedBall_zero_iff.2 hw)] at e
    exact congrArg Subtype.val (h.1.injective (Subtype.ext e))
  · rw [inside z hz (mem_closedBall_zero_iff.2 hz), displacement_of_one_le h (by linarith),
      add_zero] at e
    exact absurd (e ▸ mem_closedBall_zero_iff.1 (h.1 ⟨z, _⟩).2) hw
  · rw [inside w hw (mem_closedBall_zero_iff.2 hw), displacement_of_one_le h (by linarith),
      add_zero] at e
    exact absurd (e ▸ mem_closedBall_zero_iff.1 (h.1 ⟨w, _⟩).2) hz
  · rwa [displacement_of_one_le h (by linarith), displacement_of_one_le h (by linarith),
      add_zero, add_zero] at e

/-- The Alexander isotopy at time `s`, on the plane. -/
def alexander (h : homeoGroup n) (p : I × ℂ) : ℂ :=
  p.2 + (p.1 : ℝ) • displacement h ((p.1 : ℝ)⁻¹ • p.2)

theorem alexander_eq_self (h : homeoGroup n) (s : I) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    alexander h (s, z) = z := by
  rcases eq_or_ne (s : ℝ) 0 with h0 | h0
  · simp [alexander, h0]
  · have hs : (0 : ℝ) < s := lt_of_le_of_ne s.2.1 (Ne.symm h0)
    rw [alexander, displacement_of_one_le h ?_, smul_zero, add_zero]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le]
    exact one_le_mul_of_one_le_of_one_le ((one_le_inv₀ hs).2 s.2.2) hz

theorem injective_alexander (h : homeoGroup n) (s : I) :
    Function.Injective fun z => alexander h (s, z) := by
  intro z w e
  rcases eq_or_ne (s : ℝ) 0 with h0 | h0
  · simpa [alexander, h0] using e
  · have : ∀ x : ℂ, alexander h (s, x) =
        (s : ℝ) • ((s : ℝ)⁻¹ • x + displacement h ((s : ℝ)⁻¹ • x)) := fun x => by
      rw [alexander, smul_add, smul_inv_smul₀ h0]
    simp only [this] at e
    exact smul_right_injective ℂ (inv_ne_zero h0)
      (injective_add_displacement h (smul_right_injective ℂ h0 e))

theorem continuous_alexander (h : homeoGroup n) : Continuous (alexander h) := by
  have hd : Continuous (displacement h) := by
    unfold displacement
    exact (continuous_subtype_val.comp (h.1.continuous.comp continuous_retract)).sub
      (continuous_subtype_val.comp continuous_retract)
  refine continuous_snd.add (continuous_iff_continuousAt.2 fun p => ?_)
  rcases eq_or_ne (p.1 : ℝ) 0 with h0 | h0
  · have hb : ∀ z, ‖displacement h z‖ ≤ 2 := fun z => by
      refine (norm_sub_le _ _).trans ?_
      linarith [mem_closedBall_zero_iff.1 (h.1 (retract z)).2,
        mem_closedBall_zero_iff.1 (retract z).2]
    rw [ContinuousAt, h0, zero_smul]
    refine squeeze_zero_norm (a := fun q : I × ℂ => (q.1 : ℝ) * 2) (fun q => ?_) ?_
    · rw [norm_smul, Real.norm_of_nonneg q.1.2.1]
      exact mul_le_mul_of_nonneg_left (hb _) q.1.2.1
    · exact Continuous.tendsto' (by fun_prop) p 0 (by simp [h0])
  · have h1 : ContinuousAt (fun q : I × ℂ => (q.1 : ℝ)) p := by fun_prop
    exact h1.smul (hd.continuousAt.comp ((h1.inv₀ h0).smul continuous_snd.continuousAt))

theorem alexander_one (h : homeoGroup n) (x : ClosedDisc) : alexander h (1, x) = h.1 x := by
  simp [alexander, displacement, retract_coe]

end Canon.PuncturedDisc
