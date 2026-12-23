import Canon.Geometry.Manifold.Instances.Grassmannian.StableTopology.RealInfinityVectorSpace

/-!
# The supremum norm of `ℝ^∞`

The largest absolute value of a coordinate is a continuous function on `ℝ^∞`, so that the vectors
can be moved into the unit ball continuously.

## Main definitions

* `RealInfinity.supNorm`: the supremum norm.
* `RealInfinity.clamp`: the map to the unit ball that shortens the vectors outside it.
-/

noncomputable section

namespace RealInfinity

open scoped RealInfinity

/-- The supremum norm of `ℝ^∞`. -/
def supNorm (x : RealInfinity) : ℝ := ⨆ i, |x i|

theorem exists_abs_le (x : RealInfinity) : ∃ i, ∀ j, |x j| ≤ |x i| := by
  obtain ⟨k, hk⟩ := exists_mem_stage x
  obtain ⟨i, -, hi⟩ := (Finset.range (k + 1)).exists_max_image (fun i => |x i|) ⟨0, by simp⟩
  refine ⟨i, fun j => ?_⟩
  by_cases hj : j < k + 1
  · exact hi j (Finset.mem_range.2 hj)
  · rw [hk j (by omega), abs_zero]
    exact abs_nonneg _

/-- The norm is attained. -/
theorem exists_abs_eq_supNorm (x : RealInfinity) : ∃ i, |x i| = supNorm x := by
  obtain ⟨i, hi⟩ := exists_abs_le x
  exact ⟨i, le_antisymm (le_ciSup (f := fun i => |x i|) ⟨|x i|, by rintro _ ⟨j, rfl⟩; exact hi j⟩ i)
    (ciSup_le hi)⟩

theorem abs_le_supNorm (x : RealInfinity) (i : ℕ) : |x i| ≤ supNorm x := by
  obtain ⟨k, hk⟩ := exists_abs_le x
  exact le_ciSup (f := fun i => |x i|) ⟨|x k|, by rintro _ ⟨j, rfl⟩; exact hk j⟩ i

theorem supNorm_le_iff {x : RealInfinity} {r : ℝ} : supNorm x ≤ r ↔ ∀ i, |x i| ≤ r :=
  ⟨fun h i => (abs_le_supNorm x i).trans h, ciSup_le⟩

theorem supNorm_nonneg (x : RealInfinity) : 0 ≤ supNorm x :=
  (abs_nonneg (x 0)).trans (abs_le_supNorm x 0)

theorem supNorm_smul (c : ℝ) (x : RealInfinity) : supNorm (c • x) = |c| * supNorm x := by
  simp only [supNorm, smul_apply', abs_mul]
  exact (Real.mul_iSup_of_nonneg (abs_nonneg c) _).symm

theorem supNorm_zero : supNorm 0 = 0 := by simpa using supNorm_smul 0 0

theorem supNorm_ne_zero {x : RealInfinity} (h : x ≠ 0) : supNorm x ≠ 0 := fun h' =>
  h (ext' fun i => abs_eq_zero.1 (le_antisymm (h' ▸ abs_le_supNorm x i) (abs_nonneg _)))

@[fun_prop]
theorem continuous_supNorm : Continuous supNorm := by
  refine continuous_of_forall_stage fun k => ?_
  let _ := stageTopology k
  have h : Continuous fun x : stage k => ‖fun i : Fin k => x.1 i‖ :=
    (continuous_pi fun i : Fin k => continuous_stage_apply k i.1).norm
  refine h.congr fun x => le_antisymm ((pi_norm_le_iff_of_nonneg (supNorm_nonneg _)).2 fun i =>
    abs_le_supNorm x.1 i) (supNorm_le_iff.2 fun i => ?_)
  by_cases hi : i < k
  · exact norm_le_pi_norm (fun i : Fin k => x.1 i) ⟨i, hi⟩
  · rw [x.2 i (by omega), abs_zero]
    exact norm_nonneg _

/-- The map to the unit ball that shortens the vectors outside it. -/
def clamp (x : RealInfinity) : RealInfinity := (max 1 (supNorm x))⁻¹ • x

theorem supNorm_clamp (x : RealInfinity) : supNorm (clamp x) = min 1 (supNorm x) := by
  have h : 0 < max 1 (supNorm x) := one_pos.trans_le (le_max_left _ _)
  rw [clamp, supNorm_smul, abs_of_pos (inv_pos.2 h)]
  rcases le_total 1 (supNorm x) with h' | h'
  · rw [max_eq_right h', min_eq_left h', inv_mul_cancel₀ (by linarith)]
  · rw [max_eq_left h', min_eq_right h', inv_one, one_mul]

theorem clamp_of_le {x : RealInfinity} (h : supNorm x ≤ 1) : clamp x = x := by
  rw [clamp, max_eq_left h, inv_one, one_smul]

@[fun_prop]
theorem continuous_clamp : Continuous clamp :=
  Continuous.smul ((continuous_const.max continuous_supNorm).inv₀ fun _ =>
    (one_pos.trans_le (le_max_left _ _)).ne') continuous_id

end RealInfinity
