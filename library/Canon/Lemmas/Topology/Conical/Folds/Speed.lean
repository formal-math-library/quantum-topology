import Canon.Lemmas.Topology.Conical.Folds.Polar

/-!
# The labels and the speeds of the rays

The speed of a ray of an open mapping cylinder at a wall is one if its label is small or lies over a
flat side, and over the other sides the speed times the label stays below one.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Topology.Fold

variable {E : Type} [NormedAddCommGroup E] {s Q : Set ℤˣ} {ε : ℤˣ} {l x δ η ρ : ℝ} {u : E}

theorem contDiff_ramp : ContDiff ℝ ∞ ramp :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem ramp_eq_zero (h : x ≤ 1 / 2) : ramp x = 0 := by
  rw [ramp, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem ramp_eq_self (h : 1 ≤ x) : ramp x = x := by
  rw [ramp, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- Only the side of the label counts. -/
theorem speed_eq_of_nonneg (h : 0 ≤ (ε : ℤ) * l) :
    speed Q l = (√(1 + Q.indicator (fun ε => ramp ((ε : ℤ) * l) ^ 2) ε))⁻¹ := by
  rw [speed, Fintype.sum_eq_single ε fun ε' hε' => ?_]
  obtain rfl : ε' = -ε := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl <;>
      simp_all
  have : -((ε : ℤ) * l) ≤ 1 / 2 := by linarith
  simp [indicator, ramp_eq_zero this]

/-- Every number lies on a side. -/
theorem exists_nonneg (l : ℝ) : ∃ ε : ℤˣ, 0 ≤ (ε : ℤ) * l := by
  rcases le_total 0 l with h | h
  · exact ⟨1, by simpa⟩
  · exact ⟨-1, by simpa⟩

/-- A number lies on one side at most, if it is not zero. -/
theorem eq_of_pos {ε' : ℤˣ} (h : 0 < (ε : ℤ) * l) (h' : 0 < (ε' : ℤ) * l) : ε = ε' := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl <;>
    simp_all <;> linarith

theorem abs_eq_of_nonneg (h : 0 ≤ (ε : ℤ) * l) : |l| = (ε : ℤ) * l := by
  rw [← abs_of_nonneg h, abs_mul]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

theorem contDiff_speed (Q : Set ℤˣ) : ContDiff ℝ ∞ (speed Q) := by
  classical
  have h (l : ℝ) : 0 < 1 + ∑ ε : ℤˣ, Q.indicator (fun ε => ramp ((ε : ℤ) * l) ^ 2) ε := by
    have : 0 ≤ ∑ ε : ℤˣ, Q.indicator (fun ε => ramp ((ε : ℤ) * l) ^ 2) ε :=
      Finset.sum_nonneg fun ε _ => indicator_nonneg (fun _ _ => sq_nonneg _) ε
    positivity
  have hc : ContDiff ℝ ∞ fun l : ℝ =>
      1 + ∑ ε : ℤˣ, Q.indicator (fun ε => ramp ((ε : ℤ) * l) ^ 2) ε := by
    refine contDiff_const.add (ContDiff.sum fun ε _ => ?_)
    by_cases hε : ε ∈ Q
    · simp only [indicator_of_mem hε]
      exact (contDiff_ramp.comp (contDiff_const.mul contDiff_id)).pow 2
    · simpa only [indicator_of_notMem hε] using contDiff_const
  exact (hc.sqrt fun l => (h l).ne').inv fun l => (Real.sqrt_pos.2 (h l)).ne'

theorem speed_pos (Q : Set ℤˣ) (l : ℝ) : 0 < speed Q l := by
  obtain ⟨ε, hε⟩ := exists_nonneg l
  have : 0 ≤ Q.indicator (fun ε => ramp ((ε : ℤ) * l) ^ 2) ε :=
    indicator_nonneg (fun _ _ => sq_nonneg _) ε
  rw [speed_eq_of_nonneg hε]
  positivity

theorem speed_le_one (Q : Set ℤˣ) (l : ℝ) : speed Q l ≤ 1 := by
  obtain ⟨ε, hε⟩ := exists_nonneg l
  have : 0 ≤ Q.indicator (fun ε => ramp ((ε : ℤ) * l) ^ 2) ε :=
    indicator_nonneg (fun _ _ => sq_nonneg _) ε
  rw [speed_eq_of_nonneg hε]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith))

/-- Rays with small labels, and those over flat sides, have the speed one. -/
theorem speed_eq_one (h : ∀ ε ∈ Q, (ε : ℤ) * l ≤ 1 / 2) : speed Q l = 1 := by
  obtain ⟨ε, hε⟩ := exists_nonneg l
  rw [speed_eq_of_nonneg hε, indicator]
  split_ifs with hQ
  · simp [ramp_eq_zero (h ε hQ)]
  · simp

/-- The speed of the rays with large labels over a side that is not flat. -/
theorem speed_eq (hε : ε ∈ Q) (h : 1 ≤ (ε : ℤ) * l) : speed Q l = (√(1 + l ^ 2))⁻¹ := by
  have h0 : 0 ≤ (ε : ℤ) * l := zero_le_one.trans h
  rw [speed_eq_of_nonneg h0, indicator_of_mem hε, ramp_eq_self h, ← abs_eq_of_nonneg h0, sq_abs]

/-- The label times the speed stays below one over the sides that are not flat. -/
theorem abs_mul_speed_lt_one (hε : ε ∈ Q) (h : 0 < (ε : ℤ) * l) : |l| * speed Q l < 1 := by
  rcases lt_or_ge ((ε : ℤ) * l) 1 with h1 | h1
  · rw [← abs_eq_of_nonneg h.le] at h1
    exact (mul_le_of_le_one_right (abs_nonneg l) (speed_le_one Q l)).trans_lt h1
  · rw [speed_eq hε h1, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)

/-- The points of the rays lie in the region where the polar heights are inverted. -/
theorem mem_region (hl : l ∈ labels s Q δ) (hu : ‖u‖ < η) (hρ : 0 < ρ) (hρη : ρ < η) :
    (u, l * (ρ * speed Q l), ρ * speed Q l) ∈ region E s Q η δ := by
  have hs := speed_pos Q l
  have ht : 0 < ρ * speed Q l := by positivity
  refine ⟨hu, ht.le, (mul_le_of_le_one_right hρ.le (speed_le_one Q l)).trans_lt hρη, fun _ => ht,
    fun ε hε => ?_⟩
  have hεl : 0 < (ε : ℤ) * l := by
    rw [← mul_assoc] at hε
    exact (mul_pos_iff_of_pos_right ht).1 hε
  obtain ⟨h₁, h₂⟩ := hl ε hεl
  refine ⟨h₁, fun hQ => ?_, fun hQ => ?_⟩
  · rw [abs_mul, abs_of_pos ht]
    nlinarith [abs_mul_speed_lt_one hQ hεl]
  · rw [abs_mul, abs_of_pos ht]
    exact mul_lt_mul_of_pos_right (h₂ hQ) ht

variable {n : ℕ}

/-- The inverse of the coordinates in the ball and the interval. -/
def unstretch (η : ℝ) (x : EuclideanSpace ℝ (Fin n) × ℝ) : EuclideanSpace ℝ (Fin n) × ℝ :=
  ((OpenPartialHomeomorph.univBall 0 η).symm x.1, Real.log (x.2 / (η - x.2)))

theorem contDiff_stretch (η : ℝ) : ContDiff ℝ ∞ (stretch (n := n) η) := by
  refine (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_fst).prodMk (contDiff_const.mul ?_)
  exact contDiff_snd.exp.div (contDiff_const.add contDiff_snd.exp) fun w => by positivity

theorem stretch_mem (hη : 0 < η) (w : EuclideanSpace ℝ (Fin n) × ℝ) :
    ‖(stretch η w).1‖ < η ∧ 0 < (stretch η w).2 ∧ (stretch η w).2 < η := by
  have h : (stretch η w).1 ∈ Metric.ball 0 η := by
    rw [← OpenPartialHomeomorph.univBall_target (0 : EuclideanSpace ℝ (Fin n)) hη]
    exact (OpenPartialHomeomorph.univBall 0 η).map_source (by simp)
  refine ⟨mem_ball_zero_iff.1 h, by simp only [stretch]; positivity, ?_⟩
  exact mul_lt_of_lt_one_right hη ((div_lt_one (by positivity)).2 (by linarith))

theorem unstretch_stretch (hη : 0 < η) (w : EuclideanSpace ℝ (Fin n) × ℝ) :
    unstretch η (stretch η w) = w := by
  refine Prod.ext ((OpenPartialHomeomorph.univBall 0 η).left_inv (by simp)) ?_
  have h : η * (Real.exp w.2 / (1 + Real.exp w.2)) / (η - η * (Real.exp w.2 / (1 + Real.exp w.2))) =
      Real.exp w.2 := by
    have := (Real.exp_pos w.2).ne'
    field_simp
    ring
  simp only [unstretch, stretch, h, Real.log_exp]

theorem stretch_unstretch {x : EuclideanSpace ℝ (Fin n) × ℝ} (h₁ : ‖x.1‖ < η) (h₂ : 0 < x.2)
    (h₃ : x.2 < η) : stretch η (unstretch η x) = x := by
  refine Prod.ext ((OpenPartialHomeomorph.univBall 0 η).right_inv ?_) ?_
  · rw [OpenPartialHomeomorph.univBall_target _ (h₂.trans h₃)]
    exact mem_ball_zero_iff.2 h₁
  · have h : 0 < η - x.2 := sub_pos.2 h₃
    simp only [unstretch, stretch, Real.exp_log (div_pos h₂ h)]
    field_simp
    ring

theorem contDiffOn_unstretch : ContDiffOn ℝ ∞ (unstretch (n := n) η)
    {x | ‖x.1‖ < η ∧ 0 < x.2 ∧ x.2 < η} := by
  refine ContDiffOn.prodMk ?_ ?_
  · exact OpenPartialHomeomorph.contDiffOn_univBall_symm.comp contDiffOn_fst fun x hx =>
      mem_ball_zero_iff.2 hx.1
  · refine (contDiffOn_snd.div (contDiffOn_const.sub contDiffOn_snd) fun x hx => ?_).log
      fun x hx => ?_
    · exact (sub_pos.2 hx.2.2).ne'
    · exact (div_pos hx.2.1 (sub_pos.2 hx.2.2)).ne'

end Topology.Fold

end
