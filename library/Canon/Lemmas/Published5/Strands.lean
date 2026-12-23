/-
Strands over the unit disc of the plane.
-/
import Canon.Diagram.Projection

/-!
# Strands over the unit disc

Curves in `ℝ³` over the closed unit disc of the plane, as examples of the strands of a tangle.  The
third coordinate is the height, and the parameter runs from `0` to `1`.

* `Published5.chord h`: a straight line over the first coordinate axis, at the height `h`.
* `Published5.arch f`: a line over a parabola, which crosses the chord twice, with the height `f`.
* `Published5.loop f`: a line with one crossing with itself, with the height `f`.
* `Published5.ring`: a closed curve over a circle.
-/

namespace Published5

open Metric Set Diagram

/-- The straight strand over the first coordinate axis, at the height `h`. -/
noncomputable def chord (h t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[2 * t - 1, 0, h]

/-- The strand over the parabola `y = 5 x² / 4 - 1 / 5`, with the height `f`.  It crosses the first
coordinate axis at the parameters `1 / 4` and `3 / 4`. -/
noncomputable def arch (f : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[4 * (2 * t - 1) / 5, (4 * (2 * t - 1) ^ 2 - 1) / 5, f t]

/-- The strand over a nodal cubic curve, with the height `f`.  It passes the node `(1 / 2, 0)` at
the parameters `1 / 4` and `3 / 4`. -/
noncomputable def loop (f : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * ((2 * t - 1) ^ 2 + 1) / 5, (2 * t - 1) * (4 * (2 * t - 1) ^ 2 - 1) / 5, f t]

/-- The closed strand over the circle of radius `1 / 2`, at the height `0`. -/
noncomputable def ring (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (t * (2 * Real.pi)) / 2, Real.sin (t * (2 * Real.pi)) / 2, 0]

/-- The points of the open unit disc, in coordinates. -/
theorem mem_ball_iff_sq_add_sq (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ x 0 ^ 2 + x 1 ^ 2 < 1 := by
  rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg x), EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

/-- The points of the unit circle, in coordinates. -/
theorem mem_sphere_iff_sq_add_sq (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ x 0 ^ 2 + x 1 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

/-- Between its ends the chord lies over the open disc. -/
theorem chord_mem_ball (h : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    vertProj (chord h t) ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [mem_ball_iff_sq_add_sq]
  change (2 * t - 1) ^ 2 + (0 : ℝ) ^ 2 < 1
  nlinarith [mul_pos ht.1 (sub_pos.2 ht.2)]

/-- Between its ends the arch lies over the open disc. -/
theorem arch_mem_ball (f : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    vertProj (arch f t) ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [mem_ball_iff_sq_add_sq]
  change (4 * (2 * t - 1) / 5) ^ 2 + ((4 * (2 * t - 1) ^ 2 - 1) / 5) ^ 2 < 1
  have h1 : (2 * t - 1) ^ 2 < 1 := by nlinarith [mul_pos ht.1 (sub_pos.2 ht.2)]
  nlinarith [sq_nonneg (2 * t - 1)]

/-- Between its ends the loop lies over the open disc. -/
theorem loop_mem_ball (f : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    vertProj (loop f t) ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [mem_ball_iff_sq_add_sq]
  change (2 * ((2 * t - 1) ^ 2 + 1) / 5) ^ 2 +
    ((2 * t - 1) * (4 * (2 * t - 1) ^ 2 - 1) / 5) ^ 2 < 1
  have h1 : (2 * t - 1) ^ 2 < 1 := by nlinarith [mul_pos ht.1 (sub_pos.2 ht.2)]
  have h2 : 0 < (1 - (2 * t - 1) ^ 2) * (16 * ((2 * t - 1) ^ 2) ^ 2 + 12 * (2 * t - 1) ^ 2 + 21) :=
    mul_pos (sub_pos.2 h1) (by positivity)
  linear_combination h2 / 25

/-- The ring lies over the open disc. -/
theorem ring_mem_ball (t : ℝ) : vertProj (ring t) ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [mem_ball_iff_sq_add_sq]
  change (Real.cos (t * (2 * Real.pi)) / 2) ^ 2 + (Real.sin (t * (2 * Real.pi)) / 2) ^ 2 < 1
  nlinarith [Real.sin_sq_add_cos_sq (t * (2 * Real.pi))]

/-- The chord is continuous. -/
theorem continuous_chord (h : ℝ) : Continuous (chord h) := by
  unfold chord
  fun_prop

/-- The arch is continuous when its height is. -/
theorem continuous_arch {f : ℝ → ℝ} (hf : Continuous f) : Continuous (arch f) := by
  unfold arch
  fun_prop

/-- The loop is continuous when its height is. -/
theorem continuous_loop {f : ℝ → ℝ} (hf : Continuous f) : Continuous (loop f) := by
  unfold loop
  fun_prop

/-- The ring is continuous. -/
theorem continuous_ring : Continuous ring := by
  unfold ring
  fun_prop

/-- A continuous curve over the open disc has its ends over the closed disc. -/
theorem mem_closedBall_of_mem_ball {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Continuous γ)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, vertProj (γ t) ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : vertProj (γ t) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have h1 : Continuous fun t => vertProj (γ t) := by
    unfold vertProj
    fun_prop
  have h2 : Ioo (0 : ℝ) 1 ⊆ (fun t => vertProj (γ t)) ⁻¹' closedBall 0 1 :=
    fun t ht => ball_subset_closedBall (h t ht)
  rw [← closure_Ioo zero_ne_one] at ht
  exact closure_minimal h2 (isClosed_closedBall.preimage h1) ht

/-- Two parameters between `0` and `1` that differ by an integer are equal, or they are `0` and
`1`. -/
theorem eq_or_of_sub_eq_intCast {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) {k : ℤ}
    (h : s - t = k) : s = t ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 := by
  have h1 : (k : ℝ) ≤ 1 := h ▸ by linarith [hs.2, ht.1]
  have h2 : (-1 : ℝ) ≤ k := h ▸ by linarith [hs.1, ht.2]
  have h3 : k ≤ 1 := by exact_mod_cast h1
  have h4 : -1 ≤ k := by exact_mod_cast h2
  interval_cases k <;> push_cast at h
  · exact Or.inr (Or.inl ⟨by linarith [hs.1, ht.2], by linarith [hs.1, ht.2]⟩)
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inr ⟨by linarith [hs.2, ht.1], by linarith [hs.2, ht.1]⟩)

/-- The points of the ring at two parameters between `0` and `1` lie over the same point only when
the parameters are equal, or `0` and `1`. -/
theorem eq_or_of_vertProj_ring_eq {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : vertProj (ring s) = vertProj (ring t)) : s = t ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 := by
  have h1 : Real.cos (s * (2 * Real.pi)) / 2 = Real.cos (t * (2 * Real.pi)) / 2 :=
    congrArg (fun p => p 0) h
  have h2 : Real.sin (s * (2 * Real.pi)) / 2 = Real.sin (t * (2 * Real.pi)) / 2 :=
    congrArg (fun p => p 1) h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj
    (div_left_inj' two_ne_zero |>.1 h1) (div_left_inj' two_ne_zero |>.1 h2))
  rw [← sub_mul, mul_comm (2 * Real.pi)] at hk
  exact eq_or_of_sub_eq_intCast hs ht (mul_right_cancel₀ Real.two_pi_pos.ne' hk)

/-- The ring is closed. -/
theorem ring_zero_eq_one : ring 0 = ring 1 := by
  ext i
  fin_cases i <;> simp [ring]

/-- Two parameters between `0` and `1` whose points on the ring lie over the same point have the
same point. -/
theorem ring_eq_of_vertProj_eq {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : vertProj (ring s) = vertProj (ring t)) : ring s = ring t := by
  rcases eq_or_of_vertProj_ring_eq hs ht h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact ring_zero_eq_one
  · exact ring_zero_eq_one.symm

end Published5
