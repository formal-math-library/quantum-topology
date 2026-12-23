/-
The side of a rounded corner with respect to a straight line.
-/
import Canon.Lemmas.LowDimensionalTopology.Moves.FoldModel

/-!
# A rounded corner and a line

The side of a point of a rounded corner with respect to a line is
`S + x a + r(x) (b - a)`, where `S` is the side of the vertex, `a` and `b` are the changes of the
side along the two edges and `r` is the ramp.  If the two edges leave the line on different sides
it is strictly monotone.  If they leave it on one side it has a single critical point, a
nondegenerate one; and if `S`, `a`, `b` depend affinely on a time and `S` moves fast enough,
there is at most one time at which the corner touches the line, at one point.

## Main results

* `LowDimensionalTopology.hasDerivAt_cornerSide`.
* `LowDimensionalTopology.cornerSide_critical`: a critical point is nondegenerate and inside the rounding.
* `LowDimensionalTopology.eq_of_cornerSide_touch`: at most one time and one point of contact.
-/

open Set

noncomputable section

namespace LowDimensionalTopology

variable {ε a b : ℝ}

/-- The derivative of the side along a rounded corner. -/
theorem hasDerivAt_cornerSide (hε : 0 < ε) (S a b x : ℝ) :
    HasDerivAt (fun x => S + x * a + cornerRamp ε x * (b - a))
      (a + cornerSlope ε x * (b - a)) x :=
  ((((hasDerivAt_id x).mul_const a).const_add S).add
    ((hasDerivAt_cornerRamp_slope hε x).mul_const (b - a))).congr_deriv (by simp)

/-- A critical point of the side is inside the rounding, its edges leave on one side, and it is
nondegenerate. -/
theorem cornerSide_critical (hε : 0 < ε) (ha : a ≠ 0) (hb : b ≠ 0) {x : ℝ}
    (h : a + cornerSlope ε x * (b - a) = 0) :
    x ∈ Ioo (-ε) ε ∧ a * b < 0 ∧ deriv (cornerSlope ε) x * (b - a) ≠ 0 := by
  obtain ⟨s0, s1, -, sI, -⟩ := cornerSlope_spec hε
  have hx : x ∈ Ioo (-ε) ε := by
    refine ⟨lt_of_not_ge fun g => ha ?_, lt_of_not_ge fun g => hb ?_⟩
    · rw [s0 x g, zero_mul, add_zero] at h; exact h
    · rw [s1 x g, one_mul, add_sub_cancel] at h; exact h
  have hs0 : cornerSlope ε x ≠ 0 := fun e => ha (by rw [e, zero_mul, add_zero] at h; exact h)
  have hs : 0 < cornerSlope ε x := lt_of_le_of_ne (sI x).1 hs0.symm
  have hs1 : cornerSlope ε x < 1 := (cornerSlope_spec hε).2.2.1 x hx.2
  have hab : a * b < 0 := by
    have : a * b * cornerSlope ε x = -(a * a * (1 - cornerSlope ε x)) := by linear_combination a * h
    exact neg_of_mul_neg_left (this ▸ neg_neg_of_pos (mul_pos (mul_self_pos.2 ha) (sub_pos.2 hs1)))
      hs.le
  refine ⟨hx, hab, mul_ne_zero ((strictMonoOn_cornerSlope hε).2 x hx).ne' ?_⟩
  intro e
  rw [sub_eq_zero] at e
  subst e
  nlinarith

/-- Seen from a critical point the side only grows in the direction of `b - a`. -/
theorem cornerSide_sub_mul_nonneg (hε : 0 < ε) (S : ℝ) {x : ℝ}
    (h : a + cornerSlope ε x * (b - a) = 0) (y : ℝ) :
    0 ≤ (b - a) * ((S + y * a + cornerRamp ε y * (b - a)) -
      (S + x * a + cornerRamp ε x * (b - a))) := by
  obtain ⟨-, -, -, -, smono⟩ := cornerSlope_spec hε
  set g := fun x => S + x * a + cornerRamp ε x * (b - a)
  have hg : Continuous g :=
    ((continuous_const.add (continuous_id.mul continuous_const)).add
      ((contDiff_cornerRamp ε).continuous.mul continuous_const))
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope g _ hxy hg.continuousOn
      fun z _ => hasDerivAt_cornerSide hε S a b z
    rw [eq_div_iff (by linarith)] at he
    show 0 ≤ (b - a) * (g y - g x)
    rw [← he, show a + cornerSlope ε z * (b - a) =
      (cornerSlope ε z - cornerSlope ε x) * (b - a) by linarith]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 (smono hz.1.le)) (mul_self_nonneg (b - a)))
      (sub_pos.2 hxy).le]
  · simp
  · obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope g _ hxy hg.continuousOn
      fun z _ => hasDerivAt_cornerSide hε S a b z
    rw [eq_div_iff (by linarith)] at he
    show 0 ≤ (b - a) * (g y - g x)
    rw [← neg_sub (g x) (g y), ← he, show a + cornerSlope ε z * (b - a) =
      (cornerSlope ε z - cornerSlope ε x) * (b - a) by linarith]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 (smono hz.2.le)) (mul_self_nonneg (b - a)))
      (sub_pos.2 hxy).le]

/-- Where the products are negative and the first factors have one sign, the differences have. -/
private theorem sub_mul_sub_pos {a a' b b' : ℝ} (h : 0 < a * a') (hab : a * b < 0)
    (hab' : a' * b' < 0) : 0 < (b - a) * (b' - a') := by
  rcases lt_trichotomy a 0 with g | g | g
  · have g' : a' < 0 := neg_of_mul_pos_right h g.le
    exact mul_pos (by linarith [pos_of_mul_neg_right hab g.le])
      (by linarith [pos_of_mul_neg_right hab' g'.le])
  · simp [g] at hab
  · have g' : 0 < a' := pos_of_mul_pos_right h g.le
    exact mul_pos_of_neg_of_neg (by linarith [neg_of_mul_neg_right hab g.le])
      (by linarith [neg_of_mul_neg_right hab' g'.le])

/-- **At most one contact.**  The side moves affinely in time with the rates `S₁`, `a₁`, `b₁`, the
first of which dominates, and the edges keep their sides.  Then two contacts of the corner with
the line are one. -/
theorem eq_of_cornerSide_touch (hε : 0 < ε) {S₀ S₁ a₀ a₁ b₀ b₁ t t' x x' : ℝ}
    (hfast : ε * (|a₁| + |b₁ - a₁|) < |S₁|)
    (ha : a₀ + t * a₁ ≠ 0) (ha' : a₀ + t' * a₁ ≠ 0)
    (hb : b₀ + t * b₁ ≠ 0) (hb' : b₀ + t' * b₁ ≠ 0)
    (hsign : 0 < (a₀ + t * a₁) * (a₀ + t' * a₁))
    (h : S₀ + t * S₁ + x * (a₀ + t * a₁) +
      cornerRamp ε x * (b₀ + t * b₁ - (a₀ + t * a₁)) = 0)
    (h' : S₀ + t' * S₁ + x' * (a₀ + t' * a₁) +
      cornerRamp ε x' * (b₀ + t' * b₁ - (a₀ + t' * a₁)) = 0)
    (hd : a₀ + t * a₁ + cornerSlope ε x * (b₀ + t * b₁ - (a₀ + t * a₁)) = 0)
    (hd' : a₀ + t' * a₁ + cornerSlope ε x' * (b₀ + t' * b₁ - (a₀ + t' * a₁)) = 0) :
    t = t' ∧ x = x' := by
  obtain ⟨hx, hab, -⟩ := cornerSide_critical hε ha hb hd
  obtain ⟨hx', hab', -⟩ := cornerSide_critical hε ha' hb' hd'
  -- the speed of the side at the two points has the sign of `S₁`
  have speed : ∀ z ∈ Ioo (-ε) ε, 0 < S₁ * (S₁ + z * a₁ + cornerRamp ε z * (b₁ - a₁)) := by
    intro z hz
    have hr0 := (cornerRamp_spec hε).1 z
    have hr1 : cornerRamp ε z ≤ ε :=
      ((cornerRamp_spec hε).2.1 hz.2.le).trans_eq (cornerRamp_of_ge hε le_rfl)
    have hw : |z * a₁ + cornerRamp ε z * (b₁ - a₁)| < |S₁| := by
      refine lt_of_le_of_lt ?_ hfast
      rw [mul_add]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
      · exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨hz.1.le, hz.2.le⟩) (abs_nonneg _)
      · exact mul_le_mul_of_nonneg_right (by rwa [abs_of_nonneg hr0]) (abs_nonneg _)
    generalize hq : z * a₁ + cornerRamp ε z * (b₁ - a₁) = q at hw
    rw [add_assoc, hq]
    obtain ⟨hlo, hhi⟩ := abs_lt.1 hw
    rcases lt_or_ge S₁ 0 with g | g
    · rw [abs_of_neg g] at hlo hhi
      exact mul_pos_of_neg_of_neg g (by linarith)
    · rw [abs_of_nonneg g] at hlo hhi
      exact mul_pos (by linarith) (by linarith)
  have p := speed x hx
  have p' := speed x' hx'
  -- the curvature has the sign of `b - a`, which is constant
  have hc : 0 < (b₀ + t * b₁ - (a₀ + t * a₁)) * (b₀ + t' * b₁ - (a₀ + t' * a₁)) :=
    sub_mul_sub_pos hsign hab hab'
  have k₁ := cornerSide_sub_mul_nonneg hε (S₀ + t * S₁) hd x'
  have k₂ := cornerSide_sub_mul_nonneg hε (S₀ + t' * S₁) hd' x
  rw [h, sub_zero] at k₁
  rw [h', sub_zero] at k₂
  have e₁ : S₀ + t * S₁ + x' * (a₀ + t * a₁) +
      cornerRamp ε x' * (b₀ + t * b₁ - (a₀ + t * a₁)) =
      (t - t') * (S₁ + x' * a₁ + cornerRamp ε x' * (b₁ - a₁)) := by linear_combination h'
  have e₂ : S₀ + t' * S₁ + x * (a₀ + t' * a₁) +
      cornerRamp ε x * (b₀ + t' * b₁ - (a₀ + t' * a₁)) =
      (t' - t) * (S₁ + x * a₁ + cornerRamp ε x * (b₁ - a₁)) := by linear_combination h
  rw [e₁] at k₁
  rw [e₂] at k₂
  have ht : t = t' := by
    by_contra hne
    generalize S₁ + x' * a₁ + cornerRamp ε x' * (b₁ - a₁) = w' at k₁ p'
    generalize S₁ + x * a₁ + cornerRamp ε x * (b₁ - a₁) = w at k₂ p
    generalize b₀ + t * b₁ - (a₀ + t * a₁) = c at k₁ hc
    generalize b₀ + t' * b₁ - (a₀ + t' * a₁) = c' at k₂ hc
    have hsq : 0 < (t - t') * (t - t') := mul_self_pos.2 (sub_ne_zero.2 hne)
    have hww : 0 < S₁ * S₁ * (w * w') := by
      rw [show S₁ * S₁ * (w * w') = S₁ * w * (S₁ * w') by ring]; exact mul_pos p p'
    have hk := mul_nonneg k₁ k₂
    rw [show c * ((t - t') * w') * (c' * ((t' - t) * w)) =
      -(c * c' * ((t - t') * (t - t')) * (w * w')) by ring] at hk
    linarith [mul_pos (mul_pos hc hsq) (pos_of_mul_pos_right hww (mul_self_nonneg S₁))]
  subst ht
  have hne : b₀ + t * b₁ - (a₀ + t * a₁) ≠ 0 := left_ne_zero_of_mul hc.ne'
  have hslope : cornerSlope ε x = cornerSlope ε x' := mul_right_cancel₀ hne (by linarith)
  exact ⟨rfl, (strictMonoOn_cornerSlope hε).1.injOn (Ioo_subset_Icc_self hx)
    (Ioo_subset_Icc_self hx') hslope⟩

end LowDimensionalTopology
