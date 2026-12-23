/-
Five parts of a picture in a round disc.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Basic

/-!
# Five parts in a disc

If two vertical parts are within `1` of the axis, the three horizontal lines at their ends within
`3`, and every other line at distance at least `5`, then the disc of radius `4` about the origin
meets the rounded curve in one arc.  Its ends are on the first and on the last of the five parts
and depend on the first sequence and on the two outer lines only.

* `LowDimensionalTopology.GridPicture.IsBoxed`: the hypotheses.
* `LowDimensionalTopology.GridPicture.IsBoxed.exists_ends`: the ends of the arc.
* `LowDimensionalTopology.GridPicture.IsBoxed.mem_disc_iff`: the points of the arc.
* `LowDimensionalTopology.GridPicture.IsBoxed.curve_eq`: outside it the middle line does not matter.
-/

open Real Set Grid.RoundStair

open scoped Real

namespace LowDimensionalTopology.GridPicture

variable {n : ℕ} {K c τ : ℝ} {a b b' : ℤ → ℝ} {r p q : ℤ}

/-- The two vertical parts `r - 1`, `r` and the lines at their ends lie in a box, everything else
outside a larger one. -/
structure IsBoxed (n : ℕ) (K : ℝ) (a b : ℤ → ℝ) (r : ℤ) : Prop where
  three_le : 3 ≤ n
  loose : IsLoose n K a b
  fst_pred : |a (r - 1)| ≤ 1
  fst_self : |a r| ≤ 1
  snd_pred : |b (r - 1)| ≤ 3
  snd_self : |b r| ≤ 3
  snd_succ : |b (r + 1)| ≤ 3
  far_fst : ∀ q, ¬ (n : ℤ) ∣ q - (r - 1) → ¬ (n : ℤ) ∣ q - r → 5 ≤ |a q|
  far_snd : ∀ q, ¬ (n : ℤ) ∣ q - (r - 1) → ¬ (n : ℤ) ∣ q - r → ¬ (n : ℤ) ∣ q - (r + 1) →
    5 ≤ |b q|

/-- Along a segment from within `1` of zero to beyond `5` the distance to zero passes a value
between `2` and `4` once. -/
theorem abs_segment_le_iff {u v S S₀ ρ : ℝ} (hu : |u| ≤ 1) (hv : 5 ≤ |v|) (hρ : 2 ≤ ρ)
    (hS : 0 ≤ S) (hS₀ : 0 ≤ S₀) (h₀ : |u + (v - u) * S₀| = ρ) :
    (|u + (v - u) * S| ≤ ρ ↔ S ≤ S₀) ∧ (|u + (v - u) * S| < ρ ↔ S < S₀) := by
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  rcases le_abs.1 hv with g | g
  · have hd : 0 < v - u := by linarith
    have e : u + (v - u) * S₀ = ρ := by
      rcases (abs_eq (by linarith)).1 h₀ with e | e
      · exact e
      · nlinarith
    have low : -ρ < u + (v - u) * S := by nlinarith
    exact ⟨⟨fun h => by nlinarith [(abs_le.1 h).2],
        fun h => abs_le.2 ⟨low.le, by nlinarith⟩⟩,
      ⟨fun h => by nlinarith [(abs_lt.1 h).2], fun h => abs_lt.2 ⟨low, by nlinarith⟩⟩⟩
  · have hd : v - u < 0 := by linarith
    have e : u + (v - u) * S₀ = -ρ := by
      rcases (abs_eq (by linarith)).1 h₀ with e | e
      · nlinarith
      · exact e
    have high : u + (v - u) * S < ρ := by nlinarith
    exact ⟨⟨fun h => by nlinarith [(abs_le.1 h).1],
        fun h => abs_le.2 ⟨by nlinarith, high.le⟩⟩,
      ⟨fun h => by nlinarith [(abs_lt.1 h).1], fun h => abs_lt.2 ⟨by nlinarith, high⟩⟩⟩

/-- A point of a part that moves lies between the ends of the step. -/
theorem abs_moving_le {M : ℝ} (hc : IsSmall K c)
    (hτ : τ ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2)) (h0 : |a q| ≤ M) (h1 : |a (q + 1)| ≤ M) :
    |stair a (shift c τ)| ≤ M := by
  obtain ⟨e, -, -⟩ := eq_moving (a := a) hc hτ
  rw [e]
  obtain ⟨l0, l1⟩ := abs_le.1 h0
  obtain ⟨m0, m1⟩ := abs_le.1 h1
  have s0 := smoothTransition.nonneg (shift c τ - 2 * q - 1)
  have s1 := smoothTransition.le_one (shift c τ - 2 * q - 1)
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- The transition along a part increases. -/
theorem strictMonoOn_transition (hc : IsSmall K c) (hc' : 0 < c) :
    StrictMonoOn (fun τ => smoothTransition (shift c τ - 2 * (q : ℝ) - 1))
      (Icc (2 * (q : ℝ) + 1) (2 * q + 2)) := by
  intro s hs t ht hst
  obtain ⟨-, s1, -⟩ := eq_moving (a := fun _ => 0) hc hs
  obtain ⟨-, -, t2⟩ := eq_moving (a := fun _ => 0) hc ht
  exact smoothTransition_lt_of_lt (by linarith) (by linarith)
    (by linarith [strictMono_shift hc hst])

/-- A point lies in the disc of radius `4` by its two coordinates. -/
theorem mem_disc_iff_sq (x : EuclideanSpace ℝ (Fin 2)) :
    (x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4 ↔ x 0 ^ 2 + x 1 ^ 2 ≤ 16) ∧
      (x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4 ↔ x 0 ^ 2 + x 1 ^ 2 < 16) := by
  rw [mem_closedBall_zero_iff, mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sqrt_le_iff,
    Real.sqrt_lt' (by norm_num)]
  norm_num

/-- On the middle of a horizontal part, far from both ends, the second coordinate rests and the
parameter keeps away from the ends. -/
theorem rest_of_far (h : IsLoose n K a b) (hc : IsSmall K c)
    (hτ : τ ∈ Icc (2 * (p : ℝ) + 1) (2 * p + 2)) (h1 : 3 / 4 ≤ |stair a (shift c τ) - a p|)
    (h2 : 3 / 4 ≤ |stair a (shift c τ) - a (p + 1)|) :
    stair b (shift c (τ + 1)) = b (p + 1) ∧ 2 * (p : ℝ) + 1 + c ≤ τ ∧ τ ≤ 2 * p + 2 - c := by
  have m : τ + 1 ∈ Icc (2 * ((p + 1 : ℤ) : ℝ)) (2 * ((p + 1 : ℤ) : ℝ) + 1) :=
    ⟨by push_cast; linarith [hτ.1], by push_cast; linarith [hτ.2]⟩
  have e : stair (fun q => a (q - 1)) (shift c (τ + 1 + 1)) = stair a (shift c τ) := by
    rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num, stair_shift_pred]
  obtain ⟨r, -, -⟩ := eq_of_moving_near (a := b) (b := fun q => a (q - 1)) (q := p + 1)
    (fun q => (h.symm.step_snd q).2) hc m (by rw [e]; simpa using h1) (by rw [e]; simpa using h2)
  obtain ⟨i1, i2⟩ := mem_of_moving_far (b := fun q => a (q - 1)) (q := p + 1)
    (fun q => (h.symm.step_snd q).2) hc m (by rw [e]; simpa using h1) (by rw [e]; simpa using h2)
  push_cast at i1 i2
  exact ⟨r, by linarith, by linarith⟩

/-- A horizontal part at height within `3` from a point within `1` of the axis to one beyond `5`,
or backwards: it meets the disc where its first coordinate is small. -/
theorem mem_disc_horizontal (h : IsLoose n K a b) (hc : IsSmall K c) (hn : 0 < n)
    (hτ : τ ∈ Icc (2 * (p : ℝ) + 1) (2 * p + 2)) (hV : |b (p + 1)| ≤ 3)
    (hends : |a p| ≤ 1 ∧ 5 ≤ |a (p + 1)| ∨ 5 ≤ |a p| ∧ |a (p + 1)| ≤ 1) :
    (curve n a b c (τ * (π / n)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4 ↔
        |stair a (shift c τ)| ≤ √(16 - b (p + 1) ^ 2)) ∧
      (curve n a b c (τ * (π / n)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4 ↔
        |stair a (shift c τ)| < √(16 - b (p + 1) ^ 2)) := by
  rw [(mem_disc_iff_sq _).1, (mem_disc_iff_sq _).2, curve_apply_zero, curve_apply_one,
    mul_div_cancel_right₀ τ (div_ne_zero pi_pos.ne' (Nat.cast_ne_zero.2 hn.ne'))]
  have hnear : |stair b (shift c (τ + 1)) - b (p + 1)| ≤ 1 / 4 :=
    abs_sub_le (fun q => (h.step_snd q).2) hc
      ⟨by push_cast; linarith [hτ.1], by push_cast; linarith [hτ.2]⟩
  set x := stair a (shift c τ) with hx
  set V := b (p + 1) with hV'
  have hy : |stair b (shift c (τ + 1))| ≤ 13 / 4 := by
    have := abs_sub_abs_le_abs_sub (stair b (shift c (τ + 1))) V
    linarith
  set y := stair b (shift c (τ + 1)) with hy'
  obtain ⟨y1, y2⟩ := abs_le.1 hy
  obtain ⟨V1, V2⟩ := abs_le.1 hV
  have hρ : 2 ≤ √(16 - V ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by nlinarith)]
    nlinarith
  have hρ' : √(16 - V ^ 2) ≤ 4 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by nlinarith⟩
  rcases lt_or_ge |x| 2 with g | g
  · obtain ⟨x1, x2⟩ := abs_lt.1 g
    exact ⟨iff_of_true (by nlinarith) (by linarith), iff_of_true (by nlinarith) (by linarith)⟩
  rcases lt_or_ge 4 |x| with g' | g'
  · have h16 : 16 < x ^ 2 := by nlinarith [sq_abs x]
    exact ⟨iff_of_false (by nlinarith) (by linarith),
      iff_of_false (by nlinarith) (by linarith)⟩
  have far : ∀ {A : ℝ}, |A| ≤ 1 ∨ 5 ≤ |A| → 3 / 4 ≤ |x - A| := fun {A} hA => by
    rcases hA with hA | hA
    · linarith [abs_sub_abs_le_abs_sub x A]
    · have := abs_sub_abs_le_abs_sub A x
      rw [abs_sub_comm]
      linarith
  obtain ⟨e, -, -⟩ := rest_of_far h hc hτ (far (hends.imp And.left And.left))
    (far (hends.symm.imp And.right And.right))
  rw [← hy', ← hV'] at e
  rw [e, Real.le_sqrt (abs_nonneg x) (by nlinarith), Real.lt_sqrt (abs_nonneg x), sq_abs]
  exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩⟩

/-- The end of the arc on a horizontal part that leaves the box, or enters it. -/
theorem exists_end (h : IsLoose n K a b) (hc : IsSmall K c) {ρ : ℝ} (hρ : 2 ≤ ρ) (hρ' : ρ ≤ 4)
    (hends : |a p| ≤ 1 ∧ 5 ≤ |a (p + 1)| ∨ 5 ≤ |a p| ∧ |a (p + 1)| ≤ 1) :
    ∃ τ₀ ∈ Icc (2 * (p : ℝ) + 1 + c) (2 * p + 2 - c), |stair a (shift c τ₀)| = ρ := by
  have ha := fun q => (h.step_fst q).2
  have hcont : Continuous fun τ => |stair a (shift c τ)| := continuous_abs.comp
    ((contDiff_stair a).continuous.comp (continuous_id.sub (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))))
  have e0 : |stair a (shift c (2 * (p : ℝ) + 1)) - a p| ≤ 1 / 4 :=
    abs_sub_le ha hc ⟨by linarith, le_rfl⟩
  have e1 : |stair a (shift c (2 * (p : ℝ) + 2)) - a (p + 1)| ≤ 1 / 4 :=
    abs_sub_le ha hc (q := p + 1) ⟨by push_cast; linarith, by push_cast; linarith⟩
  have u0 := abs_sub_abs_le_abs_sub (stair a (shift c (2 * (p : ℝ) + 1))) (a p)
  have v0 := abs_sub_abs_le_abs_sub (a p) (stair a (shift c (2 * (p : ℝ) + 1)))
  have u1 := abs_sub_abs_le_abs_sub (stair a (shift c (2 * (p : ℝ) + 2))) (a (p + 1))
  have v1 := abs_sub_abs_le_abs_sub (a (p + 1)) (stair a (shift c (2 * (p : ℝ) + 2)))
  rw [abs_sub_comm] at v0 v1
  obtain ⟨τ₀, hτ₀, hval⟩ : ρ ∈ (fun τ => |stair a (shift c τ)|) ''
      Icc (2 * (p : ℝ) + 1) (2 * p + 2) := by
    rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact intermediate_value_Icc (by linarith) hcont.continuousOn ⟨by linarith, by linarith⟩
    · exact intermediate_value_Icc' (by linarith) hcont.continuousOn ⟨by linarith, by linarith⟩
  have far : ∀ {A : ℝ}, |A| ≤ 1 ∨ 5 ≤ |A| → 3 / 4 ≤ |stair a (shift c τ₀) - A| := fun {A} hA => by
    rcases hA with hA | hA
    · linarith [abs_sub_abs_le_abs_sub (stair a (shift c τ₀)) A]
    · have := abs_sub_abs_le_abs_sub A (stair a (shift c τ₀))
      rw [abs_sub_comm]
      linarith
  exact ⟨τ₀, (rest_of_far h hc hτ₀ (far (hends.imp And.left And.left))
    (far (hends.symm.imp And.right And.right))).2, hval⟩

/-- The parameters `τ₁`, `τ₂` are the ends of the arc in the disc. -/
structure IsArcEnds (c : ℝ) (a b : ℤ → ℝ) (r : ℤ) (τ₁ τ₂ : ℝ) : Prop where
  mem_fst : τ₁ ∈ Icc (2 * (r : ℝ) - 3 + c) (2 * r - 2 - c)
  mem_snd : τ₂ ∈ Icc (2 * (r : ℝ) + 1 + c) (2 * r + 2 - c)
  eq_fst : |stair a (shift c τ₁)| = √(16 - b (r - 1) ^ 2)
  eq_snd : |stair a (shift c τ₂)| = √(16 - b (r + 1) ^ 2)

namespace IsBoxed

variable {τ₁ τ₂ : ℝ}

/-- The parts outside the five are not those of the box. -/
theorem not_dvd {d : ℤ} (hd : 0 < d) (hd' : d < n) : ¬ (n : ℤ) ∣ d :=
  fun h' => absurd (Int.le_of_dvd hd h') (not_le.2 hd')

/-- The two outer horizontal parts leave the box. -/
theorem ends (h : IsBoxed n K a b r) : 5 ≤ |a (r - 2)| ∧ 5 ≤ |a (r + 1)| := by
  have h3 : (3 : ℤ) ≤ n := by exact_mod_cast h.three_le
  constructor <;> refine h.far_fst _ (fun e => ?_) (fun e => ?_)
  · exact not_dvd (n := n) (d := 1) one_pos (by omega)
      (by have := dvd_neg.2 e; rwa [show -(r - 2 - (r - 1)) = (1 : ℤ) by ring] at this)
  · exact not_dvd (n := n) (d := 2) two_pos (by omega)
      (by have := dvd_neg.2 e; rwa [show -(r - 2 - r) = (2 : ℤ) by ring] at this)
  · exact not_dvd (n := n) (d := 2) two_pos (by omega)
      (by rwa [show r + 1 - (r - 1) = (2 : ℤ) by ring] at e)
  · exact not_dvd (n := n) (d := 1) one_pos (by omega)
      (by rwa [show r + 1 - r = (1 : ℤ) by ring] at e)

/-- The ends of the arc exist. -/
theorem exists_ends (h : IsBoxed n K a b r) (hc : IsSmall K c) :
    ∃ τ₁ τ₂, IsArcEnds c a b r τ₁ τ₂ := by
  have hρ : ∀ {V : ℝ}, |V| ≤ 3 → 2 ≤ √(16 - V ^ 2) ∧ √(16 - V ^ 2) ≤ 4 := fun {V} hV => by
    obtain ⟨V1, V2⟩ := abs_le.1 hV
    rw [Real.le_sqrt (by norm_num) (by nlinarith), Real.sqrt_le_iff]
    exact ⟨by nlinarith, by norm_num, by nlinarith⟩
  obtain ⟨τ₁, m1, e1⟩ := exists_end (p := r - 2) h.loose hc (hρ h.snd_pred).1 (hρ h.snd_pred).2
    (Or.inr ⟨h.ends.1, by rw [show r - 2 + 1 = r - 1 by ring]; exact h.fst_pred⟩)
  obtain ⟨τ₂, m2, e2⟩ := exists_end (p := r) h.loose hc (hρ h.snd_succ).1 (hρ h.snd_succ).2
    (Or.inl ⟨h.fst_self, h.ends.2⟩)
  obtain ⟨l, u⟩ := m1
  push_cast at l u
  exact ⟨τ₁, τ₂, ⟨by linarith, by linarith⟩, m2, e1, e2⟩

/-- In one period from the first part on, the disc holds the arc and nothing else. -/
theorem mem_disc_of_mem_period (h : IsBoxed n K a b r) (hE : IsArcEnds c a b r τ₁ τ₂)
    (hc : IsSmall K c) (hc' : 0 < c)
    (hτ : τ ∈ Ico (2 * (r : ℝ) - 3) (2 * r - 3 + 2 * n)) :
    (curve n a b c (τ * (π / n)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4 ↔
        τ ∈ Icc τ₁ τ₂) ∧
      (curve n a b c (τ * (π / n)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4 ↔
        τ ∈ Ioo τ₁ τ₂) := by
  have hn : 0 < n := by have := h.three_le; omega
  have h3 : (3 : ℤ) ≤ n := by exact_mod_cast h.three_le
  obtain ⟨⟨t11, t12⟩, ⟨t21, t22⟩, e1, e2⟩ := hE
  have hc0 := hc.1
  have hρ : ∀ {V : ℝ}, |V| ≤ 3 → 2 ≤ √(16 - V ^ 2) := fun {V} hV => by
    obtain ⟨V1, V2⟩ := abs_le.1 hV
    rw [Real.le_sqrt (by norm_num) (by nlinarith)]
    nlinarith
  -- the first part
  rcases le_or_gt τ (2 * r - 2) with g1 | g1
  · have hp : τ ∈ Icc (2 * ((r - 2 : ℤ) : ℝ) + 1) (2 * ((r - 2 : ℤ) : ℝ) + 2) :=
      ⟨by push_cast; linarith [hτ.1], by push_cast; linarith⟩
    have hp₁ : τ₁ ∈ Icc (2 * ((r - 2 : ℤ) : ℝ) + 1) (2 * ((r - 2 : ℤ) : ℝ) + 2) :=
      ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hd := mem_disc_horizontal h.loose hc hn hp
      (by rw [show r - 2 + 1 = r - 1 by ring]; exact h.snd_pred)
      (Or.inr ⟨h.ends.1, by rw [show r - 2 + 1 = r - 1 by ring]; exact h.fst_pred⟩)
    rw [hd.1, hd.2, show r - 2 + 1 = r - 1 by ring, (eq_moving (a := a) hc hp).1]
    rw [(eq_moving (a := a) hc hp₁).1] at e1
    set S := fun τ => smoothTransition (shift c τ - 2 * ((r - 2 : ℤ) : ℝ) - 1) with hS
    have flip : ∀ S, a (r - 2) + (a (r - 2 + 1) - a (r - 2)) * S =
        a (r - 2 + 1) + (a (r - 2) - a (r - 2 + 1)) * (1 - S) := fun S => by ring
    rw [flip] at e1
    rw [flip]
    obtain ⟨i1, i2⟩ := abs_segment_le_iff (S := 1 - S τ) (S₀ := 1 - S τ₁)
      (by rw [show r - 2 + 1 = r - 1 by ring]; exact h.fst_pred) h.ends.1 (hρ h.snd_pred)
      (sub_nonneg.2 (smoothTransition.le_one _)) (sub_nonneg.2 (smoothTransition.le_one _)) e1
    rw [i1, i2, sub_le_sub_iff_left, sub_lt_sub_iff_left,
      (strictMonoOn_transition hc hc').le_iff_le hp₁ hp,
      (strictMonoOn_transition hc hc').lt_iff_lt hp₁ hp]
    exact ⟨⟨fun g => ⟨g, by linarith⟩, fun g => g.1⟩, ⟨fun g => ⟨g, by linarith⟩, fun g => g.1⟩⟩
  rw [(mem_disc_iff_sq _).1, (mem_disc_iff_sq _).2, curve_apply_zero, curve_apply_one,
    mul_div_cancel_right₀ τ (div_ne_zero pi_pos.ne' (Nat.cast_ne_zero.2 hn.ne'))]
  have ha := fun q => (h.loose.step_fst q).2
  have hb := fun q => (h.loose.step_snd q).2
  -- three inner parts
  rcases le_or_gt τ (2 * r + 1) with g2 | g2
  · have key : |stair a (shift c τ)| ≤ 5 / 4 ∧ |stair b (shift c (τ + 1))| ≤ 13 / 4 := by
      have near : ∀ {f : ℤ → ℝ} {M : ℝ} {q : ℤ} {x : ℝ}, (∀ q, |f (q + 1) - f q| ≤ K) →
          |f q| ≤ M → x ∈ Icc (2 * (q : ℝ)) (2 * q + 1) → |stair f (shift c x)| ≤ M + 1 / 4 :=
        fun {f M q x} hf hM hx => by
          linarith [abs_sub_le hf hc hx, abs_sub_abs_le_abs_sub (stair f (shift c x)) (f q)]
      rcases le_or_gt τ (2 * r - 1) with g | g
      · have x := near ha h.fst_pred (x := τ) ⟨by push_cast; linarith, by push_cast; linarith⟩
        have y := abs_moving_le (a := b) (q := r - 1) (M := 3) hc (τ := τ + 1)
          ⟨by push_cast; linarith, by push_cast; linarith⟩ h.snd_pred
          (by rw [sub_add_cancel]; exact h.snd_self)
        exact ⟨by linarith, by linarith⟩
      rcases le_or_gt τ (2 * r) with g' | g'
      · have x := abs_moving_le (a := a) (q := r - 1) (M := 1) hc (τ := τ)
          ⟨by push_cast; linarith, by push_cast; linarith⟩ h.fst_pred
          (by rw [sub_add_cancel]; exact h.fst_self)
        have y := near hb h.snd_self (x := τ + 1) ⟨by linarith, by linarith⟩
        exact ⟨by linarith, by linarith⟩
      · have x := near ha h.fst_self (x := τ) ⟨by linarith, by linarith⟩
        have y := abs_moving_le (a := b) (q := r) (M := 3) hc (τ := τ + 1)
          ⟨by linarith, by linarith⟩ h.snd_self h.snd_succ
        exact ⟨by linarith, by linarith⟩
    obtain ⟨⟨x1, x2⟩, y1, y2⟩ := key.imp abs_le.1 abs_le.1
    exact ⟨iff_of_true (by nlinarith) ⟨by linarith, by linarith⟩,
      iff_of_true (by nlinarith) ⟨by linarith, by linarith⟩⟩
  rcases le_or_gt τ (2 * r + 2) with g3 | g3
  · have hp : τ ∈ Icc (2 * (r : ℝ) + 1) (2 * r + 2) := ⟨g2.le, g3⟩
    have hp₂ : τ₂ ∈ Icc (2 * (r : ℝ) + 1) (2 * r + 2) := ⟨by linarith, by linarith⟩
    have hd := mem_disc_horizontal h.loose hc hn hp h.snd_succ (Or.inl ⟨h.fst_self, h.ends.2⟩)
    rw [(mem_disc_iff_sq _).1, (mem_disc_iff_sq _).2, curve_apply_zero, curve_apply_one,
      mul_div_cancel_right₀ τ (div_ne_zero pi_pos.ne' (Nat.cast_ne_zero.2 hn.ne'))] at hd
    rw [hd.1, hd.2, (eq_moving (a := a) hc hp).1]
    rw [(eq_moving (a := a) hc hp₂).1] at e2
    obtain ⟨i1, i2⟩ := abs_segment_le_iff
      (S := smoothTransition (shift c τ - 2 * (r : ℝ) - 1)) h.fst_self h.ends.2 (hρ h.snd_succ)
      (smoothTransition.nonneg _) (smoothTransition.nonneg _) e2
    rw [i1, i2, (strictMonoOn_transition hc hc').le_iff_le hp hp₂,
      (strictMonoOn_transition hc hc').lt_iff_lt hp hp₂]
    exact ⟨⟨fun g => ⟨by linarith, g⟩, fun g => g.2⟩, ⟨fun g => ⟨by linarith, g⟩, fun g => g.2⟩⟩
  -- every other part is outside the disc
  have out : 16 < stair a (shift c τ) ^ 2 ∨ 16 < stair b (shift c (τ + 1)) ^ 2 := by
    have big : ∀ {f : ℤ → ℝ} {q : ℤ} {x : ℝ}, (∀ q, |f (q + 1) - f q| ≤ K) → 5 ≤ |f q| →
        x ∈ Icc (2 * (q : ℝ)) (2 * q + 1) → 16 < stair f (shift c x) ^ 2 :=
      fun {f q x} hf h5 hx => by
        have := abs_sub_abs_le_abs_sub (f q) (stair f (shift c x))
        rw [abs_sub_comm] at this
        nlinarith [abs_sub_le hf hc hx, sq_abs (stair f (shift c x))]
    obtain ⟨q, hq | hq⟩ := exists_part τ
    · refine Or.inl (big ha ?_ hq)
      have l : r + 1 ≤ q := by
        by_contra l
        have : (q : ℝ) ≤ r := by exact_mod_cast (by omega : q ≤ r)
        linarith [hq.2]
      have u : q < r + n - 1 := by
        by_contra u
        have : (r : ℝ) + n - 1 ≤ q := by exact_mod_cast (not_lt.1 u)
        linarith [hq.1, hτ.2]
      exact h.far_fst q (not_dvd (by omega) (by omega)) (not_dvd (by omega) (by omega))
    · refine Or.inr (big hb (q := q + 1) ?_
        ⟨by push_cast; linarith [hq.1], by push_cast; linarith [hq.2]⟩)
      have l : r + 1 ≤ q := by
        by_contra l
        have : (q : ℝ) ≤ r := by exact_mod_cast (by omega : q ≤ r)
        linarith [hq.2]
      have u : q + 2 < r + n := by
        by_contra u
        have : (r : ℝ) + n - 2 ≤ q := by exact_mod_cast (by omega : r + n - 2 ≤ q)
        linarith [hq.1, hτ.2]
      exact h.far_snd (q + 1) (not_dvd (by omega) (by omega)) (not_dvd (by omega) (by omega))
        (not_dvd (by omega) (by omega))
  refine ⟨iff_of_false ?_ fun g => by linarith [g.2],
    iff_of_false ?_ fun g => by linarith [g.2]⟩ <;>
  · rcases out with o | o <;> nlinarith

/-- The parameters of the arc, in any period. -/
theorem mem_disc_iff (h : IsBoxed n K a b r) (hE : IsArcEnds c a b r τ₁ τ₂) (hc : IsSmall K c)
    (hc' : 0 < c) (s : ℝ) :
    (curve n a b c s ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4 ↔
        ∃ k : ℤ, s + k * (2 * π) ∈ Icc (τ₁ * (π / n)) (τ₂ * (π / n))) ∧
      (curve n a b c s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4 ↔
        ∃ k : ℤ, s + k * (2 * π) ∈ Ioo (τ₁ * (π / n)) (τ₂ * (π / n))) := by
  have hn : 0 < n := by have := h.three_le; omega
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast h.three_le
  have hp : (0 : ℝ) < π / n := by positivity
  have hnp : (n : ℝ) * (π / n) = π := by field_simp
  obtain ⟨τ, k₀, hτ, rfl⟩ : ∃ (τ : ℝ) (k₀ : ℤ),
      τ ∈ Ico (2 * (r : ℝ) - 3) (2 * r - 3 + 2 * n) ∧ s = τ * (π / n) + k₀ * (2 * π) := by
    have h2n : (0 : ℝ) < 2 * n := by positivity
    refine ⟨toIcoMod h2n (2 * (r : ℝ) - 3) (s / (π / n)), toIcoDiv h2n (2 * (r : ℝ) - 3)
      (s / (π / n)), toIcoMod_mem_Ico _ _ _, ?_⟩
    have := toIcoMod_add_toIcoDiv_zsmul h2n (2 * (r : ℝ) - 3) (s / (π / n))
    rw [zsmul_eq_mul] at this
    have hs : s = s / (π / n) * (π / n) := (div_mul_cancel₀ s hp.ne').symm
    linear_combination hs - π / n * this + 2 *
        (toIcoDiv h2n (2 * (r : ℝ) - 3) (s / (π / n)) : ℝ) * hnp
  rw [show curve n a b c (τ * (π / n) + k₀ * (2 * π)) = curve n a b c (τ * (π / n)) from
    (periodic_curve h.loose hn c).int_mul k₀ _]
  obtain ⟨i1, i2⟩ := h.mem_disc_of_mem_period hE hc hc' hτ
  obtain ⟨⟨t11, t12⟩, ⟨t21, t22⟩, -, -⟩ := hE
  have hk : ∀ k : ℤ, τ * (π / n) + k₀ * (2 * π) + k * (2 * π) =
      (τ + 2 * n * ((k₀ + k : ℤ) : ℝ)) * (π / n) := fun k => by
    push_cast
    linear_combination -(2 * ((k₀ : ℝ) + k)) * hnp
  have hzero : ∀ k : ℤ, τ + 2 * n * ((k₀ + k : ℤ) : ℝ) ∈ Icc τ₁ τ₂ → k₀ + k = 0 := by
    rintro k ⟨g1, g2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with g | g
    · have : ((k₀ + k : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : k₀ + k ≤ -1)
      nlinarith [hτ.2, hc.1]
    · have : (1 : ℝ) ≤ ((k₀ + k : ℤ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k₀ + k)
      nlinarith [hτ.1, hc.1]
  constructor
  · rw [i1]
    constructor
    · refine fun g => ⟨-k₀, ?_⟩
      rw [hk]
      simpa [mul_le_mul_iff_of_pos_right hp] using g
    · rintro ⟨k, g⟩
      rw [hk, mem_Icc, mul_le_mul_iff_of_pos_right hp, mul_le_mul_iff_of_pos_right hp] at g
      simpa [hzero k g] using g
  · rw [i2]
    constructor
    · refine fun g => ⟨-k₀, ?_⟩
      rw [hk]
      simpa [mul_lt_mul_iff_of_pos_right hp] using g
    · rintro ⟨k, g⟩
      rw [hk, mem_Ioo, mul_lt_mul_iff_of_pos_right hp, mul_lt_mul_iff_of_pos_right hp] at g
      simpa [hzero k ⟨g.1.le, g.2.le⟩] using g

/-- Outside the open arc the middle line does not matter. -/
theorem curve_eq (h : IsBoxed n K a b r) (h' : IsBoxed n K a b' r)
    (hb : ∀ q, ¬ (n : ℤ) ∣ q - r → b' q = b q) (hE : IsArcEnds c a b r τ₁ τ₂) (hc : IsSmall K c)
    {s : ℝ} (hs : ¬ ∃ k : ℤ, s + k * (2 * π) ∈ Ioo (τ₁ * (π / n)) (τ₂ * (π / n))) :
    curve n a b' c s = curve n a b c s := by
  have hn : 0 < n := by have := h.three_le; omega
  have hp : (0 : ℝ) < π / n := by positivity
  have hnp : (n : ℝ) * (π / n) = π := by field_simp
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast h.three_le
  have h2n : (0 : ℝ) < 2 * n := by positivity
  obtain ⟨⟨t11, t12⟩, ⟨t21, t22⟩, -, -⟩ := hE
  set τ := toIcoMod h2n τ₁ (s / (π / n)) with hτ
  obtain ⟨l, u⟩ := toIcoMod_mem_Ico h2n τ₁ (s / (π / n))
  rw [← hτ] at l u
  have e := toIcoMod_add_toIcoDiv_zsmul h2n τ₁ (s / (π / n))
  rw [zsmul_eq_mul, ← hτ] at e
  set k := toIcoDiv h2n τ₁ (s / (π / n))
  -- the parameter is after the arc, in its period
  have hlate : τ = τ₁ ∨ τ₂ ≤ τ := by
    by_contra hc'
    push Not at hc'
    refine hs ⟨-k, ?_⟩
    have es : s + ((-k : ℤ) : ℝ) * (2 * π) = τ * (π / n) := by
      have : s = s / (π / n) * (π / n) := (div_mul_cancel₀ s hp.ne').symm
      rw [← e] at this
      push_cast
      linear_combination this + 2 * (k : ℝ) * hnp
    rw [es]
    exact ⟨mul_lt_mul_of_pos_right (l.lt_of_ne' hc'.1) hp, mul_lt_mul_of_pos_right hc'.2 hp⟩
  obtain ⟨v, hv, hvs⟩ : ∃ v ∈ Icc (2 * (r : ℝ) + 2) (2 * r + 2 * n - 1), ∃ j : ℤ,
      shift c (s / (π / n) + 1) = v + 2 * ((n * j : ℤ) : ℝ) := by
    have hj : ∀ (τ : ℝ) (j : ℤ), s / (π / n) = τ + 2 * ((n * j : ℤ) : ℝ) →
        shift c (s / (π / n) + 1) = shift c (τ + 1) + 2 * ((n * j : ℤ) : ℝ) := fun τ j hτ => by
      rw [hτ, add_right_comm, shift_add_two_mul]
    rcases hlate with g | g
    · obtain ⟨b1, b2⟩ := abs_le.1 (abs_shift_sub_le hc.1 (τ + 2 * n + 1))
      refine ⟨shift c (τ + 2 * n + 1), ⟨by linarith [hc.2.1], by linarith⟩, k - 1,
        hj (τ + 2 * n) (k - 1) ?_⟩
      push_cast
      linarith
    · obtain ⟨b1, b2⟩ := abs_le.1 (abs_shift_sub_le hc.1 (τ + 1))
      exact ⟨shift c (τ + 1), ⟨by linarith, by linarith⟩, k, hj τ k (by push_cast; linarith)⟩
  obtain ⟨j, hj⟩ := hvs
  have per : ∀ {f : ℤ → ℝ}, (∀ q, f (q + n) = f q) →
      stair f (v + 2 * ((n * j : ℤ) : ℝ)) = stair f v :=
    fun hf => stair_add _ (fun q => add_mul_eq hf q j) v
  have same : stair b' v = stair b v := by
    set q := ⌊v / 2⌋
    have q1 := Int.floor_le (v / 2)
    have q2 := Int.lt_floor_add_one (v / 2)
    have lq : r + 1 ≤ q := Int.le_floor.2 (by push_cast; linarith [hv.1])
    have uq : q < r + n := Int.floor_lt.2 (by push_cast; linarith [hv.2])
    have e0 : b' q = b q := hb q (not_dvd (by omega) (by omega))
    rcases eq_or_ne (q + 1) (r + n) with g | g
    · have : (q : ℝ) + 1 = r + n := by exact_mod_cast g
      rw [stair_of_mem_Icc b' (q := q) (by linarith) (by linarith [hv.2]),
        stair_of_mem_Icc b (q := q) (by linarith) (by linarith [hv.2]), e0]
    · rw [stair_eq b' (q := q) (by linarith) (by linarith),
        stair_eq b (q := q) (by linarith) (by linarith), e0,
        hb (q + 1) (not_dvd (by omega) (by omega))]
  rw [curve, curve, hj, per h'.loose.periodic_snd, per h.loose.periodic_snd, same]

end IsBoxed

end LowDimensionalTopology.GridPicture
