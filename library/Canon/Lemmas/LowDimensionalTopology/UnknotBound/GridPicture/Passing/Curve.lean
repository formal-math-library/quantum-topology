/-
The bent curve along which one vertical part passes another one.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Passing.Basic

/-!
# The bent curve of a passing part

The passing part is bent into the graph `x = A + T + g(y)` of a function with small values.  Each
point of the bent curve is a point of the pair of staircases displaced by `T + g(y)`, so its double
points are known.  If the slope of `g` has suitable signs near the ends of either part that lie
between those of the other, the only double points with dependent velocities are meetings of the
two parts where the slope of `g` vanishes.

* `LowDimensionalTopology.GridPicture.bentX`: the first coordinate.
* `LowDimensionalTopology.GridPicture.IsBend`: the conditions on the bend.
* `LowDimensionalTopology.GridPicture.IsPairMeet.slope`: the two velocities at a meeting of the parts.
-/

open Real Set Grid.RoundStair

open scoped Real ContDiff

noncomputable section

namespace LowDimensionalTopology.GridPicture

/-- The first coordinate of the bent curve. -/
def bentX (n : ℕ) (c : ℝ) (a b : ℤ → ℝ) (q₀ : ℤ) (g : ℝ → ℝ) (T τ : ℝ) : ℝ :=
  stair a (shift c τ) +
    (T + g (stair b (shift c (τ + 1)))) * stair (classBump n q₀) (shift c τ)

/-- The slope of `g` near an end of the part `i` between the ends of the part `j` has the sign of
`κ` times the turn of the curve there. -/
def HasSigns (a b : ℤ → ℝ) (g : ℝ → ℝ) (i j : ℤ) (κ : ℝ) : Prop :=
  (Strictly (b (i + 1)) (b j) (b (j + 1)) → ∀ y, |y - b (i + 1)| < 3 / 4 →
    0 < κ * deriv g y * ((b (i + 1) - b i) * (a (i + 1) - a i))) ∧
  (Strictly (b i) (b j) (b (j + 1)) → ∀ y, |y - b i| < 3 / 4 →
    0 < κ * deriv g y * ((b (i + 1) - b i) * (a i - a (i - 1))))

/-- A smooth bend of the part `q₀` with values at most `1/2`, with the right slopes at the ends,
at most one critical point, nondegenerate and far from all rows, and different values at different
rows and at the critical point. -/
structure IsBend (a b : ℤ → ℝ) (q₀ q₁ : ℤ) (g : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  bound : ∀ τ, |g (stair b τ)| ≤ 1 / 2
  signs_fst : HasSigns a b g q₀ q₁ 1
  signs_snd : HasSigns a b g q₁ q₀ (-1)
  crit_unique : ∀ y y', deriv g y = 0 → deriv g y' = 0 → y = y'
  crit_deriv : ∀ y, deriv g y = 0 → deriv (deriv g) y ≠ 0
  crit_far : ∀ y r, deriv g y = 0 → (r = q₀ ∨ r = q₀ + 1 ∨ r = q₁ ∨ r = q₁ + 1) → 1 ≤ |y - b r|
  crit_level : ∀ r, deriv g (b r) ≠ 0
  injOn : InjOn g (range b ∪ {y | deriv g y = 0})

variable {n : ℕ} {K c T τ σ : ℝ} {a b : ℤ → ℝ} {g : ℝ → ℝ} {q₀ q₁ q p i j : ℤ}

/-- A point of the bent curve is a point of the displaced staircases. -/
theorem bentX_eq (n : ℕ) (c : ℝ) (a b : ℤ → ℝ) (q₀ : ℤ) (g : ℝ → ℝ) (T τ : ℝ) :
    bentX n c a b q₀ g T τ =
      stair (pass n a q₀ (T + g (stair b (shift c (τ + 1))))) (shift c τ) := by
  rw [bentX, stair_pass]

/-- The velocity of the first coordinate of the bent curve. -/
theorem hasDerivAt_bentX (hg : Differentiable ℝ g) {D E : ℝ}
    (hD : HasDerivAt (fun t => stair (pass n a q₀ (T + g (stair b (shift c (τ + 1))))) (shift c t))
      D τ)
    (hE : HasDerivAt (fun t => stair b (shift c (t + 1))) E τ) :
    HasDerivAt (bentX n c a b q₀ g T)
      (D + deriv g (stair b (shift c (τ + 1))) * E *
        stair (classBump n q₀) (shift c τ)) τ := by
  set y := stair b (shift c (τ + 1))
  have hw : DifferentiableAt ℝ (fun t => stair (classBump n q₀) (shift c t)) τ :=
    (((contDiff_stair _).differentiable (by simp)) _).comp τ (hasDerivAt_shift c τ).differentiableAt
  have hs : DifferentiableAt ℝ (fun t => stair a (shift c t)) τ :=
    (((contDiff_stair _).differentiable (by simp)) _).comp τ (hasDerivAt_shift c τ).differentiableAt
  have hd := hs.hasDerivAt.add (hw.hasDerivAt.const_mul (T + g y))
  have e : D = deriv (fun t => stair a (shift c t)) τ +
      (T + g y) * deriv (fun t => stair (classBump n q₀) (shift c t)) τ := by
    refine hD.unique (hd.congr_of_eventuallyEq ?_)
    exact Filter.Eventually.of_forall fun t => stair_pass ..
  have hgY := ((hg y).hasDerivAt.comp τ hE).const_add T
  have h := hs.hasDerivAt.add (hgY.mul hw.hasDerivAt)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => rfl)).congr_deriv ?_
  rw [e]
  simp only [Function.comp_apply, y]
  ring

/-- The velocity of a rounded staircase inside a window has the sign of its step. -/
theorem exists_hasDerivAt_nonneg (f : ℤ → ℝ) (c : ℝ) {K : ℝ} (hc : IsSmall K c)
    (h₁ : 2 * (q : ℝ) < shift c τ) (h₂ : shift c τ < 2 * q + 3) :
    ∃ D, HasDerivAt (fun t => stair f (shift c t)) D τ ∧ 0 ≤ (f (q + 1) - f q) * D := by
  refine ⟨_, (hasDerivAt_stair f h₁ h₂).comp τ (hasDerivAt_shift c τ), ?_⟩
  have hmono : Monotone smoothTransition := by
    intro u v huv
    rcases le_or_gt v 1 with hv | hv
    · exact smoothTransition_mono huv hv
    · rw [smoothTransition.one_of_one_le hv.le]
      exact smoothTransition.le_one u
  have h0 : 0 ≤ deriv smoothTransition (shift c τ - 2 * q - 1) := hmono.deriv_nonneg
  nlinarith [mul_nonneg (mul_nonneg (mul_self_nonneg (f (q + 1) - f q)) h0)
    (deriv_shift_pos hc τ).le]

/-- Two velocities which do not turn back give a nonzero combination. -/
theorem add_mul_ne_zero {D E γ A B : ℝ} (hD : 0 ≤ A * D) (hE : 0 ≤ B * E) (hγ : 0 ≤ γ * (B * A))
    (hA : A ≠ 0) (hB : B ≠ 0) (h : D ≠ 0 ∨ E ≠ 0 ∧ γ ≠ 0) : D + γ * E ≠ 0 := by
  intro h0
  have h1 : 0 ≤ γ * (B * A) * (B * E) := mul_nonneg hγ hE
  have h2 : A * D * (B * B) = -(γ * (B * A) * (B * E)) := by
    linear_combination (A * B * B) * h0
  have h3 : A * D * (B * B) = 0 :=
    le_antisymm (by linarith) (mul_nonneg hD (mul_self_nonneg B))
  have hD0 : D = 0 := by simpa [hA, hB] using h3
  rcases h with h | ⟨h, h'⟩
  · exact h hD0
  · rw [hD0, zero_add] at h0
    exact mul_ne_zero h' h h0

/-- A staircase whose three values at a vertical part and next to it vanish is zero there. -/
theorem stair_eq_zero {f : ℤ → ℝ} {x : ℝ} (h₀ : f (p - 1) = 0) (h₁ : f p = 0) (h₂ : f (p + 1) = 0)
    (hx₁ : 2 * (p : ℝ) - 2 ≤ x) (hx₂ : x ≤ 2 * p + 3) : stair f x = 0 := by
  rcases le_or_gt (2 * (p : ℝ)) x with hx | hx
  · rw [stair_eq f hx hx₂, h₁, h₂]
    ring
  · rw [stair_eq f (q := p - 1) (by push_cast; linarith) (by push_cast; linarith),
      sub_add_cancel, h₀, h₁]
    ring

/-- Near the upper end of a vertical part the other staircase has left the step before. -/
theorem two_mul_lt_shift (hb : ∀ r, |b (r + 1) - b r| ≤ K) (hb2 : 2 ≤ |b (p + 1) - b p|)
    (hc : IsSmall K c) (hσ : σ ∈ Icc (2 * (p : ℝ)) (2 * p + 1))
    (hnear : |stair b (shift c (σ + 1)) - b (p + 1)| < 3 / 4) : 2 * (p : ℝ) < shift c σ := by
  by_contra hle
  have hsum : shift c σ + shift c (σ + 1) = 2 * σ + 1 := by
    simp only [shift, show π * (σ + 1) = π * σ + π by ring, Real.cos_add_pi]
    ring
  have hbs := abs_le.1 (abs_shift_sub_le hc.1 (σ + 1))
  obtain ⟨eb, -, -⟩ := eq_moving (a := b) (q := p) hc
    (⟨by linarith [hσ.1], by linarith [hσ.2]⟩ : σ + 1 ∈ Icc (2 * (p : ℝ) + 1) (2 * p + 2))
  have hS := smoothTransition_mono (u := shift c (σ + 1) - 2 * p - 1) (v := 2 * c)
    (by linarith [not_lt.1 hle]) (by linarith [hc.2.1])
  have hy1 : |stair b (shift c (σ + 1)) - b p| ≤ 1 / 4 := by
    rw [eb, add_sub_cancel_left, abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
    nlinarith [mul_le_mul (hb p) hS (smoothTransition.nonneg _)
      ((abs_nonneg _).trans (hb p)), hc.2.2]
  have := abs_sub_le (b (p + 1)) (stair b (shift c (σ + 1))) (b p)
  rw [abs_sub_comm (b (p + 1)) (stair b (shift c (σ + 1)))] at this
  linarith

/-- Near the lower end of a vertical part the other staircase has not begun the next step. -/
theorem shift_lt_two_mul_add_one (hb : ∀ r, |b (r + 1) - b r| ≤ K)
    (hb2 : 2 ≤ |b (p + 1) - b p|) (hc : IsSmall K c) (hσ : σ ∈ Icc (2 * (p : ℝ)) (2 * p + 1))
    (hnear : |stair b (shift c (σ + 1)) - b p| < 3 / 4) : shift c σ < 2 * (p : ℝ) + 1 := by
  by_contra hle
  have hsum : shift c σ + shift c (σ + 1) = 2 * σ + 1 := by
    simp only [shift, show π * (σ + 1) = π * σ + π by ring, Real.cos_add_pi]
    ring
  have hbs := abs_le.1 (abs_shift_sub_le hc.1 (σ + 1))
  obtain ⟨eb, -, -⟩ := eq_moving (a := b) (q := p) hc
    (⟨by linarith [hσ.1], by linarith [hσ.2]⟩ : σ + 1 ∈ Icc (2 * (p : ℝ) + 1) (2 * p + 2))
  have hS := smoothTransition_mono (u := 1 - (shift c (σ + 1) - 2 * p - 1)) (v := 2 * c)
    (by linarith [not_lt.1 hle]) (by linarith [hc.2.1])
  have hy1 : |stair b (shift c (σ + 1)) - b (p + 1)| ≤ 1 / 4 := by
    rw [eb, show ∀ x : ℝ, b p + (b (p + 1) - b p) * x - b (p + 1) =
        -((b (p + 1) - b p) * (1 - x)) from fun x => by ring, abs_neg, abs_mul,
      ← smoothTransition_one_sub, abs_of_nonneg (smoothTransition.nonneg _)]
    nlinarith [mul_le_mul (hb p) hS (smoothTransition.nonneg _)
      ((abs_nonneg _).trans (hb p)), hc.2.2]
  have := abs_sub_le (b (p + 1)) (stair b (shift c (σ + 1))) (b p)
  rw [abs_sub_comm (b (p + 1)) (stair b (shift c (σ + 1)))] at this
  linarith

/-- Steps of at least six keep their direction under a displacement of at most two. -/
theorem IsPassing.step_pass_pos (h : IsPassing n K a b q₀ q₁) {d : ℝ} (hd : |d| ≤ 2) (q : ℤ) :
    0 < (a (q + 1) - a q) * (pass n a q₀ d (q + 1) - pass n a q₀ d q) := by
  obtain ⟨e₁, e₂⟩ := abs_le.1 ((abs_pass_sub_le n a q₀ d (q + 1) q).trans hd)
  rcases le_abs.1 (h.step_fst q).1 with e | e
  · exact mul_pos (by linarith) (by linarith)
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

/-- A value near a height far from both ends of a vertical part lies between these ends. -/
theorem strictly_of_far (hb : ∀ r, |b (r + 1) - b r| ≤ K) (hc : IsSmall K c)
    (hτ : τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1)) (h₁ : 3 / 4 ≤ |stair b (shift c (τ + 1)) - b q|)
    (h₂ : 3 / 4 ≤ |stair b (shift c (τ + 1)) - b (q + 1)|) {e : ℝ}
    (he : |stair b (shift c (τ + 1)) - e| < 3 / 4) : Strictly e (b q) (b (q + 1)) := by
  obtain ⟨eτ, -, -⟩ := eq_moving (a := b) (q := q) hc
    (⟨by linarith [hτ.1], by linarith [hτ.2]⟩ : τ + 1 ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2))
  obtain ⟨l, l'⟩ := abs_lt.1 he
  have S0 := smoothTransition.nonneg (shift c (τ + 1) - 2 * q - 1)
  have S1 := smoothTransition.le_one (shift c (τ + 1) - 2 * q - 1)
  have hK : 0 ≤ K := (abs_nonneg _).trans (hb q)
  rcases le_total (b q) (b (q + 1)) with g' | g'
  · left
    rw [abs_of_nonneg (by nlinarith)] at h₁
    rw [abs_of_nonpos (by nlinarith)] at h₂
    exact ⟨by linarith, by linarith⟩
  · right
    rw [abs_of_nonpos (by nlinarith)] at h₁
    rw [abs_of_nonneg (by nlinarith)] at h₂
    exact ⟨by linarith, by linarith⟩

/-- The bend factor at a point next to the part `j`, as seen from the part `i`. -/
theorem IsPassing.bump_factor (h : IsPassing n K a b q₀ q₁) (hc : IsSmall K c)
    (hij : i = q₁ ∧ j = q₀ ∨ i = q₀ ∧ j = q₁) (hq : (n : ℤ) ∣ q - i) (hp : (n : ℤ) ∣ p - j)
    (hσ : σ ∈ Icc (2 * (p : ℝ) - 1) (2 * p + 2)) :
    0 ≤ (if j = q₀ then (1 : ℝ) else -1) *
        (stair (classBump n q₀) (shift c σ) - classBump n q₀ q) ∧
      (σ ∈ Icc (2 * (p : ℝ)) (2 * p + 1) →
        stair (classBump n q₀) (shift c σ) - classBump n q₀ q ≠ 0) := by
  have key : ∀ u v w : ℤ, (n : ℤ) ∣ u - v → ((n : ℤ) ∣ u - w ↔ (n : ℤ) ∣ v - w) := fun u v w e => by
    rw [show u - w = (u - v) + (v - w) by ring, dvd_add_right e]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hi0 : classBump n j q = 0 :=
      classBump_of_not_dvd fun e => h.not_dvd ((key q i j hq).1 e)
    rw [if_pos rfl, hi0, sub_zero, one_mul]
    refine ⟨?_, fun hσ' h0 => ?_⟩
    · obtain ⟨r, hr₁, hr₂⟩ : ∃ r : ℤ, 2 * (r : ℝ) ≤ shift c σ ∧ shift c σ ≤ 2 * r + 3 := by
        refine ⟨⌊shift c σ / 2⌋, ?_, ?_⟩
        · linarith [Int.floor_le (shift c σ / 2)]
        · linarith [Int.lt_floor_add_one (shift c σ / 2)]
      rw [stair_eq _ hr₁ hr₂]
      nlinarith [classBump_mem n j r, classBump_mem n j (r + 1), (classBump_mem n j r).1,
        (classBump_mem n j (r + 1)).1, smoothTransition.nonneg (shift c σ - 2 * r - 1),
        smoothTransition.le_one (shift c σ - 2 * r - 1)]
    · have hK : ∀ r, |classBump n j (r + 1) - classBump n j r| ≤ K := fun r =>
        (abs_le.2 ⟨by linarith [(classBump_mem n j (r + 1)).1, (classBump_mem n j r).2],
          by linarith [(classBump_mem n j (r + 1)).2, (classBump_mem n j r).1]⟩ : _ ≤ (1 : ℝ)).trans
          (by linarith [(h.step_fst r).1, (h.step_fst r).2])
      have := Grid.RoundStair.abs_sub_le hK hc hσ'
      rw [classBump_of_dvd hp, h0] at this
      norm_num at this
  · have hne : j ≠ i := fun e => h.not_dvd (by rw [e, sub_self]; exact dvd_zero _)
    rw [if_neg hne, classBump_of_dvd hq]
    have h₀ : classBump n i (p - 1) = 0 := classBump_of_not_dvd fun e => h.not_dvd_succ <| by
      rw [key (p - 1) (j - 1) i (by simpa using hp)] at e
      rw [show j - (i + 1) = j - 1 - i by ring]
      exact e
    have h₁ : classBump n i p = 0 := classBump_of_not_dvd fun e => h.not_dvd ((key p j i hp).1 e)
    have h₂ : classBump n i (p + 1) = 0 := classBump_of_not_dvd fun e => h.swap.not_dvd_succ <| by
      rw [key (p + 1) (j + 1) i (by simpa using hp)] at e
      rw [dvd_sub_comm]
      exact e
    have hb := abs_le.1 (abs_shift_sub_le hc.1 σ)
    rw [stair_eq_zero h₀ h₁ h₂ (by linarith [hσ.1, hc.2.1]) (by linarith [hσ.2, hc.2.1])]
    exact ⟨by norm_num, fun _ => by norm_num⟩

/-- **The velocities at a meeting of the two parts.**  The first point rests in its displacement;
the combination of the velocities of the second that measures transversality vanishes only where
both points rest and the slope of the bend is zero. -/
theorem IsPairMeet.slope (h : IsPassing n K a b q₀ q₁) (hB : IsBend a b q₀ q₁ g)
    (hc : IsSmall K c) (hc' : 0 < c) {d : ℝ} (hd : |d| ≤ 2)
    (hij : i = q₁ ∧ j = q₀ ∨ i = q₀ ∧ j = q₁) (hm : IsPairMeet n c b i j τ σ)
    (hx : stair (pass n a q₀ d) (shift c τ) = stair (pass n a q₀ d) (shift c σ))
    (hy : stair b (shift c (τ + 1)) = stair b (shift c (σ + 1))) :
    ∃ E D E' : ℝ, E ≠ 0 ∧ HasDerivAt (fun t => stair b (shift c (t + 1))) E τ ∧
      HasDerivAt (fun t => stair (pass n a q₀ d) (shift c t)) 0 τ ∧
      HasDerivAt (fun t => stair (pass n a q₀ d) (shift c t)) D σ ∧
      HasDerivAt (fun t => stair b (shift c (t + 1))) E' σ ∧
      (D + deriv g (stair b (shift c (τ + 1))) * E' *
          (stair (classBump n q₀) (shift c σ) - stair (classBump n q₀) (shift c τ)) = 0 →
        deriv g (stair b (shift c (τ + 1))) = 0 ∧ ∃ p : ℤ, (n : ℤ) ∣ p - j ∧
          σ ∈ Icc (2 * (p : ℝ)) (2 * p + 1) ∧ 3 / 4 ≤ |stair b (shift c (σ + 1)) - b p| ∧
          3 / 4 ≤ |stair b (shift c (σ + 1)) - b (p + 1)|) := by
  obtain ⟨q, p, hq, hp, hτ, hσ, f₁, f₂, -⟩ := hm
  set A := pass n a q₀ d with hA₀
  set y := stair b (shift c (τ + 1)) with hy₀
  have ha := fun r => (h.step_pass hd r).2
  have hb := fun r => (h.step_snd r).2
  have hbne : ∀ r, b (r + 1) ≠ b r := fun r =>
    sub_ne_zero.1 (abs_pos.1 (two_pos.trans_le (h.step_snd r).1))
  obtain ⟨rA, dA, -⟩ := eq_of_moving_near (a := A) hb hc hτ f₁ f₂
  obtain ⟨rw', -, -⟩ := eq_of_moving_near (a := classBump n q₀) hb hc hτ f₁ f₂
  have hτ' : τ + 1 ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  obtain ⟨E, hE, hE'⟩ := exists_hasDerivAt_moving hc hc' (hbne q) hτ'
  -- the end of the part of `σ` at this height lies between the ends of the part of `τ`
  have inside : ∀ r, |y - b r| < 3 / 4 → Strictly (b r) (b q) (b (q + 1)) := fun r hr =>
    strictly_of_far hb hc hτ f₁ f₂ hr
  -- the signs at the two ends
  have key : ∀ u v, (n : ℤ) ∣ u - v → a u = a v ∧ b u = b v := fun u v e =>
    ⟨IsPassing.congr_of_dvd h.periodic_fst e, IsPassing.congr_of_dvd h.periodic_snd e⟩
  set κ : ℝ := if j = q₀ then 1 else -1 with hκ
  have hs : (|y - b (p + 1)| < 3 / 4 →
        0 < κ * deriv g y * ((b (p + 1) - b p) * (a (p + 1) - a p))) ∧
      (|y - b p| < 3 / 4 → 0 < κ * deriv g y * ((b (p + 1) - b p) * (a p - a (p - 1)))) := by
    have hne : q₁ ≠ q₀ := fun e => h.not_dvd (by rw [e, sub_self]; exact dvd_zero _)
    have hS : HasSigns a b g j i κ := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hκ, if_pos rfl]; exact hB.signs_fst
      · rw [hκ, if_neg hne]; exact hB.signs_snd
    have e0 := key p j hp
    have e1 := key (p + 1) (j + 1) (by simpa using hp)
    have e2 := key (p - 1) (j - 1) (by simpa using hp)
    have i0 := key q i hq
    have i1 := key (q + 1) (i + 1) (by simpa using hq)
    refine ⟨fun hr => ?_, fun hr => ?_⟩
    · have := inside _ hr
      rw [e1.2, i0.2, i1.2] at this
      rw [e1.1, e0.1, e1.2, e0.2]
      exact hS.1 this y (by rwa [← e1.2])
    · have := inside _ hr
      rw [e0.2, i0.2, i1.2] at this
      rw [e0.1, e2.1, e1.2, e0.2]
      exact hS.2 this y (by rwa [← e0.2])
  obtain ⟨hf₀, hf₁⟩ := h.bump_factor hc hij hq hp hσ
  set f := stair (classBump n q₀) (shift c σ) - classBump n q₀ q with hf
  -- the conclusion from the signs of one end
  have concl : ∀ {D E' r : ℝ}, (∃ u, 0 ≤ (A (u + 1) - A u) * D ∧ r = a (u + 1) - a u) →
      0 ≤ (b (p + 1) - b p) * E' → 0 < κ * deriv g y * ((b (p + 1) - b p) * r) →
      (D ≠ 0 ∨ E' ≠ 0 ∧ σ ∈ Icc (2 * (p : ℝ)) (2 * p + 1)) → D + deriv g y * E' * f ≠ 0 := by
    rintro D E' _ ⟨u, hD, rfl⟩ hE0 hs' hor
    have hpos := h.step_pass_pos hd u
    rw [mul_right_comm]
    have hD' : 0 ≤ (a (u + 1) - a u) * D := by
      have := mul_nonneg hpos.le hD
      have h2 : 0 < (A (u + 1) - A u) * (A (u + 1) - A u) :=
        mul_self_pos.2 (right_ne_zero_of_mul hpos.ne')
      nlinarith
    refine add_mul_ne_zero hD' hE0 ?_ (left_ne_zero_of_mul hpos.ne') (sub_ne_zero.2 (hbne p)) ?_
    · have hκ2 : κ * κ = 1 := by rw [hκ]; split <;> norm_num
      nlinarith [mul_nonneg hs'.le hf₀]
    · refine hor.imp id fun hh => ⟨hh.1, mul_ne_zero ?_ (hf₁ hh.2)⟩
      intro h0
      simp [h0] at hs'
  suffices hmain : ∃ D E', HasDerivAt (fun t => stair A (shift c t)) D σ ∧
      HasDerivAt (fun t => stair b (shift c (t + 1))) E' σ ∧ (D + deriv g y * E' * f = 0 →
        deriv g y = 0 ∧ ∃ p : ℤ, (n : ℤ) ∣ p - j ∧ σ ∈ Icc (2 * (p : ℝ)) (2 * p + 1) ∧
          3 / 4 ≤ |stair b (shift c (σ + 1)) - b p| ∧
          3 / 4 ≤ |stair b (shift c (σ + 1)) - b (p + 1)|) by
    obtain ⟨D, E', hD, hE₂, himp⟩ := hmain
    exact ⟨E, D, E', fun e => by simp [e] at hE', hE.comp_add_const τ 1, dA, hD, hE₂,
      fun h0 => himp (by rwa [hf, ← rw'])⟩
  have hmono := (strictMono_shift hc).monotone
  have hc0 := hc.1
  have hc8 := hc.2.1
  have hbs := abs_le.1 (abs_shift_sub_le hc0 σ)
  have hbs' := abs_le.1 (abs_shift_sub_le hc0 (σ + 1))
  -- a point of a horizontal part at the place of the part of `τ` is near its corner
  have hApq : |stair A (shift c σ) - A p| ≤ 2 := by
    rw [← hx, rA]
    have h1 := abs_pass_sub_le n a q₀ d q p
    have h2 : a q = a p := by
      rw [(key q i hq).1, (key p j hp).1]
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h.eq_fst, h.eq_fst.symm]
    rw [h2, sub_self, sub_zero] at h1
    exact h1.trans hd
  rcases le_or_gt σ (2 * (p : ℝ)) with hL | hL
  · -- the horizontal part before
    have hσ₁ : σ ∈ Icc (2 * ((p - 1 : ℤ) : ℝ) + 1) (2 * ((p - 1 : ℤ) : ℝ) + 2) :=
      ⟨by push_cast; linarith [hσ.1], by push_cast; linarith⟩
    have hAne : A (p - 1 + 1) ≠ A (p - 1) :=
      sub_ne_zero.1 (abs_pos.1 (four_pos.trans_le (h.step_pass hd _).1))
    obtain ⟨D, hD, hD'⟩ := exists_hasDerivAt_moving hc hc' hAne hσ₁
    obtain ⟨eσ, u₁, u₂⟩ := eq_moving (a := A) hc hσ₁
    rw [sub_add_cancel] at eσ hD' hAne
    have hstep := (h.step_pass hd (p - 1)).1
    rw [sub_add_cancel] at hstep
    have hu : 1 / 2 ≤ shift c σ - 2 * ((p - 1 : ℤ) : ℝ) - 1 := by
      by_contra hlt
      have hS := Real.smoothTransition_lt_half (not_le.1 hlt)
      rw [eσ, show A (p - 1) + (A p - A (p - 1)) * smoothTransition
          (shift c σ - 2 * ((p - 1 : ℤ) : ℝ) - 1) - A p = -((A p - A (p - 1)) *
          (1 - smoothTransition (shift c σ - 2 * ((p - 1 : ℤ) : ℝ) - 1))) by ring, abs_neg,
        abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - smoothTransition _)] at hApq
      nlinarith
    push_cast at hu
    obtain ⟨E', hE₂, hE₂'⟩ := exists_hasDerivAt_nonneg (q := p) b c hc (τ := σ + 1)
      (by linarith) (by linarith)
    have hnear : |y - b p| ≤ 1 / 4 := hy ▸ Grid.RoundStair.abs_sub_le hb hc
      (τ := σ + 1) ⟨by linarith, by linarith⟩
    refine ⟨D, E', hD, hE₂.comp_add_const σ 1, fun h0 => absurd h0 ?_⟩
    exact concl ⟨p - 1, by rw [sub_add_cancel]; exact hD'.le, rfl⟩ hE₂'
      (by simpa using hs.2 (hnear.trans_lt (by norm_num)))
      (Or.inl fun e => by simp [e] at hD')
  rcases le_or_gt σ (2 * (p : ℝ) + 1) with hM | hM
  · -- the vertical part
    have hσ₁ : σ ∈ Icc (2 * (p : ℝ)) (2 * p + 1) := ⟨hL.le, hM⟩
    obtain ⟨E', hE₂, hE₂'⟩ := exists_hasDerivAt_moving hc hc' (hbne p)
      (⟨by linarith, by linarith⟩ : σ + 1 ∈ Icc (2 * (p : ℝ) + 1) (2 * p + 2))
    have hE0 : E' ≠ 0 := fun e => by simp [e] at hE₂'
    have hsum : shift c σ + shift c (σ + 1) = 2 * σ + 1 := by
      simp only [shift, show π * (σ + 1) = π * σ + π by ring, Real.cos_add_pi]
      ring
    by_cases hfar : 3 / 4 ≤ |y - b p| ∧ 3 / 4 ≤ |y - b (p + 1)|
    · rw [hy] at hfar
      obtain ⟨-, dA', -⟩ := eq_of_moving_near (a := A) hb hc hσ₁ hfar.1 hfar.2
      refine ⟨0, E', dA', hE₂.comp_add_const σ 1, fun h0 => ⟨?_, p, hp, hσ₁, hfar.1, hfar.2⟩⟩
      simpa [hE0, hf₁ hσ₁] using h0
    by_cases hnear : |y - b (p + 1)| < 3 / 4
    · have h2p : 2 * (p : ℝ) < shift c σ :=
        two_mul_lt_shift hb (h.step_snd p).1 hc hσ₁ (hy ▸ hnear)
      obtain ⟨D, hD, hD'⟩ := exists_hasDerivAt_nonneg (q := p) A c hc (τ := σ) h2p
        (by linarith)
      refine ⟨D, E', hD, hE₂.comp_add_const σ 1, fun h0 => absurd h0 ?_⟩
      exact concl ⟨p, hD', rfl⟩ hE₂'.le (hs.1 hnear) (Or.inr ⟨hE0, hσ₁⟩)
    have hnear' : |y - b p| < 3 / 4 := by
      rcases not_and_or.1 hfar with g' | g'
      · exact not_le.1 g'
      · exact absurd (not_le.1 g') hnear
    have h2p : shift c σ < 2 * (p : ℝ) + 1 :=
      shift_lt_two_mul_add_one hb (h.step_snd p).1 hc hσ₁ (hy ▸ hnear')
    obtain ⟨D, hD, hD'⟩ := exists_hasDerivAt_nonneg (q := p - 1) A c hc (τ := σ)
      (by push_cast; linarith) (by push_cast; linarith)
    refine ⟨D, E', hD, hE₂.comp_add_const σ 1, fun h0 => absurd h0 ?_⟩
    exact concl ⟨p - 1, hD', rfl⟩ hE₂'.le (by simpa using hs.2 hnear') (Or.inr ⟨hE0, hσ₁⟩)
  · -- the horizontal part after
    have hσ₁ : σ ∈ Icc (2 * (p : ℝ) + 1) (2 * p + 2) := ⟨hM.le, hσ.2⟩
    have hAne : A (p + 1) ≠ A p :=
      sub_ne_zero.1 (abs_pos.1 (four_pos.trans_le (h.step_pass hd _).1))
    obtain ⟨D, hD, hD'⟩ := exists_hasDerivAt_moving hc hc' hAne hσ₁
    obtain ⟨eσ, u₁, u₂⟩ := eq_moving (a := A) hc hσ₁
    have hu : shift c σ - 2 * p - 1 ≤ 1 / 2 := by
      by_contra hlt
      have hS := Real.half_lt_smoothTransition (not_le.1 hlt)
      rw [eσ, add_sub_cancel_left, abs_mul, abs_of_nonneg (smoothTransition.nonneg _)] at hApq
      nlinarith [(h.step_pass hd p).1]
    obtain ⟨E', hE₂, hE₂'⟩ := exists_hasDerivAt_nonneg (q := p) b c hc (τ := σ + 1)
      (by linarith) (by linarith)
    have hnear : |y - b (p + 1)| ≤ 1 / 4 := hy ▸ Grid.RoundStair.abs_sub_le hb hc
      (τ := σ + 1) ⟨by push_cast; linarith, by push_cast; linarith [hσ.2]⟩
    refine ⟨D, E', hD, hE₂.comp_add_const σ 1, fun h0 => absurd h0 ?_⟩
    exact concl ⟨p, hD'.le, rfl⟩ hE₂' (hs.1 (hnear.trans_lt (by norm_num)))
      (Or.inl fun e => by simp [e] at hD')

end LowDimensionalTopology.GridPicture
