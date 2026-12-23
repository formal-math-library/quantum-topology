import Canon.Lemmas.TwoBridgeCover.Extends

/-!
# Changes of depth in the ball

A positive function on the unit sphere with values at most `1` marks a point on every ray of the
ball.  Two such functions that take the value `1` at the same points differ by a homeomorphism of
the ball that keeps every ray and fixes the boundary.  So it does not matter how deep a curve on
the sphere is pushed into the ball.

## Main results

* `Knot.TwoBridgeCover.exists_rayChange`
-/

open Metric Set Function

noncomputable section

namespace Knot.TwoBridgeCover

/-! ### The way along a ray -/

/-- The distance from the centre at the time `u` on the way along a ray from the centre to the
boundary that passes the distance `r` at the time `1` and arrives at the time `2`. -/
def rayRadius (r u : ℝ) : ℝ := min u 1 * r + max (u - 1) 0 * (1 - r)

variable {r u u' : ℝ}

/-- At the time `1` the distance is the given one. -/
theorem rayRadius_one : rayRadius r 1 = r := by simp [rayRadius]

/-- At the time `2` the way ends on the boundary. -/
theorem rayRadius_two : rayRadius r 2 = 1 := by norm_num [rayRadius]

/-- The way stays in the ball. -/
theorem rayRadius_mem_Icc (h0 : 0 < r) (h1 : r ≤ 1) (hu : u ∈ Icc (0 : ℝ) 2) :
    rayRadius r u ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hu0, hu2⟩ := hu
  unfold rayRadius
  rcases le_total u 1 with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
    constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left (by linarith)]
    constructor <;> nlinarith

/-- The way leaves the centre at once. -/
theorem rayRadius_eq_zero_iff (h0 : 0 < r) (h1 : r ≤ 1) : rayRadius r u = 0 ↔ u = 0 := by
  unfold rayRadius
  rcases le_total u 1 with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), zero_mul, add_zero, mul_eq_zero,
      or_iff_left h0.ne']
  · rw [min_eq_right h, max_eq_left (by linarith)]
    constructor <;> intro h' <;> nlinarith

/-- The way passes every distance once, unless it rests on the boundary from the time `1` on. -/
theorem rayRadius_eq_iff (h0 : 0 < r) (h1 : r ≤ 1) :
    rayRadius r u = rayRadius r u' ↔ u = u' ∨ r = 1 ∧ min u 1 = min u' 1 := by
  rcases h1.eq_or_lt with rfl | h1
  · simp only [rayRadius, mul_one, sub_self, mul_zero, add_zero, true_and]
    exact ⟨Or.inr, fun h => h.elim (fun h => by rw [h]) id⟩
  simp only [h1.ne, false_and, or_false]
  have hr : 0 < 1 - r := by linarith
  have hmono : StrictMono (rayRadius r) := fun a b hab => by
    unfold rayRadius
    rcases lt_or_ge a 1 with ha | ha
    · have h2 : min a 1 < min b 1 := by rw [min_eq_left ha.le]; exact lt_min hab ha
      have h3 : max (a - 1) 0 ≤ max (b - 1) 0 := max_le_max_right 0 (by linarith)
      nlinarith [mul_lt_mul_of_pos_right h2 h0, mul_le_mul_of_nonneg_right h3 hr.le]
    · rw [min_eq_right ha, min_eq_right (by linarith), max_eq_left (by linarith),
        max_eq_left (by linarith)]
      nlinarith
  exact hmono.injective.eq_iff

/-! ### The change of depth -/

variable {ρ ρ' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}

/-- Two positive functions on the sphere with values at most `1`, which take the value `1` at the
same points, differ by a homeomorphism of the ball that fixes the boundary and maps every ray to
itself. -/
theorem exists_rayChange (hρ : Continuous ρ) (hρ' : Continuous ρ') (h0 : ∀ q, 0 < ρ q)
    (h0' : ∀ q, 0 < ρ' q) (h1 : ∀ q, ρ q ≤ 1) (h1' : ∀ q, ρ' q ≤ 1)
    (h : ∀ q, ρ q = 1 ↔ ρ' q = 1) :
    ∃ φ : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
        closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (∀ q, φ (toBall q) = toBall q) ∧
        ∀ (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x, x.1 = ρ q • q.1 →
          (φ x).1 = ρ' q • q.1 := by
  have hmem : ∀ {σ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}, (∀ q, 0 < σ q) →
      (∀ q, σ q ≤ 1) → ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (0 : ℝ) 2,
      rayRadius (σ z.1) z.2 • z.1.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    intro σ hσ hσ' z
    obtain ⟨h2, h3⟩ := rayRadius_mem_Icc (hσ z.1) (hσ' z.1) z.2.2
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 z.1.2, mul_one,
      Real.norm_of_nonneg h2]
    exact h3
  have hcont : ∀ {σ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}, Continuous σ →
      Continuous fun z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (0 : ℝ) 2 =>
        rayRadius (σ z.1) z.2 • z.1.1 := by
    intro σ hσ
    unfold rayRadius
    fun_prop
  set p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (0 : ℝ) 2 →
    closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun z => ⟨_, hmem h0 h1 z⟩ with hp
  set p' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (0 : ℝ) 2 →
    closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun z => ⟨_, hmem h0' h1' z⟩ with hp'
  have hpc : Continuous p := (hcont hρ).subtype_mk _
  have hpc' : Continuous p' := (hcont hρ').subtype_mk _
  -- which points of the ways coincide does not depend on the marks
  have hfib : ∀ {σ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}, (∀ q, 0 < σ q) →
      (∀ q, σ q ≤ 1) → ∀ z w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (0 : ℝ) 2,
      rayRadius (σ z.1) z.2 • z.1.1 = rayRadius (σ w.1) w.2 • w.1.1 ↔
        (z.2 : ℝ) = 0 ∧ (w.2 : ℝ) = 0 ∨ z.1 = w.1 ∧ ((z.2 : ℝ) = w.2 ∨
          σ z.1 = 1 ∧ min (z.2 : ℝ) 1 = min (w.2 : ℝ) 1) := by
    rintro σ hσ hσ' ⟨q, u, hu⟩ ⟨q', u', hu'⟩
    simp only
    constructor
    · intro e
      have hn := congrArg norm e
      rw [norm_smul, norm_smul, mem_sphere_zero_iff_norm.1 q.2, mem_sphere_zero_iff_norm.1 q'.2,
        mul_one, mul_one, Real.norm_of_nonneg (rayRadius_mem_Icc (hσ q) (hσ' q) hu).1,
        Real.norm_of_nonneg (rayRadius_mem_Icc (hσ q') (hσ' q') hu').1] at hn
      by_cases hz : rayRadius (σ q) u = 0
      · exact Or.inl ⟨(rayRadius_eq_zero_iff (hσ q) (hσ' q)).1 hz,
          (rayRadius_eq_zero_iff (hσ q') (hσ' q')).1 (hn ▸ hz)⟩
      · rw [← hn] at e
        obtain rfl : q = q' := Subtype.ext (smul_right_injective _ hz e)
        exact Or.inr ⟨rfl, (rayRadius_eq_iff (hσ q) (hσ' q)).1 hn⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, e⟩)
      · rw [(rayRadius_eq_zero_iff (hσ q) (hσ' q)).2 rfl,
          (rayRadius_eq_zero_iff (hσ q') (hσ' q')).2 rfl, zero_smul, zero_smul]
      · rw [(rayRadius_eq_iff (hσ q) (hσ' q)).2 e]
  have hpp : ∀ z w, p z = p w ↔ p' z = p' w := fun z w => by
    simp only [hp, hp', Subtype.mk.injEq, hfib h0 h1, hfib h0' h1', h]
  have hsurj : ∀ {σ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}, (∀ q, 0 < σ q) →
      (∀ q, σ q ≤ 1) → ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∃ z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (0 : ℝ) 2,
        rayRadius (σ z.1) z.2 • z.1.1 = x := by
    intro σ hσ hσ' x hx
    rw [mem_closedBall_zero_iff] at hx
    obtain ⟨q, hq⟩ : ∃ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖x‖ • q.1 = x := by
      rcases eq_or_ne x 0 with rfl | hx0
      · obtain ⟨q, hq⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 3)))).2
          zero_le_one
        exact ⟨⟨q, hq⟩, by simp⟩
      · exact ⟨⟨‖x‖⁻¹ • x, by simp [norm_smul, hx0]⟩, by
          simp [smul_smul, hx0]⟩
    obtain ⟨u, hu, e⟩ : ‖x‖ ∈ rayRadius (σ q) '' Icc 0 2 := by
      refine intermediate_value_Icc zero_le_two ?_ ⟨?_, ?_⟩
      · unfold rayRadius
        fun_prop
      · rw [(rayRadius_eq_zero_iff (hσ q) (hσ' q)).2 rfl]
        exact norm_nonneg x
      · rw [rayRadius_two]
        exact hx
    exact ⟨(q, ⟨u, hu⟩), by rw [← hq]; simp only [e, hq]⟩
  have hps : Surjective p := fun x => by
    obtain ⟨z, hz⟩ := hsurj h0 h1 x.1 x.2
    exact ⟨z, Subtype.ext hz⟩
  choose sec hsec using hps
  set g : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun x => p' (sec x)
  have hg : ∀ z, g (p z) = p' z := fun z => (hpp _ _).1 (hsec _)
  have hgc : Continuous g := by
    refine (hpc.isClosedMap.isQuotientMap hpc fun x => ⟨_, hsec x⟩).continuous_iff.2 ?_
    exact hpc'.congr fun z => (hg z).symm
  have hgb : Bijective g := by
    refine ⟨fun x x' e => by rw [← hsec x, ← hsec x', (hpp _ _).2 e], fun x => ?_⟩
    obtain ⟨z, hz⟩ := hsurj h0' h1' x.1 x.2
    exact ⟨p z, (hg z).trans (Subtype.ext hz)⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgb) hgc, fun q => ?_,
    fun q x hx => ?_⟩
  · have h2 : toBall q = p (q, ⟨2, by norm_num⟩) := Subtype.ext (by simp [hp, toBall, rayRadius_two])
    change g _ = _
    rw [h2, hg]
    exact Subtype.ext (by simp [hp, hp', rayRadius_two])
  · have h2 : x = p (q, ⟨1, by norm_num⟩) := Subtype.ext (by simp [hp, hx, rayRadius_one])
    change (g _).1 = _
    rw [h2, hg]
    simp [hp', rayRadius_one]

end Knot.TwoBridgeCover
