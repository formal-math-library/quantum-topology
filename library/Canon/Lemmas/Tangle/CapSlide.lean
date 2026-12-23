/-
The slide of a cap past a crossing: a strand that passes under the left leg of a cap can be
moved to pass under its right leg, and likewise for a strand that passes over (Turaev's moves
`T5` and `T5'` of Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, §1.7.7).
-/
import Canon.Lemmas.Tangle.CarrierReparam
import Canon.Lemmas.Tangle.FramedRound
import Canon.Lemmas.Tangle.Zigzag

/-!
# A cap slides past a crossing

## Main definitions

* `TangleB.Curve.slideCapArc e s`, `TangleB.Curve.slideThruArc e s`: an arc with one maximum whose
  legs stand on the bottom line, and a strand from the bottom line to the top line that crosses
  one of the legs; the parameter `s` moves the crossing from the left leg, at `s = 0`, to the
  right leg, at `s = 1`.
* `TangleB.capSlide pos s hs`: the tangle of these two arcs.

## Main results

* `TangleB.isProduct_capSlide_zero`, `TangleB.isProduct_capSlide_one`: the first and the last of
  these tangles are products of a cap beside a strand on top of a crossing beside a strand.
* `TangleB.freeEndIsotopic_of_isProduct_capSlide`: the relation
  `(id ⊗ max) · (X ⊗ id) = (max ⊗ id) · (id ⊗ X⁻¹)` for both crossings `X`.
-/

open Set
open scoped ContDiff

namespace TangleB

namespace Curve

/-! ### The two arcs -/

/-- An arc in three storeys of height `1`, run at unit speed through each: it rises from
`(1/2, 0, 0)`, bends over at the height `3/2` and comes down to `(5/2, 0, 0)`. At `s = 0` it
moves to the right by `1` in the first storey, passing at `y = e / 4`, bends over between
`x = 3/2` and `x = 5/2`, and comes down vertically; at `s = 1` it rises vertically, bends over
between `x = 1/2` and `x = 3/2`, and moves to the right by `1` in the last storey, passing at
`y = e / 4`. In between, the arc is pushed to the side of the sign of `e` everywhere. -/
noncomputable def slideCapArc (e s τ : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + smoothStep (τ - 1) + ((1 - s) * smoothStep τ + s * smoothStep (τ - 2)),
    e * ((1 - s) * (smoothStep τ * (1 - smoothStep τ)) +
      s * (smoothStep (τ - 2) * (1 - smoothStep (τ - 2))) + s * (1 - s) * (τ * (3 - τ))),
    1 + smoothHump (τ - 1))

/-- A strand parametrised by its height, from `(3/2, 0, 0)` to the height `2`: in the first
storey it moves sideways by `2 s - 1`, to the left at `s = 0` and to the right at `s = 1`,
passing on the side of the sign of `-e`, and above it is vertical. In between, the strand is
pushed to the side of the sign of `-e` everywhere. -/
noncomputable def slideThruArc (e s u : ℝ) : ℝ × ℝ × ℝ :=
  (3 / 2 + (2 * s - 1) * smoothStep u,
    -e * (smoothStep u * (1 - smoothStep u) + s * (1 - s) * (u * (2 - u))), u)

/-- The arc with a maximum is smooth in the parameter of the slide and the time together. -/
theorem slideCapArc_contDiff (e : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => slideCapArc e p.1 (3 * p.2) := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 := contDiff_fst
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ => 3 * p.2 := contDiff_const.mul contDiff_snd
  have h0 : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothStep (3 * p.2) := smoothStep_contDiff.comp ht
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothStep (3 * p.2 - 1) :=
    smoothStep_contDiff.comp (ht.sub contDiff_const)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothStep (3 * p.2 - 2) :=
    smoothStep_contDiff.comp (ht.sub contDiff_const)
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothHump (3 * p.2 - 1) :=
    smoothHump_contDiff.comp (ht.sub contDiff_const)
  exact ((contDiff_const.add h1).add (((contDiff_const.sub hs).mul h0).add (hs.mul h2))).prodMk
    ((contDiff_const.mul ((((contDiff_const.sub hs).mul (h0.mul (contDiff_const.sub h0))).add
      (hs.mul (h2.mul (contDiff_const.sub h2)))).add
        ((hs.mul (contDiff_const.sub hs)).mul (ht.mul (contDiff_const.sub ht))))).prodMk
      (contDiff_const.add h3))

/-- The strand is smooth in the parameter of the slide and the time together. -/
theorem slideThruArc_contDiff (e : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => slideThruArc e p.1 (2 * p.2) := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 := contDiff_fst
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * p.2 := contDiff_const.mul contDiff_snd
  have h0 : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothStep (2 * p.2) := smoothStep_contDiff.comp ht
  exact (contDiff_const.add (((contDiff_const.mul hs).sub contDiff_const).mul h0)).prodMk
    ((contDiff_const.mul ((h0.mul (contDiff_const.sub h0)).add
      ((hs.mul (contDiff_const.sub hs)).mul (ht.mul (contDiff_const.sub ht))))).prodMk ht)

/-- Each arc with a maximum is smooth. -/
theorem slideCapArc_contDiff_right (e s : ℝ) :
    ContDiff ℝ ∞ fun t : ℝ => slideCapArc e s (3 * t) :=
  (slideCapArc_contDiff e).comp (contDiff_const.prodMk contDiff_id)

/-- Each strand is smooth. -/
theorem slideThruArc_contDiff_right (e s : ℝ) :
    ContDiff ℝ ∞ fun t : ℝ => slideThruArc e s (2 * t) :=
  (slideThruArc_contDiff e).comp (contDiff_const.prodMk contDiff_id)

/-- The arc with a maximum is regular. -/
theorem slideCapArc_deriv_ne_zero (e : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    deriv (fun t : ℝ => slideCapArc e s (3 * t)) t ≠ 0 := by
  have hγ : DifferentiableAt ℝ (fun t : ℝ => slideCapArc e s (3 * t)) t :=
    (slideCapArc_contDiff_right e s).differentiable (by simp) t
  intro h
  have hx : deriv (fun t : ℝ => (slideCapArc e s (3 * t)).1) t = 0 := by
    rw [← deriv_fst hγ, h]
    rfl
  have hz : deriv (fun t : ℝ => (slideCapArc e s (3 * t)).2.2) t = 0 := by
    rw [← deriv_snd_snd hγ, h]
    rfl
  have d0 : HasDerivAt (fun t : ℝ => smoothStep (3 * t)) (deriv smoothStep (3 * t) * 3) t := by
    have h1 : HasDerivAt (fun t : ℝ => 3 * t) 3 t := by simpa using (hasDerivAt_id t).const_mul 3
    exact (smoothStep_differentiableAt _).hasDerivAt.comp t h1
  have dσ : ∀ c : ℝ, HasDerivAt (fun t : ℝ => smoothStep (3 * t - c))
      (deriv smoothStep (3 * t - c) * 3) t := fun c => by
    have h1 : HasDerivAt (fun t : ℝ => 3 * t - c) 3 t := by
      simpa using ((hasDerivAt_id t).const_mul 3).sub_const c
    exact (smoothStep_differentiableAt _).hasDerivAt.comp t h1
  have dh : HasDerivAt (fun t : ℝ => smoothHump (3 * t - 1))
      (deriv smoothHump (3 * t - 1) * 3) t := by
    have h1 : HasDerivAt (fun t : ℝ => 3 * t - 1) 3 t := by
      simpa using ((hasDerivAt_id t).const_mul 3).sub_const 1
    exact (smoothHump_hasDerivAt _).differentiableAt.hasDerivAt.comp t h1
  have hX : HasDerivAt (fun t : ℝ => (slideCapArc e s (3 * t)).1)
      (deriv smoothStep (3 * t - 1) * 3 +
        ((1 - s) * (deriv smoothStep (3 * t) * 3) + s * (deriv smoothStep (3 * t - 2) * 3))) t :=
    ((dσ 1).const_add (1 / 2)).add ((d0.const_mul (1 - s)).add ((dσ 2).const_mul s))
  have hZ : HasDerivAt (fun t : ℝ => (slideCapArc e s (3 * t)).2.2)
      (deriv smoothHump (3 * t - 1) * 3) t := dh.const_add 1
  rw [hX.deriv] at hx
  rw [hZ.deriv] at hz
  have a1 := deriv_smoothStep_nonneg (3 * t - 1)
  have a2 := mul_nonneg (sub_nonneg.2 hs.2) (deriv_smoothStep_nonneg (3 * t))
  have a3 := mul_nonneg hs.1 (deriv_smoothStep_nonneg (3 * t - 2))
  rcases deriv_smoothStep_or_smoothHump_ne_zero (3 * t - 1) with h1 | h1
  · have : 0 < deriv smoothStep (3 * t - 1) := lt_of_le_of_ne a1 (Ne.symm h1)
    nlinarith
  · exact h1 (by linarith)

/-- The strand is regular. -/
theorem slideThruArc_deriv_ne_zero (e s t : ℝ) :
    deriv (fun t : ℝ => slideThruArc e s (2 * t)) t ≠ 0 := by
  have hγ : DifferentiableAt ℝ (fun t : ℝ => slideThruArc e s (2 * t)) t :=
    (slideThruArc_contDiff_right e s).differentiable (by simp) t
  intro h
  have hz : deriv (fun t : ℝ => (slideThruArc e s (2 * t)).2.2) t = 0 := by
    rw [← deriv_snd_snd hγ, h]
    rfl
  have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
  have hZ : HasDerivAt (fun t : ℝ => (slideThruArc e s (2 * t)).2.2) 2 t := h2
  rw [hZ.deriv] at hz
  norm_num at hz

/-- The arc with a maximum does not meet itself. -/
theorem slideCapArc_injective (e : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {τ τ' : ℝ}
    (h : slideCapArc e s τ = slideCapArc e s τ') : τ = τ' := by
  have key : ∀ a b : ℝ, a ≤ b → slideCapArc e s a = slideCapArc e s b → a = b := by
    intro a b hab h
    have hx : 1 / 2 + smoothStep (a - 1) + ((1 - s) * smoothStep a + s * smoothStep (a - 2)) =
        1 / 2 + smoothStep (b - 1) + ((1 - s) * smoothStep b + s * smoothStep (b - 2)) :=
      congrArg Prod.fst h
    have hz : 1 + smoothHump (a - 1) = 1 + smoothHump (b - 1) :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
    have m1 : smoothStep (a - 1) ≤ smoothStep (b - 1) := smoothStep_monotone (by linarith)
    have m2 := mul_le_mul_of_nonneg_left (smoothStep_monotone hab) (sub_nonneg.2 hs.2)
    have m3 := mul_le_mul_of_nonneg_left
      (smoothStep_monotone (show a - 2 ≤ b - 2 by linarith)) hs.1
    have := smoothStep_smoothHump_injective (s := a - 1) (t := b - 1) (by linarith) (by linarith)
    linarith
  rcases le_total τ τ' with h' | h'
  · exact key τ τ' h' h
  · exact (key τ' τ h' h.symm).symm

/-- The strand does not meet itself. -/
theorem slideThruArc_injective (e s : ℝ) {u u' : ℝ}
    (h : slideThruArc e s u = slideThruArc e s u') : u = u' :=
  congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h

/-- A product `σ (1 - σ)` of values of the step vanishes only where the step is constant. -/
theorem smoothStep_mul_one_sub_eq_zero {t : ℝ} (h : smoothStep t * (1 - smoothStep t) = 0) :
    t ≤ 1 / 3 ∨ 2 / 3 ≤ t := by
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inl (smoothStep_eq_zero_iff.1 h)
  · exact Or.inr (smoothStep_eq_one_iff.1 (by linarith))

/-- The arc with a maximum and the strand are disjoint: where their projections cross, the arc
passes on the side of the sign of `e` and the strand on the other side. -/
theorem slideCapArc_ne_slideThruArc {e s τ u : ℝ} (he : e * e = 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (hτ : τ ∈ Icc (0 : ℝ) 3) (hu : u ∈ Icc (0 : ℝ) 2) :
    slideCapArc e s τ ≠ slideThruArc e s u := by
  intro h
  have hx : 1 / 2 + smoothStep (τ - 1) + ((1 - s) * smoothStep τ + s * smoothStep (τ - 2)) =
      3 / 2 + (2 * s - 1) * smoothStep u := congrArg Prod.fst h
  have hy : e * ((1 - s) * (smoothStep τ * (1 - smoothStep τ)) +
      s * (smoothStep (τ - 2) * (1 - smoothStep (τ - 2))) + s * (1 - s) * (τ * (3 - τ))) =
      -e * (smoothStep u * (1 - smoothStep u) + s * (1 - s) * (u * (2 - u))) :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have hz : 1 + smoothHump (τ - 1) = u := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  have p1 := mul_nonneg (sub_nonneg.2 hs.2) (smoothStep_mul_one_sub_nonneg τ)
  have p2 := mul_nonneg hs.1 (smoothStep_mul_one_sub_nonneg (τ - 2))
  have p3 := mul_nonneg (mul_nonneg hs.1 (sub_nonneg.2 hs.2))
    (mul_nonneg hτ.1 (sub_nonneg.2 hτ.2))
  have p4 := smoothStep_mul_one_sub_nonneg u
  have p5 := mul_nonneg (mul_nonneg hs.1 (sub_nonneg.2 hs.2))
    (mul_nonneg hu.1 (sub_nonneg.2 hu.2))
  have hsum : (1 - s) * (smoothStep τ * (1 - smoothStep τ)) +
      s * (smoothStep (τ - 2) * (1 - smoothStep (τ - 2))) + s * (1 - s) * (τ * (3 - τ)) +
      (smoothStep u * (1 - smoothStep u) + s * (1 - s) * (u * (2 - u))) = 0 := by
    have h2 := congrArg (fun r : ℝ => e * r) hy
    nlinarith
  have q1 : (1 - s) * (smoothStep τ * (1 - smoothStep τ)) = 0 := by linarith
  have q2 : s * (smoothStep (τ - 2) * (1 - smoothStep (τ - 2))) = 0 := by linarith
  have q3 : s * (1 - s) * (τ * (3 - τ)) = 0 := by linarith
  have q4 : smoothStep u * (1 - smoothStep u) = 0 := by linarith
  have q5 : s * (1 - s) * (u * (2 - u)) = 0 := by linarith
  have b1 := smoothStep_nonneg (τ - 1)
  have b2 := smoothStep_le_one (τ - 1)
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · -- the crossing is on the left leg
    have q1' : smoothStep τ * (1 - smoothStep τ) = 0 := by linarith
    rcases smoothStep_mul_one_sub_eq_zero q4 with hu' | hu'
    · rw [smoothStep_of_le hu'] at hx
      rcases smoothStep_mul_one_sub_eq_zero q1' with hτ' | hτ'
      · rw [smoothStep_of_le hτ', smoothStep_of_le (show τ - 1 ≤ 1 / 3 by linarith)] at hx
        norm_num at hx
      · rw [smoothStep_of_ge hτ'] at hx
        have h0 : smoothStep (τ - 1) = 0 := by linarith
        have h1 := smoothStep_eq_zero_iff.1 h0
        rw [smoothHump_of_le h1] at hz
        linarith
    · rw [smoothStep_of_ge hu'] at hx
      rcases smoothStep_mul_one_sub_eq_zero q1' with hτ' | hτ'
      · rw [smoothHump_of_le (show τ - 1 ≤ 1 / 3 by linarith)] at hz
        linarith
      · rw [smoothStep_of_ge hτ'] at hx
        linarith
  rcases eq_or_lt_of_le hs.2 with rfl | hs1
  · -- the crossing is on the right leg
    have q2' : smoothStep (τ - 2) * (1 - smoothStep (τ - 2)) = 0 := by linarith
    rcases smoothStep_mul_one_sub_eq_zero q4 with hu' | hu'
    · rw [smoothStep_of_le hu'] at hx
      rcases smoothStep_mul_one_sub_eq_zero q2' with hτ' | hτ'
      · rw [smoothStep_of_le hτ'] at hx
        have h0 : smoothStep (τ - 1) = 1 := by linarith
        have h1 := smoothStep_eq_one_iff.1 h0
        rw [smoothHump_of_ge h1] at hz
        linarith
      · rw [smoothStep_of_ge hτ', smoothStep_of_ge (show 2 / 3 ≤ τ - 1 by linarith)] at hx
        norm_num at hx
    · rw [smoothStep_of_ge hu'] at hx
      rcases smoothStep_mul_one_sub_eq_zero q2' with hτ' | hτ'
      · rw [smoothStep_of_le hτ'] at hx
        linarith
      · rw [smoothHump_of_ge (show 2 / 3 ≤ τ - 1 by linarith)] at hz
        linarith
  · -- in between, the arcs could only meet at their end points
    have hss : 0 < s * (1 - s) := mul_pos hs0 (sub_pos.2 hs1)
    have r1 : τ * (3 - τ) = 0 := by
      rcases mul_eq_zero.1 q3 with h | h
      · exact absurd h hss.ne'
      · exact h
    have r2 : u * (2 - u) = 0 := by
      rcases mul_eq_zero.1 q5 with h | h
      · exact absurd h hss.ne'
      · exact h
    have hu0 : u = 0 := by
      rcases mul_eq_zero.1 r2 with h | h
      · exact h
      · exfalso
        have hu2 : u = 2 := by linarith
        rcases mul_eq_zero.1 r1 with h' | h'
        · rw [h', smoothHump_of_le (show (0 : ℝ) - 1 ≤ 1 / 3 by norm_num)] at hz
          linarith
        · rw [show τ = 3 by linarith,
            smoothHump_of_ge (show 2 / 3 ≤ (3 : ℝ) - 1 by norm_num)] at hz
          linarith
    rw [hu0, smoothStep_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num)] at hx
    rcases mul_eq_zero.1 r1 with h' | h'
    · rw [h', smoothStep_of_le (show (0 : ℝ) - 1 ≤ 1 / 3 by norm_num),
        smoothStep_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num),
        smoothStep_of_le (show (0 : ℝ) - 2 ≤ 1 / 3 by norm_num)] at hx
      norm_num at hx
    · rw [show τ = 3 by linarith, smoothStep_of_ge (show 2 / 3 ≤ (3 : ℝ) - 1 by norm_num),
        smoothStep_of_ge (show 2 / 3 ≤ (3 : ℝ) by norm_num),
        smoothStep_of_ge (show 2 / 3 ≤ (3 : ℝ) - 2 by norm_num)] at hx
      norm_num at hx

/-- The hump stays between `-1` and `1` on the interval from `-1` to `2`. -/
theorem smoothHump_mem_Ioo {v : ℝ} (hv : v ∈ Ioo (-1 : ℝ) 2) : smoothHump v ∈ Ioo (-1 : ℝ) 1 := by
  rcases le_or_gt v (1 / 3) with h | h
  · rw [smoothHump_of_le h]
    exact ⟨hv.1, by linarith⟩
  rcases le_or_gt (2 / 3) v with h' | h'
  · rw [smoothHump_of_ge h']
    exact ⟨by linarith [hv.2], by linarith⟩
  · exact ⟨by linarith [smoothHump_pos (show 0 < v by linarith) (show v < 1 by linarith)],
      smoothHump_lt_one (by linarith) (by linarith)⟩

/-- Between its end points the arc with a maximum lies in the open box of width `3` and height
`2`. -/
theorem slideCapArc_mem_openBox {e s τ : ℝ} (he : e * e = 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (hτ : τ ∈ Ioo (0 : ℝ) 3) : slideCapArc e s τ ∈ openBox 3 2 := by
  have a1 := smoothStep_nonneg (τ - 1)
  have a2 := smoothStep_le_one (τ - 1)
  have a3 := mul_nonneg (sub_nonneg.2 hs.2) (smoothStep_nonneg τ)
  have a4 := mul_le_mul_of_nonneg_left (smoothStep_le_one τ) (sub_nonneg.2 hs.2)
  have a5 := mul_nonneg hs.1 (smoothStep_nonneg (τ - 2))
  have a6 := mul_le_mul_of_nonneg_left (smoothStep_le_one (τ - 2)) hs.1
  have c1 := smoothStep_mul_one_sub_nonneg τ
  have c2 : smoothStep τ * (1 - smoothStep τ) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (smoothStep τ - 1 / 2)]
  have c3 := smoothStep_mul_one_sub_nonneg (τ - 2)
  have c4 : smoothStep (τ - 2) * (1 - smoothStep (τ - 2)) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (smoothStep (τ - 2) - 1 / 2)]
  have c5 : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.2 hs.2)
  have c6 : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have c7 : 0 ≤ τ * (3 - τ) := mul_nonneg hτ.1.le (sub_nonneg.2 hτ.2.le)
  have c8 : τ * (3 - τ) ≤ 9 / 4 := by nlinarith [sq_nonneg (τ - 3 / 2)]
  have d1 := mul_nonneg (sub_nonneg.2 hs.2) c1
  have d2 := mul_le_mul_of_nonneg_left c2 (sub_nonneg.2 hs.2)
  have d3 := mul_nonneg hs.1 c3
  have d4 := mul_le_mul_of_nonneg_left c4 hs.1
  have d5 := mul_nonneg c5 c7
  have d6 : s * (1 - s) * (τ * (3 - τ)) ≤ 1 / 4 * (9 / 4) := mul_le_mul c6 c8 c7 (by norm_num)
  have hz := smoothHump_mem_Ioo (v := τ - 1) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show 0 < 1 / 2 + smoothStep (τ - 1) + ((1 - s) * smoothStep τ + s * smoothStep (τ - 2))
    linarith
  · show 1 / 2 + smoothStep (τ - 1) + ((1 - s) * smoothStep τ + s * smoothStep (τ - 2)) < 3
    linarith
  · show -1 < e * ((1 - s) * (smoothStep τ * (1 - smoothStep τ)) +
      s * (smoothStep (τ - 2) * (1 - smoothStep (τ - 2))) + s * (1 - s) * (τ * (3 - τ)))
    rcases mul_self_eq_one_iff.1 he with rfl | rfl <;> linarith
  · show e * ((1 - s) * (smoothStep τ * (1 - smoothStep τ)) +
      s * (smoothStep (τ - 2) * (1 - smoothStep (τ - 2))) + s * (1 - s) * (τ * (3 - τ))) < 1
    rcases mul_self_eq_one_iff.1 he with rfl | rfl <;> linarith
  · show 0 < 1 + smoothHump (τ - 1)
    linarith [hz.1]
  · show 1 + smoothHump (τ - 1) < 2
    linarith [hz.2]

/-- Between its end points the strand lies in the open box of width `3` and height `2`. -/
theorem slideThruArc_mem_openBox {e s u : ℝ} (he : e * e = 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Ioo (0 : ℝ) 2) : slideThruArc e s u ∈ openBox 3 2 := by
  have a1 := smoothStep_nonneg u
  have a2 := smoothStep_le_one u
  have a3 : -1 ≤ (2 * s - 1) * smoothStep u := by nlinarith [hs.1]
  have a4 : (2 * s - 1) * smoothStep u ≤ 1 := by nlinarith [hs.2]
  have c1 := smoothStep_mul_one_sub_nonneg u
  have c2 : smoothStep u * (1 - smoothStep u) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (smoothStep u - 1 / 2)]
  have c5 : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.2 hs.2)
  have c6 : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have c7 : 0 ≤ u * (2 - u) := mul_nonneg hu.1.le (sub_nonneg.2 hu.2.le)
  have c8 : u * (2 - u) ≤ 1 := by nlinarith [sq_nonneg (u - 1)]
  have d5 := mul_nonneg c5 c7
  have d6 : s * (1 - s) * (u * (2 - u)) ≤ 1 / 4 * 1 := mul_le_mul c6 c8 c7 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, hu.1, hu.2⟩
  · show 0 < 3 / 2 + (2 * s - 1) * smoothStep u
    linarith
  · show 3 / 2 + (2 * s - 1) * smoothStep u < 3
    linarith
  · show -1 < -e * (smoothStep u * (1 - smoothStep u) + s * (1 - s) * (u * (2 - u)))
    rcases mul_self_eq_one_iff.1 he with rfl | rfl <;> linarith
  · show -e * (smoothStep u * (1 - smoothStep u) + s * (1 - s) * (u * (2 - u))) < 1
    rcases mul_self_eq_one_iff.1 he with rfl | rfl <;> linarith

/-- The arc with a maximum starts at the point over `x = 1/2` of the bottom line. -/
theorem slideCapArc_zero (e s : ℝ) : slideCapArc e s 0 = (1 / 2, 0, 0) := by
  simp only [slideCapArc]
  rw [smoothStep_of_le (show (0 : ℝ) - 1 ≤ 1 / 3 by norm_num),
    smoothStep_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num),
    smoothStep_of_le (show (0 : ℝ) - 2 ≤ 1 / 3 by norm_num),
    smoothHump_of_le (show (0 : ℝ) - 1 ≤ 1 / 3 by norm_num)]
  norm_num

/-- The arc with a maximum ends at the point over `x = 5/2` of the bottom line. -/
theorem slideCapArc_three (e s : ℝ) : slideCapArc e s 3 = (5 / 2, 0, 0) := by
  simp only [slideCapArc]
  rw [smoothStep_of_ge (show 2 / 3 ≤ (3 : ℝ) - 1 by norm_num),
    smoothStep_of_ge (show 2 / 3 ≤ (3 : ℝ) by norm_num),
    smoothStep_of_ge (show 2 / 3 ≤ (3 : ℝ) - 2 by norm_num),
    smoothHump_of_ge (show 2 / 3 ≤ (3 : ℝ) - 1 by norm_num)]
  norm_num

/-- The strand starts at the point over `x = 3/2` of the bottom line. -/
theorem slideThruArc_zero (e s : ℝ) : slideThruArc e s 0 = (3 / 2, 0, 0) := by
  simp only [slideThruArc]
  rw [smoothStep_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num)]
  norm_num

/-- The strand ends at the point over `x = 1/2 + 2 s` of the top line. -/
theorem slideThruArc_two (e s : ℝ) : slideThruArc e s 2 = (1 / 2 + 2 * s, 0, 2) := by
  simp only [slideThruArc]
  rw [smoothStep_of_ge (show 2 / 3 ≤ (2 : ℝ) by norm_num)]
  norm_num
  ring

/-- The hump vanishes only at `0` and at `1`. -/
theorem smoothHump_eq_zero_iff {v : ℝ} : smoothHump v = 0 ↔ v = 0 ∨ v = 1 := by
  constructor
  · intro h
    rcases le_or_gt v (1 / 3) with h1 | h1
    · rw [smoothHump_of_le h1] at h
      exact Or.inl h
    rcases le_or_gt (2 / 3) v with h2 | h2
    · rw [smoothHump_of_ge h2] at h
      exact Or.inr (by linarith)
    · exact absurd h (smoothHump_pos (by linarith) (by linarith)).ne'
  · rintro (rfl | rfl)
    · exact smoothHump_of_le (by norm_num)
    · rw [smoothHump_of_ge (by norm_num)]
      norm_num

/-- The arc with a maximum passes the height `1` at the times `1` and `2` only. -/
theorem slideCapArc_height_eq_one_iff {e s τ : ℝ} :
    (slideCapArc e s τ).2.2 = 1 ↔ τ = 1 ∨ τ = 2 := by
  show 1 + smoothHump (τ - 1) = 1 ↔ τ = 1 ∨ τ = 2
  rw [show (1 + smoothHump (τ - 1) = 1) ↔ smoothHump (τ - 1) = 0 by
    constructor <;> intro h <;> linarith, smoothHump_eq_zero_iff]
  constructor <;> rintro (h | h)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

end Curve

/-! ### The family of tangles -/

/-- The tangle of two arcs in the box of width `3` and height `2` at the time `s` of the slide of
a cap past a crossing: arc `0` rises from the bottom line at `x = 1/2`, has one maximum and comes
down to the bottom line at `x = 5/2`; arc `1` runs upwards from the bottom line at `x = 3/2` to
the top line at `x = 1/2 + 2 s`. Arc `0` passes in front of arc `1` for `pos = true` and behind
it otherwise. -/
noncomputable def capSlide (pos : Bool) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : TangleB 2 0 :=
  ofStrands 3 2 (by norm_num) (by norm_num)
    ![fun t => Curve.slideCapArc (crossSign pos) s (3 * t),
      fun t => Curve.slideThruArc (crossSign pos) s (2 * t)]
    (Fin.forall_fin_two.2
      ⟨Curve.slideCapArc_contDiff_right _ s, Curve.slideThruArc_contDiff_right _ s⟩)
    (Fin.forall_fin_two.2 ⟨fun t _ => Curve.slideCapArc_deriv_ne_zero _ hs t,
      fun t _ => Curve.slideThruArc_deriv_ne_zero _ s t⟩)
    (by
      refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
      · intro t _ t' _ h
        have := Curve.slideCapArc_injective _ hs h
        exact ⟨rfl, by linarith⟩
      · intro t ht t' ht' h
        exact absurd h (Curve.slideCapArc_ne_slideThruArc (crossSign_mul_self pos) hs
          ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)
      · intro t ht t' ht' h
        exact absurd h.symm (Curve.slideCapArc_ne_slideThruArc (crossSign_mul_self pos) hs
          ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      · intro t _ t' _ h
        have := Curve.slideThruArc_injective _ s h
        exact ⟨rfl, by linarith⟩)
    (Fin.forall_fin_two.2
      ⟨fun t ht => Curve.slideCapArc_mem_openBox (crossSign_mul_self pos) hs
          ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        fun t ht => Curve.slideThruArc_mem_openBox (crossSign_mul_self pos) hs
          ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩)
    (Fin.forall_fin_two.2
      ⟨by
        show Curve.slideCapArc (crossSign pos) s (3 * 0) ∈ endLines 3 2
        rw [mul_zero, Curve.slideCapArc_zero]
        exact ⟨by norm_num, by norm_num, rfl, Or.inl rfl⟩,
      by
        show Curve.slideThruArc (crossSign pos) s (2 * 0) ∈ endLines 3 2
        rw [mul_zero, Curve.slideThruArc_zero]
        exact ⟨by norm_num, by norm_num, rfl, Or.inl rfl⟩⟩)
    (Fin.forall_fin_two.2
      ⟨by
        show Curve.slideCapArc (crossSign pos) s (3 * 1) ∈ endLines 3 2
        rw [mul_one, Curve.slideCapArc_three]
        exact ⟨by norm_num, by norm_num, rfl, Or.inl rfl⟩,
      by
        show Curve.slideThruArc (crossSign pos) s (2 * 1) ∈ endLines 3 2
        rw [mul_one, Curve.slideThruArc_two]
        exact ⟨by linarith [hs.1], by linarith [hs.2], rfl, Or.inr rfl⟩⟩)

/-- The tangle of the slide depends on the time only. -/
theorem capSlide_congr (pos : Bool) {s s' : ℝ} {hs : s ∈ Icc (0 : ℝ) 1}
    {hs' : s' ∈ Icc (0 : ℝ) 1} (h : s = s') : capSlide pos s hs = capSlide pos s' hs' := by
  subst h
  rfl

/-- The slide of a cap past a crossing is an isotopy with free ends: the first tangle of the
family is isotopic with free ends to the last. -/
theorem capSlide_freeEndIsotopic (pos : Bool) :
    (capSlide pos 0 (left_mem_Icc.2 zero_le_one)).FreeEndIsotopic
      (capSlide pos 1 (right_mem_Icc.2 zero_le_one)) := by
  have hc : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  refine ⟨_, IsRescaling.refl _, fun s => capSlide pos (Real.smoothTransition s) (hc s),
    IsSmoothFamily.of_forall (fun _ => rfl) (fun _ => rfl) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      (fun j => j.elim0), ?_, ?_⟩
  · exact (Curve.slideCapArc_contDiff _).comp
      (((Real.smoothTransition.contDiff (n := ⊤)).comp contDiff_fst).prodMk contDiff_snd)
  · exact (Curve.slideThruArc_contDiff _).comp
      (((Real.smoothTransition.contDiff (n := ⊤)).comp contDiff_fst).prodMk contDiff_snd)
  · have h : capSlide pos (Real.smoothTransition 0) (hc 0) =
        capSlide pos 0 (left_mem_Icc.2 zero_le_one) :=
      capSlide_congr pos Real.smoothTransition.zero
    show (capSlide pos 0 (left_mem_Icc.2 zero_le_one)).IsReparam
      (capSlide pos (Real.smoothTransition 0) (hc 0))
    rw [h]
    exact IsReparam.refl _
  · have h : capSlide pos (Real.smoothTransition 1) (hc 1) =
        capSlide pos 1 (right_mem_Icc.2 zero_le_one) :=
      capSlide_congr pos Real.smoothTransition.one
    show (capSlide pos (Real.smoothTransition 1) (hc 1)).IsReparam
      (capSlide pos 1 (right_mem_Icc.2 zero_le_one))
    rw [h]
    exact IsReparam.refl _

/-! ### The two ends of the slide as products -/

/-- A point at the height `c` on the line `y = 0`, with a direction, lies on the part of a curve
run at the times of the set `I` exactly when it lies on the part run at the times of the set
`J`, if the two sets contain the same times at which the curve passes the height `c`. -/
theorem mem_curveRays_iff_of_height {γ : ℝ → ℝ × ℝ × ℝ} {I J : Set ℝ} {c : ℝ}
    (h : ∀ τ, (γ τ).2.2 = c → (τ ∈ I ↔ τ ∈ J)) (x : ℝ) (v : ℝ × ℝ × ℝ) :
    ((x, 0, c), v) ∈ curveRays γ I ↔ ((x, 0, c), v) ∈ curveRays γ J := by
  constructor
  · rintro ⟨t, ht, k, hk, e⟩
    exact ⟨t, (h t (congrArg (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => q.1.2.2) e).symm).1 ht,
      k, hk, e⟩
  · rintro ⟨t, ht, k, hk, e⟩
    exact ⟨t, (h t (congrArg (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => q.1.2.2) e).symm).2 ht,
      k, hk, e⟩

/-- The oriented image of a tangle of the slide. -/
theorem orientedCarrier_capSlide (pos : Bool) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    (capSlide pos s hs).orientedCarrier =
      curveRays (Curve.slideCapArc (crossSign pos) s) (Icc 0 3) ∪
        curveRays (Curve.slideThruArc (crossSign pos) s) (Icc 0 2) := by
  have e0 : (capSlide pos s hs).arc 0 =
      fun t => Curve.slideCapArc (crossSign pos) s (3 * t + 0) := by
    funext t
    rw [add_zero]
    rfl
  have e1 : (capSlide pos s hs).arc 1 =
      fun t => Curve.slideThruArc (crossSign pos) s (2 * t + 0) := by
    funext t
    rw [add_zero]
    rfl
  rw [orientedCarrier_of_two_arcs, e0, e1,
    curveRays_comp_affine (Curve.slideCapArc (crossSign pos) s) (by norm_num) 0,
    curveRays_comp_affine (Curve.slideThruArc (crossSign pos) s) (by norm_num) 0,
    image_affine_Icc' (by norm_num), image_affine_Icc' (by norm_num)]
  norm_num

/-- A tangle of the slide is a product of two tangles of height `1` whose oriented images are
the parts of the two arcs in the upper and in the lower half of the box. -/
theorem isProduct_capSlide (pos : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {a₁ c₁ a₂ c₂ : ℕ}
    {A : TangleB a₁ c₁} {B : TangleB a₂ c₂} (hAw : A.width = 3) (hAh : A.height = 1)
    (hBw : B.width = 3) (hBh : B.height = 1)
    (hA : (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, 1), q.2)) '' A.orientedCarrier =
      curveRays (Curve.slideCapArc (crossSign pos) s) (Icc 1 2) ∪
        curveRays (Curve.slideThruArc (crossSign pos) s) (Icc 1 2))
    (hB : B.orientedCarrier =
      curveRays (Curve.slideCapArc (crossSign pos) s) (Icc 0 1 ∪ Icc 2 3) ∪
        curveRays (Curve.slideThruArc (crossSign pos) s) (Icc 0 1)) :
    A.IsProduct B (capSlide pos s hs) := by
  refine ⟨hAw.trans hBw.symm, hBw.symm, ?_, fun x v => ?_, ?_⟩
  · show (2 : ℝ) = A.height + B.height
    rw [hAh, hBh]
    norm_num
  · have e : ((x, 0, 0), v) ∈ A.orientedCarrier ↔ ((x, 0, 1), v) ∈
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, 1), q.2)) '' A.orientedCarrier := by
      rw [mem_image_add_iff, show ((x, 0, 1) : ℝ × ℝ × ℝ) - (0, 0, 1) = (x, 0, 0) by ext <;> simp]
    rw [hBh, e, hA, hB, mem_union, mem_union]
    refine or_congr (mem_curveRays_iff_of_height (fun τ hτ => ?_) x v)
      (mem_curveRays_iff_of_height (fun τ hτ => ?_) x v)
    · rcases Curve.slideCapArc_height_eq_one_iff.1 hτ with rfl | rfl <;> norm_num
    · have hτ' : τ = 1 := hτ
      subst hτ'
      norm_num
  · have s1 : Icc (0 : ℝ) 3 = (Icc 0 1 ∪ Icc 2 3) ∪ Icc 1 2 := by
      rw [union_right_comm, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
        Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    have s2 : Icc (0 : ℝ) 2 = Icc 0 1 ∪ Icc 1 2 := by
      rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    rw [hBh, hA, hB, orientedCarrier_capSlide, s1, s2, curveRays_union, curveRays_union,
      curveRays_union]
    ac_rfl

/-! ### The pieces of the first and of the last tangle -/

/-- At the start of the slide, the first third of the arc with a maximum is the arc of the
crossing from the lower left to the upper right. -/
theorem capSlide_zero_piece_cross_zero (pos : Bool) {t : ℝ}
    (ht : t ∈ Ioo (-(1 / 3) : ℝ) (4 / 3)) :
    Curve.slideCapArc (crossSign pos) 0 (t + 0) = (crossing pos true true).arc 0 t + 0 := by
  have h1 : Curve.smoothStep (t - 1) = 0 := Curve.smoothStep_of_le (by linarith [ht.2])
  have h2 : Curve.smoothHump (t - 1) = t - 1 := Curve.smoothHump_of_le (by linarith [ht.2])
  show Curve.slideCapArc (crossSign pos) 0 (t + 0) =
    Curve.crossArc (1 / 2) 1 (crossSign pos) t + 0
  rw [add_zero, add_zero, Curve.slideCapArc, h1, h2]
  simp only [Curve.crossArc, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- At the start of the slide, the lower half of the strand is the arc of the crossing from the
lower right to the upper left. -/
theorem capSlide_zero_piece_cross_one (pos : Bool) {t : ℝ}
    (_ : t ∈ Ioo (-(1 / 3) : ℝ) (4 / 3)) :
    Curve.slideThruArc (crossSign pos) 0 (t + 0) = (crossing pos true true).arc 1 t + 0 := by
  show Curve.slideThruArc (crossSign pos) 0 (t + 0) =
    Curve.crossArc (3 / 2) (-1) (-crossSign pos) t + 0
  rw [add_zero, add_zero, Curve.slideThruArc]
  simp only [Curve.crossArc, Prod.mk.injEq]
  refine ⟨by ring, by ring, trivial⟩

/-- At the start of the slide, the last third of the arc with a maximum is a strand directed
downwards, moved two places to the right. -/
theorem capSlide_zero_piece_strand (pos : Bool) {t : ℝ}
    (ht : t ∈ Ioo (-(1 / 3) : ℝ) (4 / 3)) :
    Curve.slideCapArc (crossSign pos) 0 (t + 2) = (strands [true]).arc 0 t + (2, 0, 0) := by
  have h1 : Curve.smoothStep (t + 2 - 1) = 1 := Curve.smoothStep_of_ge (by linarith [ht.1])
  have h2 : Curve.smoothStep (t + 2) = 1 := Curve.smoothStep_of_ge (by linarith [ht.1])
  have h3 : Curve.smoothHump (t + 2 - 1) = 1 - (t + 2 - 1) :=
    Curve.smoothHump_of_ge (by linarith [ht.1])
  show Curve.slideCapArc (crossSign pos) 0 (t + 2) =
    Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 true t + (2, 0, 0)
  rw [Curve.slideCapArc, h1, h2, h3]
  simp only [Curve.strand, if_true, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨by norm_num, by norm_num, by ring⟩

/-- At the start of the slide, the upper half of the strand is a strand directed upwards, moved
one level up. -/
theorem capSlide_zero_piece_thru (pos : Bool) {t : ℝ} (ht : t ∈ Ioo (-(1 / 3) : ℝ) (4 / 3)) :
    Curve.slideThruArc (crossSign pos) 0 (t + 1) = (strands [false]).arc 0 t + (0, 0, 1) := by
  have h1 : Curve.smoothStep (t + 1) = 1 := Curve.smoothStep_of_ge (by linarith [ht.1])
  show Curve.slideThruArc (crossSign pos) 0 (t + 1) =
    Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 false t + (0, 0, 1)
  rw [Curve.slideThruArc, h1]
  simp only [Curve.strand, Bool.false_eq_true, if_false, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨by norm_num, by norm_num, by ring⟩

/-- At the start of the slide, the middle third of the arc with a maximum is the cap directed
to the right, moved one place to the right and one level up. -/
theorem capSlide_zero_piece_cap (pos : Bool) {t : ℝ} (ht : t ∈ Ioo (-(1 / 3) : ℝ) (4 / 3)) :
    Curve.slideCapArc (crossSign pos) 0 (t + 1) = (cap true).arc 0 t + (1, 0, 1) := by
  have h1 : Curve.smoothStep (t + 1) = 1 := Curve.smoothStep_of_ge (by linarith [ht.1])
  have h2 : t + 1 - 1 = t := by ring
  show Curve.slideCapArc (crossSign pos) 0 (t + 1) =
    Curve.bendArc (1 / 2) 1 false t + (1, 0, 1)
  rw [Curve.slideCapArc, h1, h2]
  simp only [Curve.bendArc, Bool.false_eq_true, if_false, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- At the end of the slide, the first third of the arc with a maximum is a strand directed
upwards. -/
theorem capSlide_one_piece_strand (pos : Bool) {t : ℝ} (ht : t ∈ Ioo (-(1 / 3) : ℝ) (4 / 3)) :
    Curve.slideCapArc (crossSign pos) 1 (t + 0) = (strands [false]).arc 0 t + 0 := by
  have h1 : Curve.smoothStep (t - 1) = 0 := Curve.smoothStep_of_le (by linarith [ht.2])
  have h2 : Curve.smoothStep (t - 2) = 0 := Curve.smoothStep_of_le (by linarith [ht.2])
  have h3 : Curve.smoothHump (t - 1) = t - 1 := Curve.smoothHump_of_le (by linarith [ht.2])
  show Curve.slideCapArc (crossSign pos) 1 (t + 0) =
    Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 false t + 0
  rw [add_zero, add_zero, Curve.slideCapArc, h1, h2, h3]
  simp only [Curve.strand, Bool.false_eq_true, if_false, Prod.mk.injEq]
  refine ⟨by norm_num, by norm_num, by ring⟩

/-- At the end of the slide, the lower half of the strand is the arc of the opposite crossing
from the lower left to the upper right, moved one place to the right. -/
theorem capSlide_one_piece_cross_zero (pos : Bool) {t : ℝ}
    (_ : t ∈ Ioo (-(1 / 3) : ℝ) (4 / 3)) :
    Curve.slideThruArc (crossSign pos) 1 (t + 0) =
      (crossing (!pos) true false).arc 0 t + (1, 0, 0) := by
  show Curve.slideThruArc (crossSign pos) 1 (t + 0) =
    Curve.crossArc (1 / 2) 1 (crossSign (!pos)) t + (1, 0, 0)
  rw [add_zero, Curve.slideThruArc, crossSign_not]
  simp only [Curve.crossArc, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- At the end of the slide, the last third of the arc with a maximum is the arc of the opposite
crossing from the upper left to the lower right, moved one place to the right. -/
theorem capSlide_one_piece_cross_one (pos : Bool) {t : ℝ}
    (ht : t ∈ Ioo (-(1 / 3) : ℝ) (4 / 3)) :
    Curve.slideCapArc (crossSign pos) 1 (t + 2) =
      (crossing (!pos) true false).arc 1 t + (1, 0, 0) := by
  have h1 : Curve.smoothStep (t + 2 - 1) = 1 := Curve.smoothStep_of_ge (by linarith [ht.1])
  have h2 : t + 2 - 2 = t := by ring
  have h3 : Curve.smoothHump (t + 2 - 1) = 1 - (t + 2 - 1) :=
    Curve.smoothHump_of_ge (by linarith [ht.1])
  show Curve.slideCapArc (crossSign pos) 1 (t + 2) =
    Curve.crossArc (3 / 2) (-1) (-crossSign (!pos)) (1 - t) + (1, 0, 0)
  rw [Curve.slideCapArc, h1, h2, h3, crossSign_not]
  simp only [Curve.crossArc, Curve.smoothStep_one_sub, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- At the end of the slide, the middle third of the arc with a maximum is the cap directed to
the right, moved one level up. -/
theorem capSlide_one_piece_cap (pos : Bool) {t : ℝ} (ht : t ∈ Ioo (-(1 / 3) : ℝ) (4 / 3)) :
    Curve.slideCapArc (crossSign pos) 1 (t + 1) = (cap true).arc 0 t + (0, 0, 1) := by
  have h1 : Curve.smoothStep (t + 1 - 2) = 0 := Curve.smoothStep_of_le (by linarith [ht.2])
  have h2 : t + 1 - 1 = t := by ring
  show Curve.slideCapArc (crossSign pos) 1 (t + 1) =
    Curve.bendArc (1 / 2) 1 false t + (0, 0, 1)
  rw [Curve.slideCapArc, h1, h2]
  simp only [Curve.bendArc, Bool.false_eq_true, if_false, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- At the end of the slide, the upper half of the strand is a strand directed upwards, moved
two places to the right and one level up. -/
theorem capSlide_one_piece_thru (pos : Bool) {t : ℝ} (ht : t ∈ Ioo (-(1 / 3) : ℝ) (4 / 3)) :
    Curve.slideThruArc (crossSign pos) 1 (t + 1) = (strands [false]).arc 0 t + (2, 0, 1) := by
  have h1 : Curve.smoothStep (t + 1) = 1 := Curve.smoothStep_of_ge (by linarith [ht.1])
  show Curve.slideThruArc (crossSign pos) 1 (t + 1) =
    Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 false t + (2, 0, 1)
  rw [Curve.slideThruArc, h1]
  simp only [Curve.strand, Bool.false_eq_true, if_false, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨by norm_num, by norm_num, by ring⟩

/-- Translating an oriented image by the zero vector does nothing. -/
theorem image_add_zero_eq (S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) :
    (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + 0, q.2)) '' S = S := by
  have e : (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + 0, q.2)) = id := by
    funext q
    simp
  rw [e, image_id]

/-- The oriented image of a crossing with a strand directed downwards beside it consists of the
parts of the first tangle of the slide below the height `1`. -/
theorem orientedCarrier_capSlide_zero_bot (pos : Bool) {a c : ℕ} {B : TangleB a c}
    (hB : (crossing pos true true).IsTensor (strands [true]) B) :
    B.orientedCarrier =
      curveRays (Curve.slideCapArc (crossSign pos) 0) (Icc 0 1 ∪ Icc 2 3) ∪
        curveRays (Curve.slideThruArc (crossSign pos) 0) (Icc 0 1) := by
  have p0 := curveRays_Icc_of_eq_add (k := 0) (k' := 1) (by norm_num) 0
    fun t ht => capSlide_zero_piece_cross_zero pos ht
  have p1 := curveRays_Icc_of_eq_add (k := 0) (k' := 1) (by norm_num) 0
    fun t ht => capSlide_zero_piece_cross_one pos ht
  have p2 := curveRays_Icc_of_eq_add (k := 2) (k' := 3) (by norm_num) (2, 0, 0)
    fun t ht => capSlide_zero_piece_strand pos ht
  rw [image_add_zero_eq] at p0 p1
  have hw : (crossing pos true true).width = 2 := rfl
  rw [hB.orientedCarrier_eq_union, hw, orientedCarrier_of_two_arcs, orientedCarrier_of_one_arc,
    curveRays_union, p0, p1, p2]
  ac_rfl

/-- The oriented image of a strand directed upwards with a cap beside it, moved up by `1`,
consists of the parts of the first tangle of the slide above the height `1`. -/
theorem image_orientedCarrier_capSlide_zero_top (pos : Bool) {a c : ℕ} {A : TangleB a c}
    (hA : (strands [false]).IsTensor (cap true) A) :
    (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, 1), q.2)) '' A.orientedCarrier =
      curveRays (Curve.slideCapArc (crossSign pos) 0) (Icc 1 2) ∪
        curveRays (Curve.slideThruArc (crossSign pos) 0) (Icc 1 2) := by
  have p3 := curveRays_Icc_of_eq_add (k := 1) (k' := 2) (by norm_num) (0, 0, 1)
    fun t ht => capSlide_zero_piece_thru pos ht
  have p4 := curveRays_Icc_of_eq_add (k := 1) (k' := 2) (by norm_num) (1, 0, 1)
    fun t ht => capSlide_zero_piece_cap pos ht
  have e : ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + (0, 0, 1) = (1, 0, 1) := by simp
  rw [hA.orientedCarrier_eq_union, image_union, image_add_image_add, strands_singleton_width, e,
    orientedCarrier_of_one_arc, orientedCarrier_of_one_arc, p3, p4, union_comm]

/-- The oriented image of a strand directed upwards with the opposite crossing beside it
consists of the parts of the last tangle of the slide below the height `1`. -/
theorem orientedCarrier_capSlide_one_bot (pos : Bool) {a c : ℕ} {B : TangleB a c}
    (hB : (strands [false]).IsTensor (crossing (!pos) true false) B) :
    B.orientedCarrier =
      curveRays (Curve.slideCapArc (crossSign pos) 1) (Icc 0 1 ∪ Icc 2 3) ∪
        curveRays (Curve.slideThruArc (crossSign pos) 1) (Icc 0 1) := by
  have p0 := curveRays_Icc_of_eq_add (k := 0) (k' := 1) (by norm_num) 0
    fun t ht => capSlide_one_piece_strand pos ht
  have p1 := curveRays_Icc_of_eq_add (k := 0) (k' := 1) (by norm_num) (1, 0, 0)
    fun t ht => capSlide_one_piece_cross_zero pos ht
  have p2 := curveRays_Icc_of_eq_add (k := 2) (k' := 3) (by norm_num) (1, 0, 0)
    fun t ht => capSlide_one_piece_cross_one pos ht
  rw [image_add_zero_eq] at p0
  rw [hB.orientedCarrier_eq_union, strands_singleton_width, orientedCarrier_of_one_arc,
    orientedCarrier_of_two_arcs, image_union, curveRays_union, p0, p1, p2]
  ac_rfl

/-- The oriented image of a cap with a strand directed upwards beside it, moved up by `1`,
consists of the parts of the last tangle of the slide above the height `1`. -/
theorem image_orientedCarrier_capSlide_one_top (pos : Bool) {a c : ℕ} {A : TangleB a c}
    (hA : (cap true).IsTensor (strands [false]) A) :
    (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, 1), q.2)) '' A.orientedCarrier =
      curveRays (Curve.slideCapArc (crossSign pos) 1) (Icc 1 2) ∪
        curveRays (Curve.slideThruArc (crossSign pos) 1) (Icc 1 2) := by
  have p3 := curveRays_Icc_of_eq_add (k := 1) (k' := 2) (by norm_num) (0, 0, 1)
    fun t ht => capSlide_one_piece_cap pos ht
  have p4 := curveRays_Icc_of_eq_add (k := 1) (k' := 2) (by norm_num) (2, 0, 1)
    fun t ht => capSlide_one_piece_thru pos ht
  have e : ((2 : ℝ), (0 : ℝ), (0 : ℝ)) + (0, 0, 1) = (2, 0, 1) := by simp
  have hw : (cap true).width = 2 := rfl
  rw [hA.orientedCarrier_eq_union, image_union, image_add_image_add, hw, e,
    orientedCarrier_of_one_arc, orientedCarrier_of_one_arc, p3, p4]

/-! ### The slide of a cap past a crossing -/

/-- The first tangle of the slide is a product: a strand directed upwards with a cap directed
to the right beside it, on top of a crossing of two strands directed upwards with a strand
directed downwards beside it. -/
theorem isProduct_capSlide_zero (pos : Bool) {a₁ c₁ a₂ c₂ : ℕ} {A : TangleB a₁ c₁}
    {B : TangleB a₂ c₂} (hA : (strands [false]).IsTensor (cap true) A)
    (hB : (crossing pos true true).IsTensor (strands [true]) B) :
    A.IsProduct B (capSlide pos 0 (left_mem_Icc.2 zero_le_one)) := by
  refine isProduct_capSlide pos _ ?_ hA.height_left ?_ hB.height_left
    (image_orientedCarrier_capSlide_zero_top pos hA) (orientedCarrier_capSlide_zero_bot pos hB)
  · rw [hA.width_eq, strands_singleton_width]
    show (1 : ℝ) + 2 = 3
    norm_num
  · rw [hB.width_eq, strands_singleton_width]
    show (2 : ℝ) + 1 = 3
    norm_num

/-- The last tangle of the slide is a product: a cap directed to the right with a strand
directed upwards beside it, on top of a strand directed upwards with the opposite crossing
beside it, whose strand from the lower left to the upper right is directed upwards and whose
other strand downwards. -/
theorem isProduct_capSlide_one (pos : Bool) {a₁ c₁ a₂ c₂ : ℕ} {A : TangleB a₁ c₁}
    {B : TangleB a₂ c₂} (hA : (cap true).IsTensor (strands [false]) A)
    (hB : (strands [false]).IsTensor (crossing (!pos) true false) B) :
    A.IsProduct B (capSlide pos 1 (right_mem_Icc.2 zero_le_one)) := by
  refine isProduct_capSlide pos _ ?_ hA.height_left ?_ hB.height_left
    (image_orientedCarrier_capSlide_one_top pos hA) (orientedCarrier_capSlide_one_bot pos hB)
  · rw [hA.width_eq, strands_singleton_width]
    show (2 : ℝ) + 1 = 3
    norm_num
  · rw [hB.width_eq, strands_singleton_width]
    show (1 : ℝ) + 2 = 3
    norm_num

/-- A cap slides past a crossing: the relations `(id ⊗ max) · (X₊ ⊗ id) = (max ⊗ id) · (id ⊗ X₋)`
for `pos = true` and `(id ⊗ max) · (X₋ ⊗ id) = (max ⊗ id) · (id ⊗ X₊)` for `pos = false`, with the
cap directed to the right and the strand that passes it directed upwards. Every product of a
strand with a cap beside it on top of a crossing with a strand beside it is isotopic with free
ends to every product of a cap with a strand beside it on top of a strand with the opposite
crossing beside it. -/
theorem freeEndIsotopic_of_isProduct_capSlide (pos : Bool) {a₁ c₁ a₂ c₂ a₃ c₃ a₄ c₄ : ℕ}
    {A : TangleB a₁ c₁} {B : TangleB a₂ c₂} {A' : TangleB a₃ c₃} {B' : TangleB a₄ c₄}
    {Q Q' : TangleB 2 0} (hA : (strands [false]).IsTensor (cap true) A)
    (hB : (crossing pos true true).IsTensor (strands [true]) B)
    (hA' : (cap true).IsTensor (strands [false]) A')
    (hB' : (strands [false]).IsTensor (crossing (!pos) true false) B')
    (hQ : A.IsProduct B Q) (hQ' : A'.IsProduct B' Q') : Q.FreeEndIsotopic Q' := by
  have r : Q.IsReparam (capSlide pos 0 (left_mem_Icc.2 zero_le_one)) :=
    isReparam_iff_orientedCarrier_eq.2 (hQ.unique (isProduct_capSlide_zero pos hA hB))
  have r' : Q'.IsReparam (capSlide pos 1 (right_mem_Icc.2 zero_le_one)) :=
    isReparam_iff_orientedCarrier_eq.2 (hQ'.unique (isProduct_capSlide_one pos hA' hB'))
  exact r.fixedEndIsotopic.isotopic.freeEndIsotopic.trans
    ((capSlide_freeEndIsotopic pos).trans r'.symm.fixedEndIsotopic.isotopic.freeEndIsotopic)

end TangleB
