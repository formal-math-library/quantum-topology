/-
Strands on which the height has a prescribed critical point: a strand with a horizontal inflection
point, and strands that leave the top of the box tangentially.
-/
import Canon.Lemmas.Tangle.OfStrands
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Strands with a prescribed critical point of the height

Test objects for Morse tangles.

* `TangleB.inflectionStrand h hh`: the one-strand string link along the curve
  `s ↦ (1/2 + s (1 - s) (s - 1/2), 0, h (1/2 - 4 (s - 1/2)³))`. Its height decreases along the
  strand and has one critical point, a horizontal inflection point, at `s = 1/2`.
* `TangleB.powerStrand h hh n`: the one-strand tangle along the curve
  `s ↦ (1/4 + s/2, 0, h (1 - s ^ (n + 1)))`. For `n = 0` it is a straight strand; for `n ≥ 1` its
  height has one critical point, at the initial point `s = 0` on the top of the box, which is
  non-degenerate exactly for `n = 1`.
-/

open Set
open scoped ContDiff

namespace TangleB

/-- The curve `s ↦ (1/2 + s (1 - s) (s - 1/2), 0, h (1/2 - 4 (s - 1/2)³))` in the plane `y = 0`,
which descends from `(1/2, 0, h)` to `(1/2, 0, 0)` and is horizontal at `s = 1/2`. -/
noncomputable def inflectionCurve (h : ℝ) : ℝ → ℝ × ℝ × ℝ :=
  fun s => (1 / 2 + s * (1 - s) * (s - 1 / 2), 0, h * (1 / 2 - 4 * (s - 1 / 2) ^ 3))

/-- The inflection curve is smooth. -/
theorem inflectionCurve_contDiff (h : ℝ) : ContDiff ℝ ∞ (inflectionCurve h) := by
  unfold inflectionCurve
  fun_prop

/-- The derivative of the height along the inflection curve. -/
theorem hasDerivAt_inflectionCurve_height (h s : ℝ) :
    HasDerivAt (fun t => (inflectionCurve h t).2.2) (-(12 * h * (s - 1 / 2) ^ 2)) s := by
  have h1 : HasDerivAt (fun t : ℝ => h * (1 / 2 - 4 * (t - 1 / 2) ^ 3))
      (h * (0 - 4 * (3 * (s - 1 / 2) ^ 2 * 1))) s :=
    ((((((hasDerivAt_id' s).sub_const (1 / 2)).pow 3).const_mul 4).const_sub (1 / 2)).const_mul
      h).congr_deriv (by ring)
  exact h1.congr_deriv (by ring)

/-- The velocity of the inflection curve. -/
theorem inflectionCurve_hasDerivAt (h s : ℝ) :
    HasDerivAt (inflectionCurve h)
      (-(3 * s ^ 2) + 3 * s - 1 / 2, 0, -(12 * h * (s - 1 / 2) ^ 2)) s := by
  have h1 : HasDerivAt (fun t : ℝ => 1 / 2 + t * (1 - t) * (t - 1 / 2))
      (-(3 * s ^ 2) + 3 * s - 1 / 2) s :=
    ((((hasDerivAt_id' s).mul ((hasDerivAt_id' s).const_sub 1)).mul
      ((hasDerivAt_id' s).sub_const (1 / 2))).const_add (1 / 2)).congr_deriv
        (by simp only [Pi.mul_apply]; ring)
  have h2 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 s := hasDerivAt_const s 0
  exact h1.prodMk (h2.prodMk (hasDerivAt_inflectionCurve_height h s))

/-- The inflection curve of non-zero height is nowhere stationary. -/
theorem deriv_inflectionCurve_ne_zero {h : ℝ} (hh : h ≠ 0) (s : ℝ) :
    deriv (inflectionCurve h) s ≠ 0 := by
  rw [(inflectionCurve_hasDerivAt h s).deriv]
  intro h0
  have hx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h0
  have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
  simp only [Prod.fst_zero, Prod.snd_zero] at hx hz
  have hs : s - 1 / 2 = 0 := by
    have h3 : 12 * h * (s - 1 / 2) ^ 2 = 0 := by linarith
    have h4 : (s - 1 / 2) ^ 2 = 0 := by
      rcases mul_eq_zero.mp h3 with h5 | h5
      · exact absurd h5 (mul_ne_zero (by norm_num) hh)
      · exact h5
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h4
  have hs' : s = 1 / 2 := by linarith
  rw [hs'] at hx
  norm_num at hx

/-- The inflection curve of non-zero height is injective: its height is. -/
theorem inflectionCurve_injective {h : ℝ} (hh : h ≠ 0) :
    Function.Injective (inflectionCurve h) := by
  intro s t hst
  have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hst
  simp only [inflectionCurve] at hz
  have h1 : (s - 1 / 2) ^ 3 = (t - 1 / 2) ^ 3 := by
    have := mul_left_cancel₀ hh hz
    linarith
  have h2 := (Odd.pow_inj (by decide : Odd 3)).mp h1
  linarith

/-- The initial point of the inflection curve. -/
theorem inflectionCurve_zero (h : ℝ) : inflectionCurve h 0 = (1 / 2, 0, h) := by
  simp only [inflectionCurve, Prod.mk.injEq]
  refine ⟨by norm_num, trivial, by ring⟩

/-- The final point of the inflection curve. -/
theorem inflectionCurve_one (h : ℝ) : inflectionCurve h 1 = (1 / 2, 0, 0) := by
  simp only [inflectionCurve, Prod.mk.injEq]
  refine ⟨by norm_num, trivial, by ring⟩

/-- Between its end points the inflection curve stays in the open box of unit width. -/
theorem inflectionCurve_mem_openBox {h s : ℝ} (hh : 0 < h) (hs : s ∈ Ioo (0 : ℝ) 1) :
    inflectionCurve h s ∈ openBox 1 h := by
  obtain ⟨hs0, hs1⟩ := hs
  have hu : 0 < s * (1 - s) := mul_pos hs0 (by linarith)
  have hu' : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have h3 : (s - 1 / 2) ^ 3 < (1 / 2 : ℝ) ^ 3 :=
    (Odd.strictMono_pow (by decide : Odd 3)) (by linarith)
  have h4 : (-(1 / 2) : ℝ) ^ 3 < (s - 1 / 2) ^ 3 :=
    (Odd.strictMono_pow (by decide : Odd 3)) (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [inflectionCurve]
  · nlinarith
  · nlinarith
  · norm_num
  · norm_num
  · nlinarith
  · nlinarith

/-- The second derivative of the height along the inflection curve. -/
theorem deriv_deriv_inflectionCurve_height (h s : ℝ) :
    deriv (deriv fun t => (inflectionCurve h t).2.2) s = -(24 * h * (s - 1 / 2)) := by
  have e : (deriv fun t => (inflectionCurve h t).2.2) = fun s => -(12 * h * (s - 1 / 2) ^ 2) :=
    funext fun s => (hasDerivAt_inflectionCurve_height h s).deriv
  rw [e]
  have h1 : HasDerivAt (fun t : ℝ => -(12 * h * (t - 1 / 2) ^ 2))
      (-(12 * h * (2 * (s - 1 / 2) ^ 1 * 1))) s :=
    ((((hasDerivAt_id' s).sub_const (1 / 2)).pow 2).const_mul (12 * h)).neg
  rw [h1.deriv]
  ring

/-- The one-strand string link, in the box of unit width and height `h`, along the curve
`s ↦ (1/2 + s (1 - s) (s - 1/2), 0, h (1/2 - 4 (s - 1/2)³))`: its height decreases along the
strand, with a horizontal inflection point at `s = 1/2`. -/
noncomputable def inflectionStrand (h : ℝ) (hh : 0 < h) : TangleB 1 0 :=
  ofStrands 1 h one_pos hh (fun _ : Fin 1 => inflectionCurve h)
    (fun _ => inflectionCurve_contDiff h)
    (fun _ t _ => deriv_inflectionCurve_ne_zero hh.ne' t)
    (fun i i' t _ t' _ hst => ⟨Subsingleton.elim i i', inflectionCurve_injective hh.ne' hst⟩)
    (fun _ t ht => inflectionCurve_mem_openBox hh ht)
    (fun _ => by
      rw [inflectionCurve_zero]
      exact ⟨by norm_num, by norm_num, rfl, Or.inr rfl⟩)
    (fun _ => by
      rw [inflectionCurve_one]
      exact ⟨by norm_num, by norm_num, rfl, Or.inl rfl⟩)

/-- The box of `TangleB.inflectionStrand` has unit width. -/
@[simp] theorem inflectionStrand_width (h : ℝ) (hh : 0 < h) : (inflectionStrand h hh).width = 1 :=
  rfl

/-- The box of `TangleB.inflectionStrand` has the given height. -/
@[simp] theorem inflectionStrand_height (h : ℝ) (hh : 0 < h) :
    (inflectionStrand h hh).height = h := rfl

/-- The curve `s ↦ (1/4 + s/2, 0, h (1 - s ^ (n + 1)))` in the plane `y = 0`, which descends from
`(1/4, 0, h)` to `(3/4, 0, 0)`; for `n ≥ 1` it is horizontal at its initial point. -/
noncomputable def powerCurve (h : ℝ) (n : ℕ) : ℝ → ℝ × ℝ × ℝ :=
  fun s => (1 / 4 + s / 2, 0, h * (1 - s ^ (n + 1)))

/-- A power curve is smooth. -/
theorem powerCurve_contDiff (h : ℝ) (n : ℕ) : ContDiff ℝ ∞ (powerCurve h n) := by
  unfold powerCurve
  fun_prop

/-- The derivative of the height along a power curve. -/
theorem hasDerivAt_powerCurve_height (h : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun t => (powerCurve h n t).2.2) (-(h * ((n + 1) * s ^ n))) s := by
  have h1 : HasDerivAt (fun t : ℝ => h * (1 - t ^ (n + 1)))
      (h * (0 - ((n + 1 : ℕ) : ℝ) * s ^ (n + 1 - 1) * 1)) s :=
    ((((hasDerivAt_id' s).pow (n + 1)).const_sub 1).const_mul h).congr_deriv (by ring)
  exact h1.congr_deriv (by push_cast; simp)

/-- The velocity of a power curve. -/
theorem powerCurve_hasDerivAt (h : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (powerCurve h n) (1 / 2, 0, -(h * ((n + 1) * s ^ n))) s := by
  have h1 : HasDerivAt (fun t : ℝ => 1 / 4 + t / 2) (1 / 2) s :=
    (((hasDerivAt_id' s).div_const 2).const_add (1 / 4)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 s := hasDerivAt_const s 0
  exact h1.prodMk (h2.prodMk (hasDerivAt_powerCurve_height h n s))

/-- A power curve is nowhere stationary. -/
theorem deriv_powerCurve_ne_zero (h : ℝ) (n : ℕ) (s : ℝ) : deriv (powerCurve h n) s ≠ 0 := by
  rw [(powerCurve_hasDerivAt h n s).deriv]
  intro h0
  have hx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h0
  simp only [Prod.fst_zero] at hx
  norm_num at hx

/-- A power curve is injective: its first coordinate is. -/
theorem powerCurve_injective (h : ℝ) (n : ℕ) : Function.Injective (powerCurve h n) := by
  intro s t hst
  have hx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) hst
  simp only [powerCurve] at hx
  linarith

/-- The second derivative of the height along a power curve. -/
theorem deriv_deriv_powerCurve_height (h : ℝ) (n : ℕ) (s : ℝ) :
    deriv (deriv fun t => (powerCurve h n t).2.2) s = -(h * ((n + 1) * (n * s ^ (n - 1)))) := by
  have e : (deriv fun t => (powerCurve h n t).2.2) = fun s => -(h * ((n + 1) * s ^ n)) :=
    funext fun s => (hasDerivAt_powerCurve_height h n s).deriv
  rw [e]
  have h1 : HasDerivAt (fun t : ℝ => -(h * ((n + 1) * t ^ n)))
      (-(h * ((n + 1) * ((n : ℝ) * s ^ (n - 1) * 1)))) s :=
    ((((hasDerivAt_id' s).pow n).const_mul ((n : ℝ) + 1)).const_mul h).neg
  rw [h1.deriv]
  ring

/-- The one-strand tangle, in the box of unit width and height `h`, along the curve
`s ↦ (1/4 + s/2, 0, h (1 - s ^ (n + 1)))`, from the point `(1/4, 0, h)` of the top to the point
`(3/4, 0, 0)` of the bottom. For `n ≥ 1` the strand is tangent to the top of the box at its
initial point, the only critical point of its height. -/
noncomputable def powerStrand (h : ℝ) (hh : 0 < h) (n : ℕ) : TangleB 1 0 :=
  ofStrands 1 h one_pos hh (fun _ : Fin 1 => powerCurve h n)
    (fun _ => powerCurve_contDiff h n)
    (fun _ t _ => deriv_powerCurve_ne_zero h n t)
    (fun i i' t _ t' _ hst => ⟨Subsingleton.elim i i', powerCurve_injective h n hst⟩)
    (fun _ t ht => by
      have h1 : 0 < t ^ (n + 1) := pow_pos ht.1 _
      have h2 : t ^ (n + 1) < 1 := pow_lt_one₀ ht.1.le ht.2 (Nat.succ_ne_zero n)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [powerCurve]
      · linarith [ht.1]
      · linarith [ht.2]
      · norm_num
      · norm_num
      · nlinarith
      · nlinarith)
    (fun _ => by
      refine ⟨?_, ?_, ?_, Or.inr ?_⟩
      · simp [powerCurve]
      · norm_num [powerCurve]
      · simp [powerCurve]
      · simp [powerCurve])
    (fun _ => by
      refine ⟨?_, ?_, ?_, Or.inl ?_⟩
      · norm_num [powerCurve]
      · norm_num [powerCurve]
      · simp [powerCurve]
      · simp [powerCurve])

/-- The box of `TangleB.powerStrand` has the given height. -/
@[simp] theorem powerStrand_height (h : ℝ) (hh : 0 < h) (n : ℕ) :
    (powerStrand h hh n).height = h := rfl

end TangleB
