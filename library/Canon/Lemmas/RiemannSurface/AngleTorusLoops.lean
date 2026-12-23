/-
The two coordinate loops of the torus of two angles.
-/
import Mathlib.Algebra.Order.ToIntervalMod
import Canon.Lemmas.HeegaardFloer.AngleTorus

/-!
# The two loops of the torus of two angles

The torus of two angles `HeegaardFloer.AngleTorus` has two coordinate circles through the point
`proj 0`. This file records the two circles as loops run over `[0, 1]` and how their four ends
leave the base point in the charts of the torus.

## Main definitions

* `HeegaardFloer.AngleTorus.loop`: the two loops `t ↦ proj (2π t)` and `t ↦ proj (2π t i)`.
* `HeegaardFloer.AngleTorus.loopDir`: the directions `1`, `i`, `-1`, `-i` in which the four ends
  of the loops leave the base point.
* `HeegaardFloer.AngleTorus.quarterTurn`: the cyclic order of the four ends in the positive sense.

## Main results

* `HeegaardFloer.AngleTorus.loop_crossing`: in every chart around the base point, each end of
  the loops first meets the circle of a small radius `r` at the parameter `r / (2π)`, at the point
  `r • loopDir h` from the base point.
* `HeegaardFloer.AngleTorus.toIocMod_arg_loopDir`: the angles between the four directions.
* `HeegaardFloer.AngleTorus.range_union_loop`: the base point and the two loops make up the two
  coordinate circles `u = 1` and `v = 1`.
-/

open Set
open scoped Real

namespace HeegaardFloer.AngleTorus

/-- The two loops of the torus of two angles at the point `proj 0`: the first coordinate circle
for `false`, the second for `true`, each run once over `[0, 1]`. -/
noncomputable def loop (l : Bool) (t : ℝ) : AngleTorus :=
  proj (2 * π * t * if l then Complex.I else 1)

/-- The direction in which an end of the two loops leaves the base point: `1` and `i` for the
starts `(false, false)`, `(true, false)` of the loops, `-1` and `-i` for their finishes
`(false, true)`, `(true, true)`. -/
noncomputable def loopDir (h : Bool × Bool) : ℂ :=
  (if h.1 then Complex.I else 1) * if h.2 then -1 else 1

/-- The quarter turn of the four ends of the two loops: start of the first loop, start of the
second, finish of the first, finish of the second, and back. -/
def quarterTurn : Equiv.Perm (Bool × Bool) where
  toFun h := (!h.1, xor h.2 h.1)
  invFun h := (!h.1, xor h.2 !h.1)
  left_inv := by decide
  right_inv := by decide

/-- The quarter turn multiplies the direction of an end by `i`. -/
theorem loopDir_quarterTurn (h : Bool × Bool) :
    loopDir (quarterTurn h) = Complex.I * loopDir h := by
  rcases h with ⟨_ | _, _ | _⟩ <;> simp [loopDir, quarterTurn]

/-- The directions of the ends have norm `1`. -/
theorem norm_loopDir (h : Bool × Bool) : ‖loopDir h‖ = 1 := by
  rcases h with ⟨_ | _, _ | _⟩ <;> simp [loopDir]

/-- A quarter turn lies in `(0, 2π]`. -/
theorem toIocMod_two_pi_pi_div_two : toIocMod Real.two_pi_pos 0 (π / 2) = π / 2 :=
  (toIocMod_eq_self _).2 ⟨by positivity, by linarith [Real.pi_pos]⟩

/-- A half turn lies in `(0, 2π]`. -/
theorem toIocMod_two_pi_pi : toIocMod Real.two_pi_pos 0 π = π :=
  (toIocMod_eq_self _).2 ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩

/-- The angle `-π / 2` is read as three quarters of a turn in `(0, 2π]`. -/
theorem toIocMod_two_pi_neg_pi_div_two :
    toIocMod Real.two_pi_pos 0 (-(π / 2)) = 3 * π / 2 := by
  rw [← toIocMod_add_right]
  exact (toIocMod_eq_iff _).2 ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, 0, by ring⟩

/-- The angle in `(0, 2π]` from the direction of the end `h` to that of the end `h'`, in the
positive sense: a quarter turn to the next end, a half turn to the one after it, three quarters
to the last, a full turn to `h` itself. -/
theorem toIocMod_arg_loopDir (h h' : Bool × Bool) :
    toIocMod Real.two_pi_pos 0 (loopDir h' / loopDir h).arg =
      if h' = h then 2 * π else if h' = quarterTurn h then π / 2
      else if h' = quarterTurn (quarterTurn h) then π else 3 * π / 2 := by
  rcases h with ⟨_ | _, _ | _⟩ <;> rcases h' with ⟨_ | _, _ | _⟩ <;>
    simp [loopDir, quarterTurn, toIocMod_two_pi_pi_div_two, toIocMod_two_pi_pi,
      toIocMod_two_pi_neg_pi_div_two, Complex.arg_neg_I, div_neg, neg_div]

/-- Two points of the plane have the same image in the torus exactly when they differ by a
vector `2π (m + n i)` of the lattice. -/
theorem proj_eq_proj_iff (z w : ℂ) :
    proj z = proj w ↔ ∃ m n : ℤ, z - w = 2 * π * (m + n * Complex.I) := by
  have key : proj z = proj w ↔
      Circle.exp z.re = Circle.exp w.re ∧ Circle.exp z.im = Circle.exp w.im := Prod.ext_iff
  rw [key, Circle.exp_eq_exp, Circle.exp_eq_exp]
  constructor
  · rintro ⟨⟨m, hm⟩, n, hn⟩
    refine ⟨m, n, Complex.ext ?_ ?_⟩
    · simp [hm]; ring
    · simp [hn]; ring
  · rintro ⟨m, n, h⟩
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp at hre him
    exact ⟨⟨m, by linarith⟩, n, by linarith⟩

/-- Two points of the loops coincide exactly when their parameters, each times the direction of
its loop, differ by a Gaussian integer. -/
theorem loop_eq_loop_iff (l l' : Bool) (s s' : ℝ) :
    loop l s = loop l' s' ↔ ∃ m n : ℤ,
      (s : ℂ) * (if l then Complex.I else 1) - s' * (if l' then Complex.I else 1) =
        m + n * Complex.I := by
  rw [loop, loop, proj_eq_proj_iff]
  have hπ : (2 * π : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  refine exists₂_congr fun m n => ⟨fun h => mul_left_cancel₀ hπ ?_, fun h => ?_⟩
  · linear_combination h
  · linear_combination (2 * (π : ℂ)) * h

/-- The loops are continuous. -/
theorem continuous_loop (l : Bool) : Continuous (loop l) := by
  unfold loop
  exact continuous_proj.comp (by fun_prop)

/-- The loops start at the base point. -/
theorem loop_zero (l : Bool) : loop l 0 = proj 0 := by
  simp [loop]

/-- The loops end at the base point. -/
theorem loop_one (l : Bool) : loop l 1 = proj 0 := by
  rw [loop, proj_eq_proj_iff]
  cases l
  · exact ⟨1, 0, by simp⟩
  · exact ⟨0, 1, by simp⟩

/-- An integer strictly between `-1` and `1` is `0`. -/
theorem int_eq_zero_of_abs_lt_one {m : ℤ} {x : ℝ} (h : x = m) (h1 : -1 < x) (h2 : x < 1) :
    m = 0 := by
  rw [h] at h1 h2
  have h3 : -1 < m := by exact_mod_cast h1
  have h4 : m < 1 := by exact_mod_cast h2
  omega

/-- Each loop is injective on the open interval. -/
theorem injOn_loop (l : Bool) : InjOn (loop l) (Ioo 0 1) := by
  intro s hs s' hs' h
  obtain ⟨m, n, hmn⟩ := (loop_eq_loop_iff l l s s').1 h
  cases l
  · have hre := congrArg Complex.re hmn
    simp at hre
    have := int_eq_zero_of_abs_lt_one hre (by linarith [hs.1, hs'.2]) (by linarith [hs.2, hs'.1])
    rw [this] at hre
    simp at hre
    linarith
  · have him := congrArg Complex.im hmn
    simp at him
    have := int_eq_zero_of_abs_lt_one him (by linarith [hs.1, hs'.2]) (by linarith [hs.2, hs'.1])
    rw [this] at him
    simp at him
    linarith

/-- Inside the open interval a loop does not meet the base point. -/
theorem loop_ne_proj_zero (l : Bool) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : loop l s ≠ proj 0 := by
  intro h
  rw [← loop_zero l] at h
  obtain ⟨m, n, hmn⟩ := (loop_eq_loop_iff l l s 0).1 h
  cases l
  · have hre := congrArg Complex.re hmn
    simp at hre
    have := int_eq_zero_of_abs_lt_one hre (by linarith [hs.1]) hs.2
    rw [this] at hre
    simp at hre
    linarith [hs.1]
  · have him := congrArg Complex.im hmn
    simp at him
    have := int_eq_zero_of_abs_lt_one him (by linarith [hs.1]) hs.2
    rw [this] at him
    simp at him
    linarith [hs.1]

/-- Inside the open interval the two loops do not meet. -/
theorem loop_ne_loop {l l' : Bool} (hl : l ≠ l') {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hs' : s' ∈ Ioo (0 : ℝ) 1) : loop l s ≠ loop l' s' := by
  intro h
  obtain ⟨m, n, hmn⟩ := (loop_eq_loop_iff l l' s s').1 h
  cases l <;> cases l' <;> first | exact hl rfl | skip
  · have hre := congrArg Complex.re hmn
    simp at hre
    have := int_eq_zero_of_abs_lt_one hre (by linarith [hs.1]) hs.2
    rw [this] at hre
    simp at hre
    linarith [hs.1]
  · have hre := congrArg Complex.re hmn
    simp at hre
    have := int_eq_zero_of_abs_lt_one hre (by linarith [hs'.2]) (by linarith [hs'.1])
    rw [this] at hre
    simp at hre
    linarith [hs'.1]

/-- The end `h` of the loops, run from the base point, is the image of the ray of direction
`loopDir h`. -/
theorem loop_end (h : Bool × Bool) (s : ℝ) :
    (if h.2 then loop h.1 (1 - s) else loop h.1 s) = proj (2 * π * s * loopDir h) := by
  rcases h with ⟨l, _ | _⟩
  · simp [loop, loopDir]
  · simp only [if_true, loop, loopDir, proj_eq_proj_iff]
    cases l
    · exact ⟨1, 0, by push_cast; simp; ring⟩
    · exact ⟨0, 1, by push_cast; simp; ring⟩

/-- In a chart of the torus around the base point, each end of the two loops stays in the chart
up to the parameter `r / (2π)`, where it first meets the circle of radius `r` around the base
point, at the point `r • loopDir h` from it; this for all small `r`. -/
theorem loop_crossing (p : AngleTorus) (hp : proj 0 ∈ (chart p).source) :
    ∃ δ > 0, δ ≤ π ∧ ∀ r ∈ Ioo 0 δ, ∀ h : Bool × Bool,
      (∀ s ∈ Icc 0 (r / (2 * π)), proj (2 * π * s * loopDir h) ∈ (chart p).source) ∧
      (∀ s ∈ Ico 0 (r / (2 * π)),
        ‖chart p (proj (2 * π * s * loopDir h)) - chart p (proj 0)‖ < r) ∧
      chart p (proj (2 * π * (r / (2 * π)) * loopDir h)) - chart p (proj 0) = r * loopDir h := by
  obtain ⟨c, hc⟩ := eventually_chart_proj p 0 hp
  have hsrc : ∀ᶠ z in nhds (0 : ℂ), proj z ∈ (chart p).source :=
    continuous_proj.continuousAt.eventually ((chart p).open_source.mem_nhds hp)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hc.and hsrc)
  have h0 : chart p (proj 0) = c := by
    have h := (hball (by simpa using hε : dist (0 : ℂ) 0 < ε)).1
    simpa using h
  refine ⟨min ε π, lt_min hε Real.pi_pos, min_le_right _ _, fun r hr h => ?_⟩
  have hπ : 0 < 2 * π := Real.two_pi_pos
  have hnorm : ∀ s : ℝ, 0 ≤ s → ‖(2 * π * s * loopDir h : ℂ)‖ = 2 * π * s := by
    intro s hs
    rw [norm_mul, norm_loopDir, mul_one, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hs, Real.norm_of_nonneg Real.pi_pos.le]
    simp
  have hin : ∀ s ∈ Icc 0 (r / (2 * π)), dist (2 * π * s * loopDir h : ℂ) 0 < ε := by
    intro s hs
    rw [dist_zero_right, hnorm s hs.1]
    have h2 := hs.2
    rw [le_div_iff₀ hπ] at h2
    have h3 := lt_of_lt_of_le hr.2 (min_le_left ε π)
    linarith
  refine ⟨fun s hs => (hball (hin s hs)).2, fun s hs => ?_, ?_⟩
  · rw [(hball (hin s ⟨hs.1, hs.2.le⟩)).1, h0, add_sub_cancel_right, hnorm s hs.1]
    have h2 := hs.2
    rw [lt_div_iff₀ hπ] at h2
    linarith
  · have h4 := (hball (hin (r / (2 * π)) ⟨div_nonneg hr.1.le hπ.le, le_rfl⟩)).1
    have e : (2 * π * (r / (2 * π) : ℝ) * loopDir h : ℂ) = 2 * π * (r / (2 * π)) * loopDir h := by
      push_cast
      ring
    have e' : (2 * π * (r / (2 * π)) * loopDir h : ℂ) = r * loopDir h := by
      have hπ' : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      field_simp
    rw [e] at h4
    rw [h4, h0, add_sub_cancel_right, e']

/-- Every point of the circle is the image of a parameter in `[0, 1]` under `t ↦ exp (2π t)`. -/
theorem exists_mem_Icc_exp_eq (u : Circle) : ∃ t ∈ Icc (0 : ℝ) 1, Circle.exp (2 * π * t) = u := by
  have hπ : 0 < 2 * π := Real.two_pi_pos
  have h1 := Complex.neg_pi_lt_arg (u : ℂ)
  have h2 := Complex.arg_le_pi (u : ℂ)
  by_cases h : 0 ≤ (u : ℂ).arg
  · refine ⟨(u : ℂ).arg / (2 * π), ⟨div_nonneg h hπ.le, ?_⟩, ?_⟩
    · rw [div_le_one hπ]
      linarith [Real.pi_pos]
    · rw [mul_div_cancel₀ _ hπ.ne', Circle.exp_arg]
  · refine ⟨((u : ℂ).arg + 2 * π) / (2 * π), ⟨div_nonneg (by linarith) hπ.le, ?_⟩, ?_⟩
    · rw [div_le_one hπ]
      linarith
    · rw [mul_div_cancel₀ _ hπ.ne', Circle.exp_add, Circle.exp_arg, Circle.exp_two_pi, mul_one]

/-- The base point and the two loops make up the two coordinate circles. -/
theorem range_union_loop :
    (range fun _ : Unit => proj 0) ∪ ⋃ l, loop l '' Icc 0 1 =
      {q : AngleTorus | q.1 = 1 ∨ q.2 = 1} := by
  ext q
  simp only [mem_union, mem_range, mem_iUnion, mem_image, mem_ofPred_eq]
  constructor
  · rintro (⟨_, rfl⟩ | ⟨l, t, -, rfl⟩)
    · exact Or.inl (by simp [proj, mk])
    · cases l
      · exact Or.inr (by simp [loop, proj, mk])
      · exact Or.inl (by simp [loop, proj, mk])
  · rintro (hq | hq)
    · obtain ⟨t, ht, hexp⟩ := exists_mem_Icc_exp_eq q.2
      refine Or.inr ⟨true, t, ht, Prod.ext ?_ ?_⟩
      · simp [loop, proj, mk, hq]
      · simp [loop, proj, mk, hexp]
    · obtain ⟨t, ht, hexp⟩ := exists_mem_Icc_exp_eq q.1
      refine Or.inr ⟨false, t, ht, Prod.ext ?_ ?_⟩
      · simp [loop, proj, mk, hexp]
      · simp [loop, proj, mk, hq]

end HeegaardFloer.AngleTorus
