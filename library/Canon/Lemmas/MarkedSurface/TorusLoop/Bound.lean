/-
An upper bound for the crossings of taut loops on the torus: the class `(a, b)` contains a loop
with at most `gcd a b - 1` crossings.
-/
import Canon.Lemmas.MarkedSurface.TorusLoop.Transport

/-!
# Loops on the torus with few crossings

The sine graph `θ ↦ (exp (i d θ), exp (i sin θ))` winds `d` times around the first factor of the
torus and crosses itself at most `|d| - 1` times; its images under the automorphisms of the torus
give loops of every class `(a, b) ≠ (0, 0)` with at most `gcd a b - 1` crossings.

* `MarkedSurface.sinePoint`: the points of the sine graph at which it can cross itself.
* `MarkedSurface.ncard_isCrossing_sine_le`: the sine graph has at most `|d| - 1` crossings.
* `MarkedSurface.exists_loop_of_class_ncard_le`: a loop of class `(a, b)` with at most
  `gcd a b - 1` crossings.
-/

open Set Filter Topology
open scoped Real

namespace MarkedSurface

/-- The point of the sine graph `θ ↦ (exp (i d θ), exp (i sin θ))` at the parameter
`π / 2 - π N / d`. -/
noncomputable def sinePoint (d N : ℤ) : Circle × Circle :=
  (Circle.exp (d * (π / 2 - π * N / d)), Circle.exp (Real.sin (π / 2 - π * N / d)))

/-- The points `sinePoint d N` depend only on `N` modulo `2 d`. -/
theorem sinePoint_add_mul {d : ℤ} (hd : d ≠ 0) (N q : ℤ) :
    sinePoint d (N + 2 * d * q) = sinePoint d N := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  unfold sinePoint
  have e1 : (d : ℝ) * (π / 2 - π * ((N + 2 * d * q : ℤ) : ℝ) / d) =
      d * (π / 2 - π * N / d) - ((d * q : ℤ) : ℝ) * (2 * π) := by
    push_cast
    field_simp
    ring
  have e2 : π / 2 - π * ((N + 2 * d * q : ℤ) : ℝ) / d = π / 2 - π * N / d - q * (2 * π) := by
    push_cast
    field_simp
    ring
  rw [e1, e2, Real.sin_sub_int_mul_two_pi]
  congr 1
  rw [Circle.exp_eq_exp]
  exact ⟨-(d * q), by push_cast; ring⟩

/-- The points `sinePoint d N` and `sinePoint d (-N)` agree. -/
theorem sinePoint_neg {d : ℤ} (hd : d ≠ 0) (N : ℤ) : sinePoint d (-N) = sinePoint d N := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  unfold sinePoint
  have e1 : (d : ℝ) * (π / 2 - π * ((-N : ℤ) : ℝ) / d) =
      d * (π / 2 - π * N / d) + (N : ℝ) * (2 * π) := by
    push_cast
    field_simp
    ring
  have e2 : π / 2 - π * ((-N : ℤ) : ℝ) / d = π / 2 + π * N / d := by
    push_cast
    ring
  have e3 : Real.sin (π / 2 + π * N / d) = Real.sin (π / 2 - π * N / d) := by
    rw [Real.sin_pi_div_two_sub, add_comm, Real.sin_add_pi_div_two]
  rw [e1, e2, e3]
  congr 1
  rw [Circle.exp_eq_exp]
  exact ⟨N, by ring⟩

/-- Every `sinePoint d N` with `N` not a multiple of `d` is a `sinePoint d r` with
`1 ≤ r ≤ |d| - 1`. -/
theorem exists_sinePoint_eq {d : ℤ} (hd : d ≠ 0) {N : ℤ} (hN : ¬ d ∣ N) :
    ∃ r ∈ Finset.Icc 1 (d.natAbs - 1), sinePoint d ((r : ℕ) : ℤ) = sinePoint d N := by
  have hD : (0 : ℤ) < |d| := abs_pos.2 hd
  have hnat : ((d.natAbs : ℕ) : ℤ) = |d| := Int.natCast_natAbs d
  have h2D : (0 : ℤ) < 2 * |d| := by positivity
  have hm0 := Int.emod_nonneg N h2D.ne'
  have hm1 := Int.emod_lt_of_pos N h2D
  have hm := Int.emod_add_mul_ediv N (2 * |d|)
  -- `2 * |d| * q` is `2 * d * q'`
  have habs : ∀ q : ℤ, ∃ q' : ℤ, 2 * |d| * q = 2 * d * q' := by
    intro q
    rcases abs_choice d with h | h
    · exact ⟨q, by rw [h]⟩
    · exact ⟨-q, by rw [h]; ring⟩
  have hne0 : N % (2 * |d|) ≠ 0 := by
    intro h0
    rw [h0, zero_add] at hm
    obtain ⟨q', hq'⟩ := habs (N / (2 * |d|))
    exact hN ⟨2 * q', by rw [← hm, hq']; ring⟩
  have hneD : N % (2 * |d|) ≠ |d| := by
    intro h0
    rw [h0] at hm
    obtain ⟨q', hq'⟩ := habs (N / (2 * |d|))
    rcases abs_choice d with h | h
    · exact hN ⟨1 + 2 * q', by rw [← hm, hq', h]; ring⟩
    · exact hN ⟨-1 + 2 * q', by rw [← hm, hq', h]; ring⟩
  rcases lt_or_gt_of_ne hneD with hlt | hgt
  · -- `N ≡ m` with `0 < m < |d|`
    refine ⟨(N % (2 * |d|)).toNat, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      omega
    · rw [Int.toNat_of_nonneg hm0]
      obtain ⟨q', hq'⟩ := habs (N / (2 * |d|))
      rw [← sinePoint_add_mul hd (N % (2 * |d|)) q', ← hq', hm]
  · -- `N ≡ -(2 |d| - m)` with `|d| < m < 2 |d|`
    refine ⟨(2 * |d| - N % (2 * |d|)).toNat, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      omega
    · rw [Int.toNat_of_nonneg (by omega)]
      obtain ⟨q', hq'⟩ := habs (N / (2 * |d|) + 1)
      rw [← sinePoint_neg hd, ← sinePoint_add_mul hd _ q', ← hq']
      congr 1
      linear_combination hm

/-- **The sine graph has few crossings.**  For an integer `d ≠ 0` the curve
`θ ↦ (exp (i d θ), exp (i sin θ))` is a loop on the torus of class `(d, 0)` that traverses once a
curve diagram with at most `|d| - 1` crossings. -/
theorem ncard_isCrossing_sine_le {d : ℤ} (hd : d ≠ 0) :
    ∃ c : C(Circle, Circle × Circle),
      Torus.loopClass c = ![d, 0] ∧ {x | IsCrossing ∅ (range c) x}.ncard ≤ d.natAbs - 1 ∧
      IsCurveDiagram ∅ (range c) ∧
      (∀ ζ ζ', c ζ = c ζ' → ζ = ζ' ∨ IsCrossing ∅ (range c) (c ζ)) ∧
      ∀ ζ, IsCrossing ∅ (range c) (c ζ) → ∃ e : OpenPartialHomeomorph (Circle × Circle) ℂ,
        c ζ ∈ e.source ∧ e (c ζ) = 0 ∧ e '' (range c ∩ e.source) = cross ∩ e.target ∧
        ∀ᶠ ξ in 𝓝 ζ, (e (c ξ)).im = 0 ∧ (c ξ = c ζ → ξ = ζ) := by
  obtain ⟨c, hc, hclass, hX, hC, hinj, hst⟩ := exists_loop_sine hd
  refine ⟨c, hclass, ?_, hC, hinj, hst⟩
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hsub : {x | IsCrossing ∅ (range c) x} ⊆
      (fun r : ℕ => sinePoint d (r : ℤ)) '' (Finset.Icc 1 (d.natAbs - 1) : Finset ℕ) := by
    intro x hx
    obtain ⟨ζ, rfl⟩ := hx.1
    obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective ζ
    rw [mem_ofPred_eq, hc θ₀, hX θ₀] at hx
    obtain ⟨θ₁, ⟨n, hn⟩, hs, hne⟩ := hx
    rw [Real.sin_eq_sin_iff] at hs
    obtain ⟨k, hk | hk⟩ := hs
    · exact absurd (show θ₀ - θ₁ = (k : ℤ) * (2 * π) by rw [hk]; ring) (hne k)
    · -- `θ₀ = π / 2 - π (n - k d) / d`
      have hθ : θ₀ = π / 2 - π * ((n - k * d : ℤ) : ℝ) / d := by
        have h1 : θ₁ = θ₀ + n * (2 * π) / d := by
          field_simp
          linarith
        rw [h1] at hk
        push_cast
        field_simp
        field_simp at hk
        linarith
      have hN : ¬ d ∣ n - k * d := by
        rintro ⟨j, hj⟩
        have hnd : n = d * (j + k) := by linarith
        refine hne (-(j + k)) ?_
        have h2 : (d : ℝ) * (θ₁ - θ₀) = d * ((j + k : ℤ) * (2 * π)) := by
          rw [hn, hnd]
          push_cast
          ring
        have h3 := mul_left_cancel₀ hd' h2
        push_cast at h3 ⊢
        linarith
      obtain ⟨r, hr, hrP⟩ := exists_sinePoint_eq hd hN
      rw [hc θ₀]
      refine ⟨r, hr, ?_⟩
      change sinePoint d (r : ℤ) = _
      rw [hrP, hθ]
      rfl
  calc {x | IsCrossing ∅ (range c) x}.ncard
      ≤ ((fun r : ℕ => sinePoint d (r : ℤ)) ''
          (Finset.Icc 1 (d.natAbs - 1) : Finset ℕ)).ncard :=
        ncard_le_ncard hsub ((Finset.finite_toSet _).image _)
    _ ≤ ((Finset.Icc 1 (d.natAbs - 1) : Finset ℕ) : Set ℕ).ncard :=
        ncard_image_le (Finset.finite_toSet _)
    _ = (Finset.Icc 1 (d.natAbs - 1)).card := ncard_coe_finset _
    _ = d.natAbs - 1 := by simp

/-- **A loop of each class with few crossings.**  For integers `a`, `b`, not both zero, some loop
on the torus of class `(a, b)` traverses once a curve diagram with at most `gcd a b - 1`
crossings. -/
theorem exists_loop_of_class_ncard_le {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ (C : Set (Circle × Circle)) (c : C(Circle, Circle × Circle)),
      Torus.loopClass c = ![a, b] ∧ {x | IsCrossing ∅ C x}.ncard ≤ Int.gcd a b - 1 ∧
      IsCurveDiagram ∅ C ∧ range c = C ∧
      (∀ ζ ζ', c ζ = c ζ' → ζ = ζ' ∨ IsCrossing ∅ C (c ζ)) ∧
      ∀ ζ, IsCrossing ∅ C (c ζ) → ∃ e : OpenPartialHomeomorph (Circle × Circle) ℂ,
        c ζ ∈ e.source ∧ e (c ζ) = 0 ∧ e '' (C ∩ e.source) = cross ∩ e.target ∧
        ∀ᶠ ξ in 𝓝 ζ, (e (c ξ)).im = 0 ∧ (c ξ = c ζ → ξ = ζ) := by
  have hd : (Int.gcd a b : ℤ) ≠ 0 := by
    intro h0
    have h0' : Int.gcd a b = 0 := by exact_mod_cast h0
    have := Int.gcd_eq_zero_iff.1 h0'
    rcases hab with h | h
    · exact h this.1
    · exact h this.2
  obtain ⟨p₀, hp₀⟩ := Int.gcd_dvd_left a b
  obtain ⟨q₀, hq₀⟩ := Int.gcd_dvd_right a b
  have hbez := Int.gcd_eq_gcd_ab a b
  have hdet : p₀ * Int.gcdA a b - -Int.gcdB a b * q₀ = 1 := by
    have h1 : (Int.gcd a b : ℤ) * (p₀ * Int.gcdA a b - -Int.gcdB a b * q₀) =
        (Int.gcd a b : ℤ) * 1 := by
      calc (Int.gcd a b : ℤ) * (p₀ * Int.gcdA a b - -Int.gcdB a b * q₀)
          = ((Int.gcd a b : ℤ) * p₀) * Int.gcdA a b + ((Int.gcd a b : ℤ) * q₀) * Int.gcdB a b := by
            ring
        _ = a * Int.gcdA a b + b * Int.gcdB a b := by rw [← hp₀, ← hq₀]
        _ = (Int.gcd a b : ℤ) * 1 := by rw [← hbez, mul_one]
    exact mul_left_cancel₀ hd h1
  obtain ⟨A, hA⟩ := Circle.exists_homeomorph_torus_of_det_eq_one p₀ (-Int.gcdB a b) q₀
    (Int.gcdA a b) hdet
  obtain ⟨c, hclass, hn, hC, hinj, hst⟩ := ncard_isCrossing_sine_le hd
  obtain ⟨hC', hr', hinj', hst'⟩ := loop_image A hC rfl hinj hst
  refine ⟨A '' range c, (A : C(Circle × Circle, Circle × Circle)).comp c, ?_, ?_, hC', hr', hinj',
    hst'⟩
  · rw [loopClass_comp_of_forall_eq (h := (A : C(Circle × Circle, Circle × Circle))) hA, hclass]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
      rw [mul_comm]
      exact hp₀.symm
    · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
      rw [mul_comm]
      exact hq₀.symm
  · rw [ncard_isCrossing_image]
    simpa using hn

end MarkedSurface
