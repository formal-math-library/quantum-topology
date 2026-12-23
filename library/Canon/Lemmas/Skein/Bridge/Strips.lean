/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.AffineWindow
import Canon.Skein.TangleRelations

/-!
# The two ribbons of a crossing as cross strips of a family of bands

Let a family of bands `c` carry the two ribbons of the standard crossing of a ball `ψ`
lengthwise, at a varying speed: the cross-section of the upper ribbon at `x` is the
cross-section of a band at the parameter `t₁ + c₁ * k x`, for an increasing function `k` with
`k x = 5 / 6 * x` near `± 3`, and likewise for the lower ribbon.  Reparametrising the bands
lengthwise makes the two speeds constant (`Skein.IsBandFamily.exists_affine_windows`): there is a
family of bands with the same points of which the two ribbons are cross strips in the sense of
`Skein.IsCrossStrip`.

The two windows of the parameters are shorter than a period, and apart from each other modulo
`1` when they lie on one band: parameters which differ by an integer give the same point of the
band, while the middle lines of the two ribbons are disjoint curves without double points of
the ball, on which `ψ` is injective.

## Main statements

* `Skein.Bridge.exists_pos_forall_sub_intCast_notMem`: two intervals no two points of which
  differ by an integer are apart modulo `1`.
* `Skein.Bridge.abs_window_lt_one`, `Skein.Bridge.window_sub_ne_intCast`: the windows of a band
  which carry curves of a ball.
* `Skein.Bridge.exists_crossStrips`: the family of bands with the two cross strips.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

namespace Bridge

/-! ### Intervals apart modulo `1` -/

/-- Two intervals no two points of which differ by an integer are apart modulo `1`: for some
`ε > 0` no translate by an integer of a point of one of them is within `ε` of the other. -/
theorem exists_pos_forall_sub_intCast_notMem {a₁ b₁ a₂ b₂ : ℝ}
    (h : ∀ s ∈ Icc a₁ b₁, ∀ s' ∈ Icc a₂ b₂, ∀ m : ℤ, s - s' ≠ m) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ s ∈ Icc a₁ b₁, ∀ m : ℤ, s - (m : ℝ) ∉ Ioo (a₂ - ε) (b₂ + ε)) ∧
      ∀ s' ∈ Icc a₂ b₂, ∀ m : ℤ, s' - (m : ℝ) ∉ Ioo (a₁ - ε) (b₁ + ε) := by
  set m₀ : ℤ := ⌊a₁ - b₂⌋ with hm₀
  have hlo : (m₀ : ℝ) < a₁ - b₂ :=
    lt_of_le_of_ne (Int.floor_le _) fun e =>
      h a₁ ⟨le_rfl, h₁⟩ b₂ ⟨h₂, le_rfl⟩ m₀ e.symm
  have hhi : b₁ - a₂ < (m₀ : ℝ) + 1 := by
    by_contra hge
    rw [not_lt] at hge
    have hfl : a₁ - b₂ < (m₀ : ℝ) + 1 := Int.lt_floor_add_one _
    -- the integer `m₀ + 1` is a difference of two points of the intervals
    set d : ℝ := (m₀ : ℝ) + 1 with hd
    refine h (max a₂ (a₁ - d) + d) ⟨?_, ?_⟩ (max a₂ (a₁ - d)) ⟨le_max_left _ _, ?_⟩ (m₀ + 1) ?_
    · linarith [le_max_right a₂ (a₁ - d)]
    · have : max a₂ (a₁ - d) ≤ b₁ - d := max_le (by linarith) (by linarith)
      linarith
    · exact max_le h₂ (by linarith)
    · push_cast
      ring
  refine ⟨min (a₁ - b₂ - m₀) (m₀ + 1 - (b₁ - a₂)), lt_min (by linarith) (by linarith), ?_, ?_⟩
  · rintro s ⟨hs1, hs2⟩ m ⟨hm1, hm2⟩
    have e1 := min_le_left (a₁ - b₂ - (m₀ : ℝ)) (m₀ + 1 - (b₁ - a₂))
    have e2 := min_le_right (a₁ - b₂ - (m₀ : ℝ)) (m₀ + 1 - (b₁ - a₂))
    have h1 : (m₀ : ℝ) < m := by linarith
    have h2 : (m : ℝ) < m₀ + 1 := by linarith
    have h1' : m₀ < m := by exact_mod_cast h1
    have h2' : m < m₀ + 1 := by exact_mod_cast h2
    omega
  · rintro s' ⟨hs1, hs2⟩ m ⟨hm1, hm2⟩
    have e1 := min_le_left (a₁ - b₂ - (m₀ : ℝ)) (m₀ + 1 - (b₁ - a₂))
    have e2 := min_le_right (a₁ - b₂ - (m₀ : ℝ)) (m₀ + 1 - (b₁ - a₂))
    have h1 : (m₀ : ℝ) < -m := by linarith
    have h2 : (-m : ℝ) < m₀ + 1 := by linarith
    have h1' : m₀ < -m := by exact_mod_cast h1
    have h2' : -m < m₀ + 1 := by exact_mod_cast h2
    omega

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} {c : Fin n → ℝ × ℝ → M} {ψ : EuclideanSpace ℝ (Fin 3) → M} {k : ℝ → ℝ}

/-! ### Windows of a band which carry curves of a ball -/

/-- The values of a family of bands at parameters whose first coordinates differ by an integer
are equal. -/
private theorem apply_add_intCast_of_isBandFamily (hc : IsBandFamily J c) (i : Fin n) (s t : ℝ)
    (m : ℤ) : c i (s + m, t) = c i (s, t) := by
  have h : Function.Periodic (fun s : ℝ => c i (s, t)) 1 := fun s => hc.2.1 i s t
  simpa using (h.int_mul m) s

/-- A point between the ends of a window `y ↦ t₀ + c₀ * k y`, `|y| ≤ 3`, is a point of the
window. -/
private theorem exists_window_eq (hk : Continuous k) (t₀ c₀ : ℝ) {s : ℝ}
    (hs : s ∈ uIcc (t₀ + c₀ * k (-3)) (t₀ + c₀ * k 3)) :
    ∃ x ∈ Icc (-3 : ℝ) 3, t₀ + c₀ * k x = s := by
  have hS : Continuous fun y : ℝ => t₀ + c₀ * k y := continuous_const.add (continuous_const.mul hk)
  obtain ⟨x, hx, hxs⟩ := intermediate_value_uIcc (f := fun y : ℝ => t₀ + c₀ * k y)
    hS.continuousOn hs
  rw [uIcc_of_le (by norm_num : (-3 : ℝ) ≤ 3)] at hx
  exact ⟨x, hx, hxs⟩

/-- A window of a band which carries, lengthwise, a curve of a ball without double points is
shorter than a period of the band. -/
theorem abs_window_lt_one (hc : IsBandFamily J c) (hinj : InjOn ψ standardBall)
    (hk : Continuous k) {i : Fin n} {t₀ c₀ : ℝ} {σ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ∀ x ∈ Icc (-3 : ℝ) 3, σ x ∈ standardBall) (hσi : InjOn σ (Icc (-3 : ℝ) 3))
    (h : ∀ x ∈ Icc (-3 : ℝ) 3, c i (t₀ + c₀ * k x, 0) = ψ (σ x)) :
    |t₀ + c₀ * k 3 - (t₀ + c₀ * k (-3))| < 1 := by
  have h3 : (-3 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
  -- no point of the window is a translate of its first point by a non-zero integer
  have key : ∀ m : ℤ, m ≠ 0 →
      t₀ + c₀ * k (-3) + m ∉ uIcc (t₀ + c₀ * k (-3)) (t₀ + c₀ * k 3) := by
    intro m hm hmem
    obtain ⟨x, hx, hxs⟩ := exists_window_eq hk t₀ c₀ hmem
    have h1 : ψ (σ x) = ψ (σ (-3)) := by
      rw [← h x hx, ← h (-3) h3, hxs]
      exact apply_add_intCast_of_isBandFamily hc i _ 0 m
    have h2 : x = -3 := hσi hx h3 (hinj (hσ x hx) (hσ _ h3) h1)
    rw [h2] at hxs
    have h4 : (m : ℝ) = 0 := by linarith
    exact hm (by exact_mod_cast h4)
  by_contra hge
  rw [not_lt] at hge
  rcases le_abs'.1 hge with h1 | h1
  · refine key (-1) (by norm_num) ?_
    rw [mem_uIcc]
    right
    push_cast
    constructor <;> linarith
  · refine key 1 one_ne_zero ?_
    rw [mem_uIcc]
    left
    push_cast
    constructor <;> linarith

/-- Two windows of one band which carry, lengthwise, two disjoint curves of a ball: no point of
one of them is a translate by an integer of a point of the other. -/
theorem window_sub_ne_intCast (hc : IsBandFamily J c) (hinj : InjOn ψ standardBall)
    (hk : Continuous k) {i : Fin n} {t₀ c₀ t₀' c₀' : ℝ} {σ τ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ∀ x ∈ Icc (-3 : ℝ) 3, σ x ∈ standardBall)
    (hτ : ∀ x ∈ Icc (-3 : ℝ) 3, τ x ∈ standardBall)
    (hne : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ y ∈ Icc (-3 : ℝ) 3, σ x ≠ τ y)
    (h : ∀ x ∈ Icc (-3 : ℝ) 3, c i (t₀ + c₀ * k x, 0) = ψ (σ x))
    (h' : ∀ y ∈ Icc (-3 : ℝ) 3, c i (t₀' + c₀' * k y, 0) = ψ (τ y)) {s s' : ℝ}
    (hs : s ∈ uIcc (t₀ + c₀ * k (-3)) (t₀ + c₀ * k 3))
    (hs' : s' ∈ uIcc (t₀' + c₀' * k (-3)) (t₀' + c₀' * k 3)) (m : ℤ) : s - s' ≠ m := by
  intro e
  obtain ⟨x, hx, hxs⟩ := exists_window_eq hk t₀ c₀ hs
  obtain ⟨y, hy, hys⟩ := exists_window_eq hk t₀' c₀' hs'
  have h1 : ψ (σ x) = ψ (τ y) := by
    rw [← h x hx, ← h' y hy, hxs, hys, show s = s' + m by linarith]
    exact apply_add_intCast_of_isBandFamily hc i _ 0 m
  exact hne x hx y hy (hinj (hσ x hx) (hτ y hy) h1)

/-! ### The middle lines of the two ribbons of the standard crossing -/

/-- The middle line of the upper ribbon lies in the standard ball. -/
private theorem overRibbon_zero_mem_standardBall {x : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3) :
    overRibbon (x, 0) ∈ standardBall := by
  have h0 := Real.smoothTransition.nonneg (1 - x * x)
  have h1 := Real.smoothTransition.le_one (1 - x * x)
  intro j
  fin_cases j
  · simpa [overRibbon] using abs_le.2 hx
  · simp [overRibbon]
  · simp only [overRibbon, hill]
    simp only [zero_div, add_zero]
    exact abs_le.2 ⟨by simp; linarith, by simp; linarith⟩

/-- The middle line of the lower ribbon lies in the standard ball. -/
private theorem underRibbon_zero_mem_standardBall {y : ℝ} (hy : y ∈ Icc (-3 : ℝ) 3) :
    underRibbon (y, 0) ∈ standardBall := by
  have h0 := Real.smoothTransition.nonneg (1 - y * y)
  have h1 := Real.smoothTransition.le_one (1 - y * y)
  intro j
  fin_cases j
  · simp [underRibbon]
  · simpa [underRibbon] using abs_le.2 hy
  · simp only [underRibbon, hill]
    simp only [zero_div, add_zero]
    exact abs_le.2 ⟨by simp; linarith, by simp; linarith⟩

/-- The middle line of the upper ribbon has no double point. -/
private theorem injective_overRibbon_zero : Injective fun x : ℝ => overRibbon (x, 0) := by
  intro x x' h
  have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  simpa [overRibbon] using this

/-- The middle line of the lower ribbon has no double point. -/
private theorem injective_underRibbon_zero : Injective fun y : ℝ => underRibbon (y, 0) := by
  intro y y' h
  have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  simpa [underRibbon] using this

/-- The middle lines of the two ribbons of the standard crossing do not meet. -/
private theorem overRibbon_zero_ne_underRibbon_zero (x y : ℝ) :
    overRibbon (x, 0) ≠ underRibbon (y, 0) := by
  intro h
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  simp only [overRibbon, underRibbon, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_div, add_zero] at h0 h1 h2
  rw [h0, ← h1] at h2
  simp only [hill, mul_zero, sub_zero, Real.smoothTransition.one] at h2
  norm_num at h2

/-! ### The cross strips -/

variable {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ}

/-- A family of bands which carries the two ribbons of the standard
crossing of an oriented ball `ψ` lengthwise, up to an increasing change `k` of the lengthwise
parameter which is linear near `± 3`, has the same points as a family of bands of which the two
ribbons are cross strips. -/
theorem exists_crossStrips (hc : IsBandFamily J c) (hinj : InjOn ψ standardBall)
    (hk : ContDiff ℝ ∞ k) (hk' : ∀ x, 0 < deriv k x) (hk3 : ∀ x, 14 / 5 ≤ |x| → k x = 5 / 6 * x)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      c i₁ (t₁ + c₁ * k x, s) = ψ (overRibbon (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      c i₂ (t₂ + c₂ * k y, s) = ψ (underRibbon (y, s))) :
    ∃ c' : Fin n → ℝ × ℝ → M, IsBandFamily J c' ∧ bandSet c' = bandSet c ∧
      IsCrossStrip c' ψ overRibbon ∧ IsCrossStrip c' ψ underRibbon := by
  have hkc : Continuous k := hk.continuous
  have hkd : Differentiable ℝ k := hk.differentiable (by simp)
  have hk3' : k 3 = 5 / 2 := by
    rw [hk3 3 (by rw [abs_of_pos] <;> norm_num)]
    norm_num
  have hkm3 : k (-3) = -(5 / 2) := by
    rw [hk3 (-3) (by rw [abs_neg, abs_of_pos] <;> norm_num)]
    norm_num
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the two windows, as a family
  obtain ⟨ι, hι⟩ : ∃ ι : Fin 2 → Fin n, ι = ![i₁, i₂] := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Fin 2 → ℝ, T = ![t₁, t₂] := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Fin 2 → ℝ, C = ![c₁, c₂] := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      σ = ![overRibbon, underRibbon] := ⟨_, rfl⟩
  have hC0 : ∀ j, C j ≠ 0 := by
    intro j
    fin_cases j
    · simpa [hC] using hc₁
    · simpa [hC] using hc₂
  have hwin : ∀ j, ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      c (ι j) (T j + C j * k x, s) = ψ (σ j (x, s)) := by
    intro j
    fin_cases j
    · simpa [hι, hT, hC, hσ] using hover
    · simpa [hι, hT, hC, hσ] using hunder
  have hσball : ∀ j, ∀ x ∈ Icc (-3 : ℝ) 3, σ j (x, 0) ∈ standardBall := by
    intro j
    fin_cases j
    · simpa [hσ] using fun x hx => overRibbon_zero_mem_standardBall hx
    · simpa [hσ] using fun x hx => underRibbon_zero_mem_standardBall hx
  have hσinj : ∀ j, Injective fun x : ℝ => σ j (x, 0) := by
    intro j
    fin_cases j
    · simpa [hσ] using injective_overRibbon_zero
    · simpa [hσ] using injective_underRibbon_zero
  have hσne : ∀ j j', j ≠ j' → ∀ x y : ℝ, σ j (x, 0) ≠ σ j' (y, 0) := by
    intro j j' hjj' x y
    fin_cases j <;> fin_cases j'
    · exact absurd rfl hjj'
    · simpa [hσ] using overRibbon_zero_ne_underRibbon_zero x y
    · simpa [hσ] using (overRibbon_zero_ne_underRibbon_zero y x).symm
    · exact absurd rfl hjj'
  have hS : ∀ j, ContDiff ℝ ∞ fun y : ℝ => T j + C j * k y := fun j =>
    contDiff_const.add (contDiff_const.mul hk)
  have hSd : ∀ j y, deriv (fun y : ℝ => T j + C j * k y) y = C j * deriv k y := fun j y =>
    (((hkd y).hasDerivAt.const_mul (C j)).const_add (T j)).deriv
  have hS' : ∀ j, (∀ y ∈ Icc (-3 : ℝ) 3, 0 < deriv (fun y : ℝ => T j + C j * k y) y) ∨
      ∀ y ∈ Icc (-3 : ℝ) 3, deriv (fun y : ℝ => T j + C j * k y) y < 0 := by
    intro j
    rcases lt_or_gt_of_ne (hC0 j) with hneg | hpos
    · right
      intro y _
      rw [hSd]
      exact mul_neg_of_neg_of_pos hneg (hk' y)
    · left
      intro y _
      rw [hSd]
      exact mul_pos hpos (hk' y)
  have h1 : ∀ j, |T j + C j * k 3 - (T j + C j * k (-3))| < 1 := fun j =>
    abs_window_lt_one hc hinj hkc (hσball j) (hσinj j).injOn fun x hx => hwin j x hx 0 hz
  -- two windows of one band are apart
  obtain ⟨ε, hε, hdisj⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ j j', j ≠ j' → ι j = ι j' →
      ∀ s ∈ uIcc (T j + C j * k (-3)) (T j + C j * k 3), ∀ m : ℤ, s - (m : ℝ) ∉
        Ioo (min (T j' + C j' * k (-3)) (T j' + C j' * k 3) - ε)
          (max (T j' + C j' * k (-3)) (T j' + C j' * k 3) + ε) := by
    by_cases hi : ι 0 = ι 1
    · have hno : ∀ s ∈ Icc (min (T 0 + C 0 * k (-3)) (T 0 + C 0 * k 3))
          (max (T 0 + C 0 * k (-3)) (T 0 + C 0 * k 3)),
          ∀ s' ∈ Icc (min (T 1 + C 1 * k (-3)) (T 1 + C 1 * k 3))
            (max (T 1 + C 1 * k (-3)) (T 1 + C 1 * k 3)), ∀ m : ℤ, s - s' ≠ m := by
        intro s hs s' hs' m
        refine window_sub_ne_intCast hc hinj hkc (i := ι 0) (hσball 0) (hσball 1)
          (fun x _ y _ => hσne 0 1 (by decide) x y) (fun x hx => hwin 0 x hx 0 hz)
          (fun y hy => ?_) hs hs' m
        rw [hi]
        exact hwin 1 y hy 0 hz
      obtain ⟨ε, hε, h01, h10⟩ := exists_pos_forall_sub_intCast_notMem hno min_le_max min_le_max
      refine ⟨ε, hε, fun j j' hjj' _ s hs m => ?_⟩
      fin_cases j <;> fin_cases j'
      · exact absurd rfl hjj'
      · exact h01 s hs m
      · exact h10 s hs m
      · exact absurd rfl hjj'
    · refine ⟨1, one_pos, fun j j' hjj' hιjj' => ?_⟩
      fin_cases j <;> fin_cases j'
      · exact absurd rfl hjj'
      · exact absurd hιjj' hi
      · exact absurd hιjj'.symm hi
      · exact absurd rfl hjj'
  obtain ⟨c', hc', hset, hwin', -⟩ := hc.exists_affine_windows ι (y₀ := fun _ => -3)
    (y₁ := fun _ => 3) (S := fun j y => T j + C j * k y) (fun _ => by norm_num) hS hS' h1 hε hdisj
  -- the affine windows are cross strips
  have hstrip : ∀ j, IsCrossStrip c' ψ (σ j) := by
    intro j
    refine ⟨ι j, T j, 5 / 6 * C j, 1, mul_ne_zero (by norm_num) (hC0 j), abs_one,
      fun t ht s hs => ?_⟩
    have h2 := hwin' j t ht s
    have e : T j + C j * k (-3) + (T j + C j * k 3 - (T j + C j * k (-3))) / (3 - -3) * (t - -3) =
        T j + 5 / 6 * C j * t := by
      rw [hk3', hkm3]
      ring
    rw [e] at h2
    rw [one_mul, h2]
    exact hwin j t ht s hs
  have h0 := hstrip 0
  have h1' := hstrip 1
  rw [hσ] at h0 h1'
  exact ⟨c', hc', hset, h0, h1'⟩

end Bridge

end Skein
