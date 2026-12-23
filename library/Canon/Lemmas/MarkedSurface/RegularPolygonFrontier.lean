/-
The frontier of a regular polygon is the union of its edges.
-/
import Canon.Lemmas.MarkedSurface.HalfPlanePolygon

/-!
# The frontier of the regular polygons

The plane is the union of the `n` sectors spanned by two consecutive vertices of the regular
`n`-gon.  In such a sector the polygon is the triangle spanned by the origin and the two vertices,
and its frontier is the edge between them.

## Main results

* `Skein.zero_mem_interior_regularPolygon`: the origin is an interior point.
* `Skein.exists_eq_regularPolygonEdge`: every point of the frontier lies on an edge.
-/

open Set
open scoped Real

namespace Skein

variable {n : ℕ}

/-- Every point of the plane is a combination with non-negative coefficients of two consecutive
vertices of the regular `n`-gon. -/
theorem exists_eq_smul_regularPolygonVertex (hn : 3 ≤ n) (z : ℂ) :
    ∃ k < n, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      z = a • regularPolygonVertex n k + b • regularPolygonVertex n (k + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨θ, hθ0, hθ, hz⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 2 * π ∧
      z = ‖z‖ * Complex.exp (θ * Complex.I) := by
    rcases lt_or_ge z.arg 0 with h | h
    · refine ⟨z.arg + 2 * π, by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos], by linarith, ?_⟩
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one,
        Complex.norm_mul_exp_arg_mul_I]
    · exact ⟨z.arg, h, by linarith [Complex.arg_le_pi z, Real.pi_pos],
        (Complex.norm_mul_exp_arg_mul_I z).symm⟩
  set k := ⌊θ * n / (2 * π)⌋₊
  have hpi : 0 < 2 * π := by positivity
  have hk1 : 2 * π * k / n ≤ θ := by
    have := Nat.floor_le (show 0 ≤ θ * n / (2 * π) by positivity)
    rw [le_div_iff₀ hpi] at this
    rw [div_le_iff₀ hn']
    linarith
  have hk2 : θ ≤ 2 * π * (k + 1 : ℕ) / n := by
    have := (Nat.lt_floor_add_one (θ * n / (2 * π))).le
    rw [div_le_iff₀ hpi] at this
    rw [le_div_iff₀ hn']
    push_cast
    linarith
  have hkn : k < n := by
    refine (Nat.floor_lt (by positivity)).2 ?_
    rw [div_lt_iff₀ hpi]
    nlinarith
  have hd : 2 * π * (k + 1 : ℕ) / n - 2 * π * k / n = 2 * π / n := by
    push_cast
    ring
  have hlt : 2 * π / n < π := by
    rw [div_lt_iff₀ hn']
    nlinarith [Real.pi_pos]
  have hs : 0 < Real.sin (2 * π * (k + 1 : ℕ) / n - 2 * π * k / n) := by
    rw [hd]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt
  refine ⟨k, hkn, ‖z‖ * Real.sin (2 * π * (k + 1 : ℕ) / n - θ) /
      Real.sin (2 * π * (k + 1 : ℕ) / n - 2 * π * k / n),
    ‖z‖ * Real.sin (θ - 2 * π * k / n) / Real.sin (2 * π * (k + 1 : ℕ) / n - 2 * π * k / n),
    ?_, ?_, ?_⟩
  · exact div_nonneg (mul_nonneg (norm_nonneg z)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))) hs.le
  · exact div_nonneg (mul_nonneg (norm_nonneg z)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))) hs.le
  · rw [regularPolygonVertex_eq, regularPolygonVertex_eq]
    generalize 2 * π * (k + 1 : ℕ) / n = β at *
    generalize 2 * π * k / n = α at *
    conv_lhs => rw [hz]
    have hs' := hs.ne'
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re]
      field_simp
      rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
      ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_im]
      field_simp
      rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
      ring

/-- The cosine of an odd multiple of `π / n` is at most that of `π / n`. -/
theorem cos_odd_mul_pi_div_le (hn : n ≠ 0) {p : ℤ} (hp : Odd p) :
    Real.cos (p * π / n) ≤ Real.cos (π / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  obtain ⟨q, m, hq, hq1, hq2⟩ : ∃ q m : ℤ, p = q + m * (2 * n) ∧ -n ≤ q ∧ q ≤ n := by
    refine ⟨p.bmod (2 * n), p.bdiv (2 * n), ?_, ?_, ?_⟩
    · have := Int.bmod_add_bdiv p (2 * n)
      push_cast at this
      linarith
    · have := Int.le_bmod (x := p) (m := 2 * n) (by omega)
      omega
    · have := Int.bmod_lt (x := p) (m := 2 * n) (by omega)
      omega
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [hq] at hp
    exact Int.not_even_iff_odd.2 hp ⟨m * n, by ring⟩
  have h1 : (p * π / n : ℝ) = q * π / n + m * (2 * π) := by
    rw [hq]
    push_cast
    field_simp
  have h2 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq0
  have h3 : |(q : ℝ)| ≤ n := by exact_mod_cast abs_le.2 ⟨hq1, hq2⟩
  rw [h1, Real.cos_add_int_mul_two_pi, ← Real.cos_abs (q * π / n), abs_div, abs_mul,
    abs_of_pos Real.pi_pos, abs_of_pos hn']
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
  · rw [div_le_iff₀ hn', mul_comm]
    exact mul_le_mul_of_nonneg_left h3 Real.pi_pos.le
  · gcongr
    exact le_mul_of_one_le_left Real.pi_pos.le h2

/-- Two consecutive vertices `a` and `b` of the regular `n`-gon are those on which the scalar
product with `a + b` is largest. -/
theorem inner_regularPolygonVertex_le (hn : 3 ≤ n) (k j : ℕ) :
    (regularPolygonVertex n k + regularPolygonVertex n (k + 1)).re * (regularPolygonVertex n j).re +
        (regularPolygonVertex n k + regularPolygonVertex n (k + 1)).im *
          (regularPolygonVertex n j).im ≤
      1 + ((regularPolygonVertex n k).re * (regularPolygonVertex n (k + 1)).re +
        (regularPolygonVertex n k).im * (regularPolygonVertex n (k + 1)).im) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have key : ∀ i l : ℕ, (regularPolygonVertex n i).re * (regularPolygonVertex n l).re +
      (regularPolygonVertex n i).im * (regularPolygonVertex n l).im =
        Real.cos (2 * π * i / n - 2 * π * l / n) := fun i l => by
    rw [regularPolygonVertex_eq, regularPolygonVertex_eq, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im,
      Real.cos_sub]
  have h1 := key k j
  have h2 := key (k + 1) j
  have h3 := key k (k + 1)
  have h4 := Real.cos_add_cos (2 * π * k / n - 2 * π * j / n)
    (2 * π * (k + 1 : ℕ) / n - 2 * π * j / n)
  have h5 : (2 * π * k / n - 2 * π * j / n + (2 * π * (k + 1 : ℕ) / n - 2 * π * j / n)) / 2 =
      ((2 * (k - j) + 1 : ℤ) : ℝ) * π / n := by
    push_cast
    ring
  have h6 : (2 * π * k / n - 2 * π * j / n - (2 * π * (k + 1 : ℕ) / n - 2 * π * j / n)) / 2 =
      -(π / n) := by
    push_cast
    ring
  have h7 : 2 * π * k / n - 2 * π * (k + 1 : ℕ) / n = -(2 * (π / n)) := by
    push_cast
    ring
  rw [h5, h6, Real.cos_neg] at h4
  rw [h7, Real.cos_neg, Real.cos_two_mul] at h3
  have h8 := cos_odd_mul_pi_div_le (n := n) (by omega) (p := 2 * (k - j) + 1) ⟨k - j, rfl⟩
  have h9 : 0 ≤ Real.cos (π / n) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by have : 0 < π / n := by positivity
        linarith [Real.pi_pos]) (by
      rw [div_le_iff₀ hn']
      nlinarith [Real.pi_pos])
  rw [Complex.add_re, Complex.add_im, h3]
  nlinarith

/-- The scalar product of `u + v` with a combination of the points `u` and `v` of the unit
circle. -/
theorem inner_smul_add_smul {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (a b : ℝ) :
    (u + v).re * (a • u + b • v).re + (u + v).im * (a • u + b • v).im =
      (a + b) * (1 + (u.re * v.re + u.im * v.im)) := by
  have hu' : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hu, one_pow]
  have hv' : v.re * v.re + v.im * v.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hv, one_pow]
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  linear_combination a * hu' + b * hv'

/-- A point of the regular `n`-gon in the sector of two consecutive vertices lies in the triangle
that they span with the origin. -/
theorem add_le_one_of_mem_regularPolygon (hn : 3 ≤ n) {k : ℕ} {a b : ℝ}
    (h : a • regularPolygonVertex n k + b • regularPolygonVertex n (k + 1) ∈ regularPolygon n) :
    a + b ≤ 1 := by
  have hu := norm_regularPolygonVertex n k
  have hv := norm_regularPolygonVertex n (k + 1)
  have hc := one_add_inner_pos hu hv (regularPolygonVertex_succ_ne_neg hn k)
  have hle := inner_regularPolygonVertex_le hn k
  generalize regularPolygonVertex n k = u at *
  generalize regularPolygonVertex n (k + 1) = v at *
  have hlin : IsLinearMap ℝ fun w : ℂ => (u + v).re * w.re + (u + v).im * w.im :=
    ⟨fun x y => by simp only [Complex.add_re, Complex.add_im]; ring,
      fun c x => by simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring⟩
  have h1 : (u + v).re * (a • u + b • v).re + (u + v).im * (a • u + b • v).im ≤ _ :=
    convexHull_min (by rintro _ ⟨j, rfl⟩; exact hle j)
      (convex_halfSpace_le hlin (1 + (u.re * v.re + u.im * v.im))) h
  rw [inner_smul_add_smul hu hv] at h1
  exact le_of_mul_le_mul_right (h1.trans_eq (one_mul _).symm) hc

/-- The triangle spanned by the origin and two consecutive vertices lies in the regular polygon. -/
theorem smul_add_smul_mem_regularPolygon (hn : 3 ≤ n) {k : ℕ} (hk : k < n) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    a • regularPolygonVertex n k + b • regularPolygonVertex n (k + 1) ∈ regularPolygon n := by
  have hc : Convex ℝ (regularPolygon n) := convex_convexHull ℝ _
  have hv : ∀ j < n, regularPolygonVertex n j ∈ regularPolygon n ∧
      regularPolygonVertex n (j + 1) ∈ regularPolygon n := fun j hj => by
    have h0 := regularPolygonEdge_mem hj 0
    have h1 := regularPolygonEdge_mem hj 1
    rw [regularPolygonEdge] at h0 h1
    exact ⟨by simpa using h0, by simpa using h1⟩
  -- a combination with weights of sum at most one, of points of a convex set with the origin
  have key : ∀ {x y z : ℂ} {r s t : ℝ}, x ∈ regularPolygon n → y ∈ regularPolygon n →
      z ∈ regularPolygon n → 0 ≤ r → 0 ≤ s → 0 ≤ t → r + s + t = 1 →
      r • x + s • y + t • z ∈ regularPolygon n := fun {x y z r s t} hx hy hz hr hs ht h => by
    have h1 := hc.sum_mem (t := Finset.univ) (w := ![r, s, t]) (z := ![x, y, z])
      (fun i _ => by fin_cases i <;> assumption) (by simpa [Fin.sum_univ_three] using h)
      (fun i _ => by fin_cases i <;> assumption)
    simpa [Fin.sum_univ_three] using h1
  have h0 : (0 : ℂ) ∈ regularPolygon n := by
    obtain ⟨j, hj, x, y, hx, hy, h⟩ :=
      exists_eq_smul_regularPolygonVertex hn (-regularPolygonVertex n 0)
    have hs : 0 < 1 + x + y := by positivity
    have h1 := key (hv 0 (by omega)).1 (hv j hj).1 (hv j hj).2
      (r := (1 + x + y)⁻¹ * 1) (s := (1 + x + y)⁻¹ * x) (t := (1 + x + y)⁻¹ * y)
      (by positivity) (by positivity) (by positivity) (by field_simp)
    rwa [mul_smul, mul_smul, mul_smul, one_smul, add_assoc, ← smul_add, ← smul_add, ← h,
      add_neg_cancel, smul_zero] at h1
  have h1 := key h0 (hv k hk).1 (hv k hk).2 (r := 1 - a - b) (by linarith) ha hb (by ring)
  rwa [smul_zero, zero_add] at h1

/-- The centre is an interior point of the regular `n`-gon. -/
theorem zero_mem_interior_regularPolygon (hn : 3 ≤ n) : (0 : ℂ) ∈ interior (regularPolygon n) := by
  have hpos := fun k => one_add_inner_pos (norm_regularPolygonVertex n k)
    (norm_regularPolygonVertex n (k + 1)) (regularPolygonVertex_succ_ne_neg hn k)
  have hopen : IsOpen (⋂ k ∈ Finset.range n, {w : ℂ |
      (regularPolygonVertex n k + regularPolygonVertex n (k + 1)).re * w.re +
        (regularPolygonVertex n k + regularPolygonVertex n (k + 1)).im * w.im <
      1 + ((regularPolygonVertex n k).re * (regularPolygonVertex n (k + 1)).re +
        (regularPolygonVertex n k).im * (regularPolygonVertex n (k + 1)).im)}) :=
    isOpen_biInter_finset fun k _ => isOpen_lt (by fun_prop) continuous_const
  refine interior_maximal (fun w hw => ?_) hopen (mem_iInter₂.2 fun k _ => ?_)
  · obtain ⟨k, hk, a, b, ha, hb, rfl⟩ := exists_eq_smul_regularPolygonVertex hn w
    have h1 := mem_iInter₂.1 hw k (Finset.mem_range.2 hk)
    rw [mem_ofPred_eq, inner_smul_add_smul (norm_regularPolygonVertex n k)
      (norm_regularPolygonVertex n (k + 1))] at h1
    exact smul_add_smul_mem_regularPolygon hn hk ha hb
      (le_of_mul_le_mul_right (h1.le.trans_eq (one_mul _).symm) (hpos k))
  · simpa using hpos k

/-- **The frontier of the regular `n`-gon** consists of the points of its edges. -/
theorem exists_eq_regularPolygonEdge (hn : 3 ≤ n) {z : ℂ} (hz : z ∈ frontier (regularPolygon n)) :
    ∃ k < n, ∃ t, z = regularPolygonEdge n k t := by
  have hc : Convex ℝ (regularPolygon n) := convex_convexHull ℝ _
  have hclosed : IsClosed (regularPolygon n) := (finite_range _).isClosed_convexHull (𝕜 := ℝ)
  obtain ⟨k, hk, a, b, ha, hb, h⟩ := exists_eq_smul_regularPolygonVertex hn z
  have hab := add_le_one_of_mem_regularPolygon hn (h ▸ hclosed.frontier_subset hz)
  obtain hab | hab := hab.eq_or_lt
  · have hb1 : b ≤ 1 := by linarith
    refine ⟨k, hk, ⟨b, hb, hb1⟩, ?_⟩
    rw [h, regularPolygonEdge, AffineMap.lineMap_apply_module, eq_sub_of_add_eq hab]
  · have ht : 0 < (1 + (a + b)) / 2 := by linarith
    have h1 := smul_add_smul_mem_regularPolygon hn hk (a := ((1 + (a + b)) / 2)⁻¹ * a)
      (b := ((1 + (a + b)) / 2)⁻¹ * b) (by positivity) (by positivity) (by
        rw [← mul_add, inv_mul_le_one₀ ht]
        linarith)
    have h2 := hc.combo_interior_self_mem_interior (zero_mem_interior_regularPolygon hn) h1
      (a := 1 - (1 + (a + b)) / 2) (b := (1 + (a + b)) / 2) (by linarith) ht.le (by ring)
    rw [smul_zero, zero_add, mul_smul, mul_smul, ← smul_add, smul_inv_smul₀ ht.ne', ← h] at h2
    exact absurd h2 hz.2

end Skein
