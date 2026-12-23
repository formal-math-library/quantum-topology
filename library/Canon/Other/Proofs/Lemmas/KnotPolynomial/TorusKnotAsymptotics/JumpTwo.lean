import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnotAsymptotics.Growth
import Canon.Other.Proofs.Lemmas.NumberTheory.AlternatingGaussSum

/-!
# The periodic term of the torus knots of type `(2 m + 1, 2)`

For `q = 2` the denominator is `2 cosh (p z)`, and the sum of the residues is a nonzero multiple of
an alternating quadratic exponential sum, so the periodic term never vanishes and the weighted
Gauss sum is of order `N^(5/2)`.

## Main results

* `Canon.TorusKnotAsymptotics.jump_two_ne_zero`
* `Canon.TorusKnotAsymptotics.exists_gaussSum_two_ge`
-/

noncomputable section

open Complex Filter Topology Finset MeasureTheory

namespace Canon.TorusKnotAsymptotics

/-- For `q = 2` the denominator is twice a hyperbolic cosine. -/
theorem denom_two (p : ℕ) : denom p 2 = fun z : ℂ => 2 * cosh (p * z) := by
  funext z
  simp only [denom, expSum, sum_range_succ, sum_range_zero, zero_add, two_cosh]
  push_cast
  ring_nf

/-- Across a strip without poles on its sides the line integral changes by `2 π i` times the sum of
the residues. -/
theorem lineIntegral_sub_eq_sum {p q : ℕ} (hp : 0 < p) (hq : 2 ≤ q) (σ : ℂ) {N : ℕ} (hN : 0 < N)
    {a b : ℝ} (hab : a ≤ b) (ha : a = 0 ∨ a = height ∨ a = -height)
    (hb : b = 0 ∨ b = height ∨ b = -height) {S : Finset ℂ} (hS : ∀ c ∈ S, a < c.im ∧ c.im < b)
    (hzero : ∀ ζ : ℂ, a ≤ ζ.im → ζ.im ≤ b → denom p q (omega * ζ) = 0 → ζ ∈ S)
    (hS0 : ∀ c ∈ S, denom p q (omega * c) = 0) :
    lineIntegral p q σ N a - lineIntegral p q σ N b =
      2 * Real.pi * I * ∑ c ∈ S, numer p q σ N c / (omega * deriv (denom p q) (omega * c)) := by
  have hd : Differentiable ℂ fun ζ => denom p q (omega * ζ) :=
    differentiable_denom.comp (by fun_prop)
  have hnum : Differentiable ℂ (numer p q σ N) := by unfold numer gauss; fun_prop
  have hder : ∀ c : ℂ, deriv (fun ζ => denom p q (omega * ζ)) c =
      omega * deriv (denom p q) (omega * c) := fun c => by
    have h := (differentiable_denom (p := p) (q := q) (omega * c)).hasDerivAt.comp c
      ((hasDerivAt_id c).const_mul omega)
    rw [mul_one, Function.comp_def] at h
    rw [mul_comm]
    exact h.deriv
  have hsimple : ∀ c ∈ S, denom p q (omega * c) = 0 ∧
      deriv (fun ζ => denom p q (omega * ζ)) c ≠ 0 := fun c hc => ⟨hS0 c hc, by
    rw [hder]
    exact mul_ne_zero omega_ne_zero (deriv_denom_ne_zero hp (by omega) (hS0 c hc))⟩
  refine tendsto_nhds_unique (tendsto_rectIntegral_integrand hp hq σ hN ha hb)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    S.eventually_all.2 fun c _ => eventually_gt_atTop |c.re|] with T hT hre
  change _ = rectIntegral (fun ζ => numer p q σ N ζ / denom p q (omega * ζ)) a b T
  rw [rectIntegral_div_eq_sum hnum hd hab hT (S := S)
    (fun c hc => ⟨(hS c hc).1, (hS c hc).2, hre c hc⟩) (fun z _ => hzero z) hsimple, mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [hder, rectIntegral_inv_sub (hS c hc).1 (hS c hc).2 (hre c hc)]
  ring

variable {p N : ℕ}

theorem denom_two_pole_odd (hp : 0 < p) (k : ℤ) :
    denom p 2 (omega * pole p 2 (2 * k + 1)) = 0 := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have e : (p : ℂ) * (omega * pole p 2 (2 * k + 1)) = ((2 * k + 1) * Real.pi / 2 : ℂ) * I := by
    rw [pole, ← omega_sq]
    push_cast
    field_simp
  simp only [denom_two]
  rw [e, cosh_mul_I, cos_eq_zero_iff.2 ⟨k, rfl⟩, mul_zero]

theorem omega_mul_pole (k : ℤ) : omega * pole p 2 k = (Real.pi * k / (2 * p) : ℂ) * I := by
  rw [pole, ← omega_sq]
  push_cast
  ring

/-- The summand of the periodic term at the pole `k`. -/
def poleTerm (p N : ℕ) (k : ℤ) : ℂ :=
  (2 * p - k : ℂ) ^ 2 * sin (Real.pi * k / p) * exp (-(I * Real.pi * N * k ^ 2 / (4 * p))) /
    sin (Real.pi * k / 2)

theorem residue_eq (hp : 0 < p) (hN : 0 < N) (k : ℤ) :
    numer p 2 (Real.pi * I) N (pole p 2 (-k)) /
        (omega * deriv (denom p 2) (omega * pole p 2 (-k))) =
      -(Real.pi : ℂ) ^ 2 / (4 * (p : ℂ) ^ 2) / (2 * p * omega) * poleTerm p N k ∧
    numer p 2 (-(Real.pi * I)) N (pole p 2 k) /
        (omega * deriv (denom p 2) (omega * pole p 2 k)) =
      -(Real.pi : ℂ) ^ 2 / (4 * (p : ℂ) ^ 2) / (2 * p * omega) * poleTerm p N k := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hderiv : ∀ z : ℂ, deriv (denom p 2) z = 2 * p * sinh (p * z) := fun z => by
    rw [denom_two]
    refine (((hasDerivAt_id z).const_mul (p : ℂ)).ccosh.const_mul 2).deriv.trans ?_
    simp only [id, mul_one]
    ring
  have hg : ∀ x : ℂ, x ^ 2 = (k : ℂ) ^ 2 →
      gauss (width p 2 N) (Real.pi * x / (2 * p) * I) =
        exp (-(I * Real.pi * N * k ^ 2 / (4 * p))) := fun x hx => by
    rw [gauss, width]
    congr 1
    rw [mul_pow, I_sq, div_pow, mul_pow (Real.pi : ℂ), hx]
    push_cast
    field_simp
  have hs : sinh ((2 : ℕ) * ((Real.pi * k / (2 * p) : ℂ) * I)) = sin (Real.pi * k / p) * I := by
    rw [← sinh_mul_I]
    congr 1
    push_cast
    field_simp
  have hd : sinh ((p : ℂ) * ((Real.pi * k / (2 * p) : ℂ) * I)) = sin (Real.pi * k / 2) * I := by
    rw [← sinh_mul_I]
    congr 1
    field_simp
  simp only [numer, omega_mul_pole, hderiv, poleTerm, Int.cast_neg]
  constructor
  · rw [hg _ (neg_sq _), show (Real.pi * -(k : ℂ) / (2 * p)) * I =
      -((Real.pi * k / (2 * p) : ℂ) * I) by ring, mul_neg, mul_neg, sinh_neg, sinh_neg, hs, hd,
      show (-((Real.pi * k / (2 * p) : ℂ) * I) + Real.pi * I) ^ 2 =
        -(Real.pi : ℂ) ^ 2 / (4 * (p : ℂ) ^ 2) * (2 * p - k) ^ 2 by
          field_simp; ring_nf; rw [I_sq]; ring]
    field_simp
  · rw [hg _ rfl, hs, hd, show ((Real.pi * k / (2 * p) : ℂ) * I + -(Real.pi * I)) ^ 2 =
        -(Real.pi : ℂ) ^ 2 / (4 * (p : ℂ) ^ 2) * (2 * p - k) ^ 2 by
          field_simp; ring_nf; rw [I_sq]; ring]
    field_simp

theorem jump_two_eq_sum (hp : 0 < p) (hN : 0 < N) :
    jump p 2 N = 4 * Real.pi * I * (-(Real.pi : ℂ) ^ 2 / (4 * (p : ℂ) ^ 2) / (2 * p * omega)) *
      ∑ j ∈ range p, poleTerm p N (2 * (j : ℤ) + 1) := by
  classical
  have hM : (0 : ℝ) < (p * 2 : ℕ) := Nat.cast_pos.2 (by omega)
  have hinj : ∀ k k' : ℤ, pole p 2 k = pole p 2 k' → k = k' := fun k k' h => by
    have h := congrArg Complex.im h
    rw [pole_im, pole_im, mul_left_inj' height_pos.ne', div_left_inj' hM.ne'] at h
    exact_mod_cast h
  have him : ∀ j ∈ range p, 0 < (pole p 2 (2 * (j : ℤ) + 1)).im ∧
      (pole p 2 (2 * (j : ℤ) + 1)).im < height ∧
      -height < (pole p 2 (-(2 * (j : ℤ) + 1))).im ∧
      (pole p 2 (-(2 * (j : ℤ) + 1))).im < 0 := by
    intro j hj
    have h0 : (0 : ℝ) < ((2 * (j : ℤ) + 1 : ℤ) : ℝ) / (p * 2 : ℕ) :=
      div_pos (by positivity) hM
    have h1 : ((2 * (j : ℤ) + 1 : ℤ) : ℝ) / (p * 2 : ℕ) < 1 := by
      rw [div_lt_one hM]
      exact_mod_cast (show (2 * (j : ℤ) + 1) < ((p * 2 : ℕ) : ℤ) by
        have := mem_range.1 hj; push_cast; omega)
    rw [pole_im, pole_im, Int.cast_neg, neg_div, neg_mul]
    exact ⟨mul_pos h0 height_pos, mul_lt_of_lt_one_left height_pos h1,
      neg_lt_neg (mul_lt_of_lt_one_left height_pos h1), neg_neg_of_pos (mul_pos h0 height_pos)⟩
  have hfind : ∀ ζ : ℂ, denom p 2 (omega * ζ) = 0 → ∃ k : ℤ, ζ = pole p 2 k ∧ Odd k ∧
      (0 ≤ ζ.im → 0 ≤ k) ∧ (ζ.im ≤ height → k ≤ 2 * (p : ℤ)) ∧
      (ζ.im ≤ 0 → k ≤ 0) ∧ (-height ≤ ζ.im → -(2 * (p : ℤ)) ≤ k) := by
    intro ζ hz
    obtain ⟨k, rfl, hk⟩ := exists_pole_of_denom_eq_zero hp two_pos hz
    refine ⟨k, rfl, Int.not_even_iff_odd.1 fun h => hk (even_iff_two_dvd.1 h), fun h => ?_,
      fun h => ?_, fun h => ?_, fun h => ?_⟩
    all_goals rw [pole_im] at h
    · have := (div_nonneg_iff.1 (nonneg_of_mul_nonneg_left h height_pos)).resolve_right
        fun h' => not_le.2 hM h'.2
      exact_mod_cast this.1
    · have := (div_le_one hM).1 (le_of_mul_le_mul_right (h.trans_eq (one_mul _).symm) height_pos)
      have h' : (k : ℝ) ≤ ((2 * (p : ℤ) : ℤ) : ℝ) := by push_cast at this ⊢; linarith
      exact_mod_cast h'
    · have h' := nonpos_of_mul_nonpos_left h height_pos
      rw [div_le_iff₀ hM, zero_mul] at h'
      exact_mod_cast h'
    · rw [← neg_one_mul] at h
      have := le_of_mul_le_mul_right h height_pos
      rw [le_div_iff₀ hM] at this
      have h' : ((-(2 * (p : ℤ)) : ℤ) : ℝ) ≤ k := by push_cast at this ⊢; linarith
      exact_mod_cast h'
  rw [jump, lineIntegral_sub_eq_sum hp le_rfl _ hN (by linarith [height_pos])
      (Or.inr (Or.inr rfl)) (Or.inl rfl)
      (S := (range p).image fun j : ℕ => pole p 2 (-(2 * (j : ℤ) + 1))) (fun c hc => ?_)
      (fun ζ h1 h2 hz => ?_) (fun c hc => ?_),
    lineIntegral_sub_eq_sum hp le_rfl _ hN height_pos.le (Or.inl rfl) (Or.inr (Or.inl rfl))
      (S := (range p).image fun j : ℕ => pole p 2 (2 * (j : ℤ) + 1)) (fun c hc => ?_)
      (fun ζ h1 h2 hz => ?_) (fun c hc => ?_),
    sum_image fun i _ j _ h => by have := hinj _ _ h; omega,
    sum_image fun i _ j _ h => by have := hinj _ _ h; omega, ← mul_add, ← sum_add_distrib,
    mul_sum, mul_sum]
  · refine sum_congr rfl fun j _ => ?_
    rw [(residue_eq hp hN _).1, (residue_eq hp hN _).2]
    ring
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨(him j hj).1, (him j hj).2.1⟩
  · obtain ⟨k, rfl, ⟨i, rfl⟩, h0, hp2, -, -⟩ := hfind ζ hz
    have := h0 h1
    have := hp2 h2
    exact Finset.mem_image.2 ⟨i.toNat, mem_range.2 (by omega), congrArg _ (by omega)⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
    exact denom_two_pole_odd hp _
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨(him j hj).2.2.1, (him j hj).2.2.2⟩
  · obtain ⟨k, rfl, ⟨i, rfl⟩, -, -, h0, hp2⟩ := hfind ζ hz
    have := h0 h2
    have := hp2 h1
    exact Finset.mem_image.2 ⟨(-i - 1).toNat, mem_range.2 (by omega), congrArg _ (by omega)⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
    rw [show -(2 * (j : ℤ) + 1) = 2 * (-(j : ℤ) - 1) + 1 by ring]
    exact denom_two_pole_odd hp _

/-- The periodic term of the torus knot of type `(2 m + 1, 2)` vanishes at no colour. -/
theorem jump_two_ne_zero (m : ℕ) (hm : 0 < m) (hN : 0 < N) : jump (2 * m + 1) 2 N ≠ 0 := by
  set b := 2 * m + 1 with hb
  have hb' : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hbm : (b : ℂ) = 2 * (m : ℂ) + 1 := by rw [hb]; push_cast; ring
  set a : ℤ := -(N : ℤ) * ((m : ℤ) + 1)
  set E : ℤ → ℂ := fun n => exp (2 * Real.pi * I * n / b)
  have hE : ∀ n : ℤ, E n = ZMod.stdAddChar ((n : ℤ) : ZMod b) := fun n => by
    rw [ZMod.stdAddChar_coe]
  set φ : ℂ := exp (-(I * Real.pi * N * b / 4))
  set J : Finset ℤ := Icc (-(m : ℤ)) m
  set F := ∑ t ∈ J, (-1 : ℂ) ^ t.natAbs * t * E (a * t ^ 2 + t)
  have hF : F ≠ 0 := by
    refine ne_of_eq_of_ne (sum_congr rfl fun t _ => ?_)
      (AlternatingGaussSum.sum_neg_one_pow_mul_stdAddChar_ne_zero m hm (a : ZMod b))
    rw [hE]
    push_cast
    rfl
  -- the sum over the poles, indexed by `t = m - j`
  set g : ℤ → ℂ := fun t => (-1 : ℂ) ^ t.natAbs * (b + 2 * t : ℂ) ^ 2 *
    ((E t - E (-t)) / (2 * I)) * E (a * t ^ 2)
  have hterm : ∀ t : ℤ, poleTerm b N ((b : ℤ) - 2 * t) = (-1 : ℂ) ^ m * φ * g t := by
    intro t
    have hk : (((b : ℤ) - 2 * t : ℤ) : ℂ) = b - 2 * t := by push_cast; ring
    have hnum : sin (Real.pi * (((b : ℤ) - 2 * t : ℤ) : ℂ) / b) = (E t - E (-t)) / (2 * I) := by
      have hsd : E t - E (-t) = 2 * (sin (2 * Real.pi * t / b) * I) := by
        rw [← sinh_mul_I, two_sinh]
        simp only [E]
        congr 1 <;> congr 1 <;> push_cast <;> ring
      rw [hk, show (Real.pi : ℂ) * ((b : ℂ) - 2 * t) / b = Real.pi - 2 * Real.pi * t / b by
        field_simp, sin_pi_sub, hsd, eq_div_iff (mul_ne_zero two_ne_zero I_ne_zero)]
      ring
    have hden : sin (Real.pi * (((b : ℤ) - 2 * t : ℤ) : ℂ) / 2) =
        (-1 : ℂ) ^ m * (-1) ^ t.natAbs := by
      rw [hk, hbm, show (Real.pi : ℂ) * (2 * (m : ℂ) + 1 - 2 * t) / 2 =
        (((m : ℤ) - t : ℤ) : ℂ) * Real.pi + Real.pi / 2 by push_cast; ring, sin_add_pi_div_two,
        ← ofReal_intCast, ← ofReal_mul, ← ofReal_cos, Real.cos_int_mul_pi, ofReal_zpow,
        ofReal_neg, ofReal_one, zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast,
            div_eq_mul_inv,
        ← inv_zpow, inv_neg_one]
      congr 1
      rcases Int.natAbs_eq t with h | h <;> conv_lhs => rw [h]
      · rw [zpow_natCast]
      · rw [zpow_neg, zpow_natCast, ← inv_pow]; norm_num
    have hexp : exp (-(I * Real.pi * N * (((b : ℤ) - 2 * t : ℤ) : ℂ) ^ 2 / (4 * b))) =
        φ * E (a * t ^ 2) := by
      rw [← exp_add, exp_eq_exp_iff_exists_int]
      obtain ⟨w, hw⟩ := Int.even_mul_succ_self t
      refine ⟨(N : ℤ) * w, ?_⟩
      have hw' : (w : ℂ) + w = (t : ℂ) * ((t : ℂ) + 1) := by exact_mod_cast hw.symm
      rw [hk]
      simp only [a]
      push_cast
      field_simp
      linear_combination (-(4 : ℂ) * N * b) * hw' - (4 * (N : ℂ) * (t : ℂ) ^ 2) * hbm
    have hn : ((-1 : ℂ) ^ m * (-1) ^ t.natAbs)⁻¹ = (-1 : ℂ) ^ m * (-1) ^ t.natAbs := by
      rw [mul_inv, ← inv_pow, ← inv_pow]; norm_num
    rw [poleTerm, hnum, hden, hexp, div_eq_mul_inv, hn]
    simp only [g]
    rw [hk]
    ring
  have hreindex : ∑ j ∈ range b, poleTerm b N (2 * (j : ℤ) + 1) =
      (-1 : ℂ) ^ m * φ * ∑ t ∈ J, g t := by
    rw [mul_sum]
    refine sum_bij' (fun j _ => (m : ℤ) - j) (fun t _ => ((m : ℤ) - t).toNat) (fun j hj => ?_)
      (fun t ht => ?_) (fun j hj => ?_) (fun t ht => ?_) fun j hj => ?_
    all_goals simp only [J, mem_range, Finset.mem_Icc] at *
    · omega
    · omega
    · omega
    · omega
    · rw [← hterm]
      congr 1
      omega
  have hsum : ∑ t ∈ J, g t = 4 * b / I * F := by
    have hneg : ∀ f : ℤ → ℂ, ∑ t ∈ J, f (-t) = ∑ t ∈ J, f t := fun f =>
      sum_nbij' (fun t => -t) (fun t => -t) (fun t ht => by simp [J] at ht ⊢; omega)
        (fun t ht => by simp [J] at ht ⊢; omega) (fun t _ => neg_neg t) (fun t _ => neg_neg t)
        fun t _ => rfl
    set G : ℤ → ℂ := fun t => (-1 : ℂ) ^ t.natAbs * t * E (a * t ^ 2 + t) with hG
    have hEadd : ∀ x y, E x * E y = E (x + y) := fun x y => by
      simp only [E, ← exp_add]; push_cast; ring_nf
    have hpair : ∀ t, g t + g (-t) = 4 * b / I * (G t + G (-t)) := fun t => by
      simp only [g, hG, Int.natAbs_neg, neg_sq, neg_neg, ← hEadd]
      push_cast
      field_simp
      ring
    have h2 : ∑ t ∈ J, (g t + g (-t)) = 4 * b / I * ∑ t ∈ J, (G t + G (-t)) := by
      rw [mul_sum]; exact sum_congr rfl fun t _ => hpair t
    rw [sum_add_distrib, sum_add_distrib, hneg g, hneg G] at h2
    rw [show F = ∑ t ∈ J, G t from rfl]
    linear_combination h2 / 2
  rw [jump_two_eq_sum (by omega) hN, hreindex, hsum]
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp [hF, hb', hπ, omega_ne_zero, φ]

/-- The weighted Gauss sum of the torus knot of type `(2 m + 1, 2)` is at least of order
`N^(5/2)`. -/
theorem exists_gaussSum_two_ge (m : ℕ) (hm : 0 < m)
    (h0 : ∀ N, 0 < N → balanceSum (2 * m + 1) 2 N = 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N : ℕ in atTop,
      κ * (N : ℝ) ^ 2 * √N ≤ ‖gaussSum (2 * m + 1) 2 N‖ := by
  set p := 2 * m + 1 with hpm
  have hp : 0 < p := by omega
  have hpq : p.Coprime 2 := Nat.coprime_two_right.2 ⟨m, rfl⟩
  obtain ⟨r₀, -, hmin⟩ := exists_min_image (range (4 * (p * 2)))
    (fun r => ‖jump p 2 (r + 1)‖) (nonempty_range_iff.2 (by omega))
  set δ := ‖jump p 2 (r₀ + 1)‖
  have hδ : 0 < δ := norm_pos_iff.2 (jump_two_ne_zero m hm (by omega))
  obtain ⟨L, -, hlim⟩ := tendsto_axisIntegral hp (le_refl 2)
  set c : ℝ := Real.pi / (2 * (p * 2 : ℕ)) with hc
  have hc0 : 0 < c := by
    have : (0 : ℝ) < (p * 2 : ℕ) := Nat.cast_pos.2 (by omega)
    positivity
  have hw : ∀ N : ℕ, width p 2 N = c / N := fun N => by rw [width, hc]; ring
  have hw0 : Tendsto (fun N : ℕ => width p 2 N) atTop (𝓝 0) := by
    simp only [hw]; exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hεlim : Tendsto (fun N : ℕ => width p 2 N) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hw0, (eventually_gt_atTop 0).mono fun N hN =>
      width_pos hp two_pos hN⟩
  have hax : Tendsto (fun N : ℕ => 4 * Real.pi * ‖axisIntegral p 2 (width p 2 N)‖) atTop (𝓝 0) := by
    have hcont : Continuous fun ε : ℝ => ε * √ε := by fun_prop
    have h1 : Tendsto (fun N : ℕ => width p 2 N * √(width p 2 N)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (hcont.tendsto 0).comp hw0
    have h2 : Tendsto (fun N : ℕ => ‖axisIntegral p 2 (width p 2 N)‖) atTop (𝓝 0) := by
      have h := ((hlim.comp hεlim).norm.mul h1)
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hε := width_pos hp two_pos (p := p) (q := 2) hN
      simp only [Function.comp_apply, norm_div, norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (mul_pos hε (Real.sqrt_pos.2 hε))]
      exact div_mul_cancel₀ _ (mul_pos hε (Real.sqrt_pos.2 hε)).ne'
    simpa using h2.const_mul (4 * Real.pi)
  refine ⟨δ / 2 / (8 * √Real.pi * (c ^ 2 * √c)), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hax.eventually_le_const (half_pos hδ)] with N hN haxN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hε0 := width_pos hp two_pos (p := p) (q := 2) hN
  have hj : δ ≤ ‖jump p 2 N‖ := by
    obtain ⟨r, hr, he⟩ := exists_jump_eq hp (le_refl 2) hN
    rw [he]
    exact hmin r hr
  have hX : δ / 2 ≤
      ‖jump p 2 N + 4 * Real.pi * I * omega * axisIntegral p 2 (width p 2 N)‖ := by
    refine le_trans ?_ (norm_sub_le_norm_add _ _)
    have e : ‖4 * (Real.pi : ℂ) * I * omega * axisIntegral p 2 (width p 2 N)‖ =
        4 * Real.pi * ‖axisIntegral p 2 (width p 2 N)‖ := by
      simp [norm_omega, abs_of_pos Real.pi_pos]
    linarith
  have key := congrArg norm (four_mul_gaussSum hp (le_refl 2) hpq hN (h0 N hN))
  rw [norm_mul _ (jump p 2 N + _),
    show ‖exp (Real.pi * (p * 2 : ℕ) * N / 2 * I)‖ = 1 by rw [norm_exp]; simp, one_mul] at key
  rw [← key] at hX
  simp only [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hε0,
    abs_of_nonneg (Real.sqrt_nonneg _), RCLike.norm_ofNat] at hX
  rw [hw, show 4 * Real.pi * (c / N) = 2 ^ 2 * (Real.pi * (c / N)) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq two_pos.le, Real.sqrt_mul Real.pi_pos.le,
    Real.sqrt_div hc0.le] at hX
  have hsN : (0 : ℝ) < √N := Real.sqrt_pos.2 hN'
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc δ / 2 * (N : ℝ) ^ 2 * √N
      ≤ 4 * (c / N) ^ 2 * (2 * (√Real.pi * (√c / √N))) * ‖gaussSum p 2 N‖ * (N : ℝ) ^ 2 * √N := by
        gcongr
    _ = _ := by field_simp; ring

end Canon.TorusKnotAsymptotics

end
