import Canon.Lemmas.SmallIndexSubfactors.Obstructions.LinearRecursion
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.StableLine
import Mathlib.Tactic

/-!
# No infinite tail above a stable depth

Let a standard λ-lattice of modulus above `2` be stable at depth `k`, and let `A 0 n`, `n ≤ k`,
be covered modulo its basic ideal by projections `p i` with expectations `c i • ν`, `ν` a
projection, all `c i` below the larger root of `x² - x + d⁻²` (as at every genuine branch point).
Then no line above depth `k` can go on for ever: the quotient of two consecutive traces along it
is at most the smaller root.

The argument is elementary. Far along an infinite line the quotient of consecutive traces is
near the larger root. A projection `v` of the line at level `m + n` multiplies the shifted
algebra `A m (m + n)` into its own multiples, so it lies below the shift of one `p i`; comparing
with the trace of that shift against the previous projection bounds the quotient by `c i`.

## Main results

* `SmallIndexSubfactors.re_tr_le_mul_of_mul_eq`: the comparison of traces.
* `SmallIndexSubfactors.IsStablePair.tr_le_mul_of_isStableAt`: no infinite tail.
-/

open Filter

namespace SmallIndexSubfactors

open LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- The trace of the product of two projections is real and not negative. -/
theorem exists_tr_mul_eq_of_isStarProjection {p q : 𝔄} (hp : IsStarProjection p)
    (hq : IsStarProjection q) : ∃ r : ℝ, 0 ≤ r ∧ L.tr (p * q) = r := by
  have h : L.tr (p * q) = L.tr (star (p * q) * (p * q)) := by
    rw [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]
    conv_rhs => rw [mul_assoc, ← mul_assoc p p q, hp.isIdempotentElem.eq, L.tr_mul_comm,
      mul_assoc, hq.isIdempotentElem.eq]
  rw [h]
  by_cases h0 : p * q = 0
  · exact ⟨0, le_rfl, by rw [h0, mul_zero, map_zero, Complex.ofReal_zero]⟩
  · obtain ⟨r, hr, hr'⟩ := L.tr_star_mul_self_pos _ h0
    exact ⟨r, hr.le, hr'⟩

/-- If `v` lies below `w` in `A 0 J` and below a projection `p` whose expectation onto `A 0 J`
is `c • ν` for a projection `ν`, `0 ≤ c`, then `tr v ≤ c * tr w`. -/
theorem re_tr_le_mul_of_mul_eq {J : ℕ} {v w p ν : 𝔄} {c : ℝ} (hc : 0 ≤ c)
    (hv : IsStarProjection v) (hw : IsStarProjection w) (hwm : w ∈ L.alg 0 J)
    (hp : IsStarProjection p) (hν : IsStarProjection ν) (hvw : v * w = v) (hvp : v * p = v)
    (hcond : L.cond 0 J p = (c : ℂ) • ν) : (L.tr v).re ≤ c * (L.tr w).re := by
  have hwv : w * v = v := by
    have h := congrArg star hvw
    rwa [star_mul, hw.isSelfAdjoint.star_eq, hv.isSelfAdjoint.star_eq] at h
  have hd : IsStarProjection (w - v) :=
    ⟨by change (w - v) * (w - v) = w - v
        rw [sub_mul, mul_sub, mul_sub, hw.isIdempotentElem.eq, hvw, hwv, hv.isIdempotentElem.eq,
          sub_self, sub_zero],
      hw.isSelfAdjoint.sub hv.isSelfAdjoint⟩
  obtain ⟨r, hr, hr'⟩ := exists_tr_mul_eq_of_isStarProjection (L := L) hd hp
  obtain ⟨s, hs, hs'⟩ := exists_tr_mul_eq_of_isStarProjection (L := L) hw hν.one_sub
  have h1 : L.tr (w * p) = (c : ℂ) * L.tr (w * ν) := by
    rw [L.tr_mul_comm w p, ← L.tr_cond_mul 0 J p w hwm, hcond, smul_mul_assoc, map_smul,
      smul_eq_mul, L.tr_mul_comm ν w]
  rw [sub_mul, hvp, map_sub] at hr'
  rw [mul_sub, mul_one, map_sub] at hs'
  have e1 := congrArg Complex.re hr'
  have e2 := congrArg Complex.re hs'
  have e3 := congrArg Complex.re h1
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul] at e1 e2 e3
  nlinarith [mul_le_mul_of_nonneg_left (show (L.tr (w * ν)).re ≤ (L.tr w).re by linarith) hc]

/-- The iterates of the 2-shift are homomorphisms of star-algebras. -/
theorem exists_starAlgHom_eq_iterate_shift (t : ℕ) :
    ∃ φ : 𝔄 →⋆ₐ[ℂ] 𝔄, ∀ x, φ x = L.shift^[t] x := by
  induction t with
  | zero => exact ⟨StarAlgHom.id ℂ 𝔄, fun _ => rfl⟩
  | succ t ih =>
    obtain ⟨φ, hφ⟩ := ih
    refine ⟨L.shiftHom.comp φ, fun x => ?_⟩
    rw [Function.iterate_succ_apply', ← hφ]
    rfl

/-- The iterated 2-shift carries the expectation onto `A 0 j` to that onto
`A (2 t) (j + 2 t)`. -/
theorem cond_iterate_shift (t : ℕ) (j : ℕ) (x : 𝔄) :
    L.cond (2 * t) (j + 2 * t) (L.shift^[t] x) = L.shift^[t] (L.cond 0 j x) := by
  have hmem : ∀ y ∈ L.alg 0 j, L.shift^[t] y ∈ L.alg (2 * t) (j + 2 * t) := fun y hy => by
    simpa using (iterate_shift_mem_iff t).2 hy
  refine L.cond_eq_of_tr_mul_eq (hmem _ (L.cond_mem 0 j x)) fun z hz => ?_
  obtain ⟨y, hy, rfl⟩ := exists_iterate_shift_eq (i := 0) (j := j) t (by rwa [Nat.zero_add])
  obtain ⟨φ, hφ⟩ := exists_starAlgHom_eq_iterate_shift (L := L) t
  have hmul : ∀ u : 𝔄, L.shift^[t] u * L.shift^[t] y = L.shift^[t] (u * y) := fun u => by
    rw [← hφ, ← hφ, ← hφ, map_mul]
  rw [hmul, hmul, tr_iterate_shift, tr_iterate_shift, L.tr_cond_mul 0 j x y hy]

/-- **No infinite tail above a stable depth.** In a standard λ-lattice of modulus `d > 2` stable
at depth `k`, let projections `p i` of `A 0 n`, `2 ≤ n ≤ k`, add up to `1` modulo the basic
ideal and have expectations `c i • ν` onto `A 0 (n - 1)` with `c i` below the larger root `r₂` of
`x² - x + d⁻²`. Then along every line above depth `k` the quotient of consecutive traces is at
most the smaller root `r₁`. -/
theorem IsStablePair.tr_le_mul_of_isStableAt {k j n : ℕ} {h g ν : 𝔄}
    (P : IsStablePair L k j h g) (hst : L.IsStandard) (hs : IsStableAt L k) (hn : 2 ≤ n)
    (hnk : n ≤ k) {ι : Type*} (s : Finset ι) (p : ι → 𝔄) (c : ι → ℝ) (hν : IsStarProjection ν)
    (hp : ∀ i ∈ s, p i ∈ L.alg 0 n ∧ IsStarProjection (p i) ∧ 0 ≤ c i)
    (hcond : ∀ i ∈ s, L.cond 0 (n - 1) (p i) = (c i : ℂ) • ν)
    (hsum : 1 - ∑ i ∈ s, p i ∈ L.basicIdeal n) {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h12 : r₁ < r₂)
    (hroots : r₁ + r₂ = 1) (hprod : r₁ * r₂ = L.modulus⁻¹ ^ 2) (hc : ∀ i ∈ s, c i < r₂) :
    (L.tr g).re ≤ r₁ * (L.tr h).re := by
  by_contra hlt
  rw [not_le] at hlt
  have hk : 1 ≤ k := by omega
  obtain ⟨x, hx, hx'⟩ := L.exists_tr_eq_pos P.fst_proj
    (fun h0 => P.snd_ne (by rw [← P.mul_fst, h0, mul_zero]))
  obtain ⟨y, hy, hy'⟩ := L.exists_tr_eq_pos P.snd_proj P.snd_ne
  let u : ℕ → ℝ × ℝ := fun i => Nat.rec (x, y) (fun _ q => (q.2, q.2 - L.modulus⁻¹ ^ 2 * q.1)) i
  let t : ℕ → ℝ := fun i => (u i).1
  have hrec : ∀ i, t (i + 2) = t (i + 1) - L.modulus⁻¹ ^ 2 * t i := fun i => rfl
  have hstart : r₁ * t 0 < t 1 := by
    rw [hx', hy', Complex.ofReal_re, Complex.ofReal_re] at hlt
    exact hlt
  have hpos := pos_of_recursion h1 h12 hroots hprod hrec hx hstart
  have hev : ∀ᶠ i in atTop, ∀ i₀ ∈ s, c i₀ * t i < t (i + 1) :=
    (Filter.eventually_all_finset s).2 fun i₀ hi₀ =>
      eventually_mul_lt_of_recursion h1 h12 hroots hprod hrec hstart
        (hc i₀ hi₀)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  -- the level `2 T` of the shifted algebra
  set T := j + N with hT
  obtain ⟨a, ha⟩ : ∃ a, 2 * T = j + a := ⟨j + 2 * N, by omega⟩
  obtain ⟨l, hl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
  obtain ⟨w, v, v', hB, hw, hwp, Q, hv, hv'⟩ :=
    P.exists_line hk (t := t) hx' hy' hpos hrec a l
  have hB' := Q.isStableBelow hk hB
  have hJ : j + a + l + 1 = n + 2 * T := by omega
  have hwm : w ∈ L.alg 0 (2 * T) := by
    rw [ha]
    exact stableAlg_le_alg (by have := P.le; omega) hw
  -- `v'` multiplies the shifted algebra into its multiples
  have hchar : ∀ z ∈ L.alg 0 n, ∃ e : ℂ, v' * L.shift^[T] z = e • v' := by
    intro z hz
    have hz' : L.shift^[T] z ∈ L.alg (2 * T) (n + 2 * T) := by
      simpa using (iterate_shift_mem_iff T).2 hz
    have hzB : L.shift^[T] z ∈ stableAlg L k (j + a + l + 1) := by
      rw [hJ]
      exact hs.alg_le_stableAlg hk (by have := P.le; omega) (by omega) hz'
    obtain ⟨e, he⟩ := hB'.2 _ hzB
    refine ⟨e, ?_⟩
    rw [← he, mul_assoc, ← hst 0 (2 * T) (2 * T) (n + 2 * T) le_rfl (Nat.zero_le _) (by omega) w
      hwm _ hz', ← mul_assoc, hB'.1]
  obtain ⟨φ, hφ⟩ := exists_starAlgHom_eq_iterate_shift (L := L) T
  -- it kills the shifted ideal
  have hideal : ∀ z ∈ L.basicIdeal n, v' * L.shift^[T] z = 0 := by
    intro z hz
    refine Submodule.span_induction (p := fun z _ => v' * L.shift^[T] z = 0) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨y, hy, y', -, rfl⟩
      obtain ⟨e, he⟩ := hchar y hy
      have he0 : v' * L.shift^[T] (L.e (n - 1)) = 0 := by
        rw [iterate_shift_e T (by omega), show n - 1 + 2 * T = j + a + l by omega]
        simpa using Q.mul_e 1 (one_mem _)
      simp only [← hφ] at he he0 ⊢
      rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, he, smul_mul_assoc, he0, smul_zero,
        zero_mul]
    · rw [← hφ, map_zero, mul_zero]
    · intro y z _ _ hy hz
      rw [← hφ, map_add, hφ, hφ, mul_add, hy, hz, add_zero]
    · intro b z _ hz
      rw [← hφ, map_smul, hφ, mul_smul_comm, hz, smul_zero]
  -- it lies below one of the shifted projections
  obtain ⟨i₀, hi₀, hne⟩ : ∃ i ∈ s, v' * L.shift^[T] (p i) ≠ 0 := by
    by_contra h0
    push Not at h0
    have h2 := hideal _ hsum
    rw [← hφ, map_sub, map_sum, map_one, mul_sub, Finset.mul_sum, mul_one,
      Finset.sum_eq_zero (fun i hi => by rw [hφ]; exact h0 i hi), sub_zero] at h2
    exact Q.snd_ne h2
  obtain ⟨hpm, hpp, hc0⟩ := hp i₀ hi₀
  obtain ⟨e, he⟩ := hchar _ hpm
  have hvp : v' * L.shift^[T] (p i₀) = v' := by
    have h2 : e • v' = (e * e) • v' := by
      rw [← smul_smul, ← he, ← smul_mul_assoc, ← he, mul_assoc, ← hφ, ← map_mul,
        hpp.isIdempotentElem.eq]
    have h3 : (e - e * e) • v' = 0 := by rw [sub_smul, ← h2, sub_self]
    have h4 := (smul_eq_zero.1 h3).resolve_right Q.snd_ne
    have he0 : e ≠ 0 := fun h0 => hne (by rw [he, h0, zero_smul])
    have he1 : e = 1 := by
      have h5 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, h4]
      linear_combination -((mul_eq_zero.1 h5).resolve_left he0)
    rw [he, he1, one_smul]
  have hmemJ : L.cond 0 (j + a + l) (L.shift^[T] (p i₀)) =
      (c i₀ : ℂ) • L.shift^[T] ν := by
    have hz' : L.shift^[T] (p i₀) ∈ L.alg (2 * T) (n + 2 * T) := by
      simpa using (iterate_shift_mem_iff T).2 hpm
    rw [← L.cond_of_mem hz', L.cond_cond 0 (j + a + l) (2 * T) (n + 2 * T) (Nat.zero_le _)
      (by omega) (by omega), show j + a + l = n - 1 + 2 * T by omega, cond_iterate_shift,
      hcond i₀ hi₀, ← hφ, map_smul, hφ]
  have hle := re_tr_le_mul_of_mul_eq hc0 Q.snd_proj Q.fst_proj
    (stableAlg_le_alg (by have := P.le; omega) Q.fst_mem)
    (by simpa only [hφ] using hpp.map φ) (by simpa only [hφ] using hν.map φ) Q.mul_fst hvp hmemJ
  rw [hv, hv', Complex.ofReal_re, Complex.ofReal_re] at hle
  exact absurd hle (not_le.2 (hN (a + l) (by omega) i₀ hi₀))

end SmallIndexSubfactors
