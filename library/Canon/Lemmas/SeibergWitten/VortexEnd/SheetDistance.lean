/-
Sheets of a curve near an end that turn round each other as often as possible.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.NoBranching
import Canon.Lemmas.SeibergWitten.VortexEnd.Exponents

/-!
# The distances of sheets

The sheets of a holomorphic curve near an end at an elliptic orbit turn round each other.  The
rotation number of the orbit bounds the number of turns.  If this bound is reached, then the
distances of the sheets are comparable to their sizes.

## Main result

* `SeibergWitten.VortexEnd.exists_le_norm_sub`: the distances.
-/

open Complex EmbeddedContact.Ends Filter Function Topology
open scoped Real

namespace SeibergWitten.VortexEnd

variable {τ φ S : ℝ} {n : ℕ}

/-- A function turns as often as its leading term. -/
theorem eventually_hasWinding {N : ℕ} {f : ℂ → ℂ} (hf : ContinuousOn f {b | S < b.re})
    (hfN : ∀ b : ℂ, S < b.re → f (b + N * τ * I) = exp (-(N * φ * I)) * f b) {μ : ℝ} {w : ℤ} {c : ℂ}
    (hc : c ≠ 0) (hw : N * (φ - μ * τ) = 2 * π * w)
    (h : Tendsto (fun b => exp (μ * b) * f b) (comap re atTop) (𝓝 c)) :
    ∀ᶠ s : ℝ in atTop, HasWinding (fun t => exp (φ * t * I) * f (s + τ * t * I)) N w := by
  have h1 : ∀ᶠ b in comap re atTop, ‖exp (μ * b) * f b - c‖ < ‖c‖ :=
    (tendsto_iff_norm_sub_tendsto_zero.1 h).eventually_lt_const (norm_pos_iff.2 hc)
  obtain ⟨s₀, h1⟩ := eventually_atTop.1 (eventually_comap.1 h1)
  have hg : HasWinding (fun t : ℝ => c * exp ((φ - μ * τ : ℝ) * t * I)) N w := by
    refine HasWinding.const_mul ⟨fun _ => exp_ne_zero _, fun t => (φ - μ * τ) * t / (2 * π),
      by fun_prop, fun t => ?_, ?_⟩ hc
    · rw [← ofReal_mul, norm_exp_ofReal_mul_I, ofReal_one, one_mul]
      congr 2
      push_cast
      field_simp
    · simp only [mul_zero, zero_div, sub_zero]
      rw [mul_comm, hw, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  filter_upwards [eventually_gt_atTop S, eventually_ge_atTop s₀] with s hs hs'
  have hre (t : ℝ) : (s + τ * t * I : ℂ).re = s := by simp
  refine hg.of_norm_sub_lt (by fun_prop) ?_ ?_ ?_ (r := Real.exp (-(μ * s))) fun t => ?_
  · simp only [ofReal_zero, mul_zero, zero_mul, exp_zero, mul_one]
    have h2 : ((φ - μ * τ : ℝ) * (N : ℝ) * I : ℂ) = w * (2 * π * I) := by
      rw [← ofReal_mul, mul_comm _ (N : ℝ), hw]
      push_cast
      ring
    rw [h2, exp_int_mul_two_pi_mul_I, mul_one]
  · exact Continuous.mul (by fun_prop)
      (hf.comp_continuous (by fun_prop) fun t => hs.trans_eq (hre t).symm)
  · have h2 := hfN s (by simpa using hs)
    have h3 : (s + τ * (N : ℝ) * I : ℂ) = s + N * τ * I := by push_cast; ring
    have h4 : (φ * (N : ℝ) * I + -(N * φ * I) : ℂ) = 0 := by push_cast; ring
    rw [h3, h2, ← mul_assoc, ← exp_add, h4]
    simp
  · have h2 : (Real.exp (-(μ * s)) * exp ((φ - μ * τ : ℝ) * t * I) * exp (μ * (s + τ * t * I)) :
        ℂ) = exp (φ * t * I) := by
      rw [ofReal_exp, ← exp_add, ← exp_add]
      congr 1
      push_cast
      ring
    have h3 : exp (φ * t * I) * f (s + τ * t * I) - Real.exp (-(μ * s)) *
        (c * exp ((φ - μ * τ : ℝ) * t * I)) = Real.exp (-(μ * s)) * exp ((φ - μ * τ : ℝ) * t * I) *
          (exp (μ * (s + τ * t * I)) * f (s + τ * t * I) - c) := by
      rw [← h2]
      ring
    rw [h3, norm_mul, norm_mul, norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I, mul_one, mul_one,
      norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_lt_mul_of_pos_left (h1 s hs' _ (hre t)) (Real.exp_pos _)

/-- The size of a sheet which closes up after `d` periods, compared with the bound for its
windings. -/
private theorem exists_eventually_le (hτ : 0 < τ) {d m : ℕ} (hd : 0 < d) (hm : 0 < m) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {b | S < b.re})
    (hfd : ∀ b : ℂ, S < b.re → f (b + d * τ * I) = exp (-(d * φ * I)) * f b)
    (h0 : Tendsto f (comap re atTop) (𝓝 0)) {μ : ℝ} {w : ℤ}
    (hw : (d * m : ℕ) * (φ - μ * τ) = 2 * π * w) :
    (m * ⌊d * (φ / (2 * π))⌋ ≤ w → ∃ C, ∀ᶠ b in comap re atTop, ‖exp (μ * b) * f b‖ ≤ C) ∧
      (m * ⌊d * (φ / (2 * π))⌋ < w →
        Tendsto (fun b => exp (μ * b) * f b) (comap re atTop) (𝓝 0)) := by
  obtain h | ⟨μ', p, c, hμ', -, hp, h⟩ := exists_tendsto_exp_mul hτ hd hf hfd h0
  · have h1 : ∀ᶠ b in comap re atTop, exp (μ * b) * f b = 0 := by
      filter_upwards [preimage_mem_comap (Ioi_mem_atTop S)] with b hb
      rw [h b hb, mul_zero]
    exact ⟨fun _ => ⟨0, h1.mono fun b hb => by rw [hb, norm_zero]⟩,
      fun _ => tendsto_const_nhds.congr' (h1.mono fun b hb => hb.symm)⟩
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1 : -p ≤ ⌊d * (φ / (2 * π))⌋ := by
    rw [Int.le_floor]
    push_cast
    rw [← mul_div_assoc, le_div_iff₀ Real.two_pi_pos]
    nlinarith [mul_pos hd' (mul_pos hμ' hτ)]
  have h2 : (m : ℝ) * -p ≤ m * ⌊d * (φ / (2 * π))⌋ := mul_le_mul_of_nonneg_left (mod_cast h1) hm'.le
  have h3 : (μ' - μ) * (d * m * τ) = (w - m * -p) * (2 * π) := by
    push_cast at hw
    linear_combination hw + m * hp
  have h4 (b : ℂ) : exp (μ * b) * f b = exp ((μ - μ' : ℝ) * b) * (exp (μ' * b) * f b) := by
    rw [← mul_assoc, ← exp_add]
    push_cast
    congr 2
    ring
  have h5 (b : ℂ) : ‖exp ((μ - μ' : ℝ) * b)‖ = Real.exp ((μ - μ') * b.re) := by
    rw [norm_exp, re_ofReal_mul]
  refine ⟨fun hw => ⟨‖c‖ + 1, ?_⟩, fun hw => ?_⟩
  · have hw : (m * ⌊d * (φ / (2 * π))⌋ : ℝ) ≤ w := mod_cast hw
    have h6 : μ ≤ μ' := sub_nonneg.1 (nonneg_of_mul_nonneg_left
      (h3.ge.trans' (mul_nonneg (by linarith) Real.two_pi_pos.le)) (by positivity))
    filter_upwards [h.norm.eventually_le_const (lt_add_one _), preimage_mem_comap (Ioi_mem_atTop 0)]
      with b h7 (h8 : 0 < b.re)
    rw [h4, norm_mul, h5]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h6) h8.le))).trans h7
  · have hw : (m * ⌊d * (φ / (2 * π))⌋ : ℝ) < w := mod_cast hw
    have h6 : μ < μ' := sub_pos.1 (pos_of_mul_pos_left
      (h3.ge.trans_lt' (mul_pos (by linarith) Real.two_pi_pos)) (by positivity))
    have h7 : Tendsto (fun b => exp ((μ - μ' : ℝ) * b)) (comap re atTop) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [h5]
      exact Real.tendsto_exp_atBot.comp (tendsto_comap.const_mul_atTop_of_neg (sub_neg.2 h6))
    simpa only [h4, zero_mul] using h7.mul h

/-- **Sheets with many windings** are far from each other: the distances are comparable to the
sizes. -/
theorem exists_le_norm_sub (hτ : 0 < τ) {a : Fin n → ℂ → ℂ}
    (ha : ∀ i, DifferentiableOn ℂ (a i) {b | S < b.re})
    (hp : ∃ σ : Equiv.Perm (Fin n), ∀ i b, S < b.re →
      a i (b + τ * I) = exp (-(φ * I)) * a (σ i) b)
    (h0 : ∀ i, Tendsto (a i) (comap re atTop) (𝓝 0))
    (hi : ∀ b : ℂ, S < b.re → Injective fun i => a i b) {W : ℤ}
    (hW : ∀ᶠ s : ℝ in atTop, HasWinding (fun t => pairProduct fun i =>
      exp (φ * t * I) * a i (s + τ * t * I)) 1 W)
    (hb : ∀ (l : ℕ) (b : Fin l → ℕ), (∀ i, 0 < b i) → ∑ i, b i = n →
      writheBound (φ / (2 * π)) b ≤ W) :
    ∃ c S' : ℝ, 0 < c ∧ S ≤ S' ∧ ∀ i j, i ≠ j → ∀ b : ℂ, S' < b.re →
      c * ‖a i b‖ ≤ ‖a i b - a j b‖ := by
  obtain ⟨σ, hσ⟩ := hp
  obtain ⟨l, r, d, hd, he⟩ := exists_cycles σ
  let e := Equiv.ofBijective _ he
  let N := ∏ i, d i
  have hN : 0 < N := Finset.prod_pos fun i _ => (hd i).1
  choose m hm using fun i => Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  have hm (i) : d i * m i = N := (hm i).symm
  have hcycle (p : (c : Fin l) × Fin (d c)) : (σ ^ d p.1) (e p) = e p := by
    show (σ ^ d p.1) ((σ ^ (p.2 : ℕ)) (r p.1)) = (σ ^ (p.2 : ℕ)) (r p.1)
    rw [← Equiv.Perm.mul_apply, (Commute.pow_pow_self σ _ _).eq, Equiv.Perm.mul_apply, (hd _).2]
  have hd' (p : (c : Fin l) × Fin (d c)) (b : ℂ) (hb : S < b.re) :
      a (e p) (b + d p.1 * τ * I) = exp (-(d p.1 * φ * I)) * a (e p) b := by
    rw [apply_add_nat hσ _ _ _ hb, hcycle]
  have hN' (i : Fin n) (b : ℂ) (hb : S < b.re) :
      a i (b + N * τ * I) = exp (-(N * φ * I)) * a i b := by
    obtain ⟨p, rfl⟩ := e.surjective i
    rw [apply_add_nat hσ _ _ _ hb, ← hm p.1, pow_mul,
      Equiv.Perm.pow_apply_eq_self_of_apply_eq_self (hcycle p)]
  have hpair (i j : Fin n) : ∃ (μ : ℝ) (w : ℤ) (c : ℂ), i ≠ j → c ≠ 0 ∧
      N * (φ - μ * τ) = 2 * π * w ∧
        Tendsto (fun b => exp (μ * b) * (a i b - a j b)) (comap re atTop) (𝓝 c) := by
    by_cases hij : i = j
    · exact ⟨0, 0, 0, fun h => (h hij).elim⟩
    obtain h | ⟨μ, p, c, -, hc, hp, h⟩ := exists_tendsto_exp_mul hτ hN ((ha i).sub (ha j))
      (fun b hb => by simp only [Pi.sub_apply]; rw [hN' i b hb, hN' j b hb, mul_sub])
      (by have := (h0 i).sub (h0 j); rw [sub_zero] at this; exact this)
    · have h1 : S < ((S + 1 : ℝ) : ℂ).re := by simp
      exact (hij (hi _ h1 (sub_eq_zero.1 (h _ h1)))).elim
    · refine ⟨μ, -p, c, fun _ => ⟨hc, ?_, h⟩⟩
      push_cast
      linarith
  choose μ w c hpair using hpair
  have hsize (p : (i : Fin l) × Fin (d i)) {i j : Fin n} (hij : i ≠ j) :=
    exists_eventually_le hτ (hd p.1).1 (Nat.pos_of_mul_pos_left ((hm p.1).symm ▸ hN)) (ha (e p))
      (hd' p) (h0 (e p)) (μ := μ i j) (w := w i j) (by rw [hm]; exact (hpair _ _ hij).2.1)
  have hle (p q : (i : Fin l) × Fin (d i)) (hpq : p ≠ q) : w (e p) (e q) ≤
      max (m p.1 * ⌊d p.1 * (φ / (2 * π))⌋) (m q.1 * ⌊d q.1 * (φ / (2 * π))⌋) := by
    have hpq := e.injective.ne hpq
    by_contra! h
    obtain ⟨hc, -, h1⟩ := hpair _ _ hpq
    have h2 := ((hsize p hpq).2 (max_lt_iff.1 h).1).sub ((hsize q hpq).2 (max_lt_iff.1 h).2)
    simp only [← mul_sub, sub_zero] at h2
    have : (comap re atTop).NeBot := atTop_neBot.comap_of_surj re_surjective
    exact hc (tendsto_nhds_unique h1 h2)
  have hsum : N * W = ∑ p, ∑ q with q ≠ p, w (e p) (e q) := by
    have h1 : ∀ᶠ s : ℝ in atTop, ∀ p q, p ≠ q → HasWinding (fun t => exp (φ * t * I) *
        a (e p) (s + τ * t * I) - exp (φ * t * I) * a (e q) (s + τ * t * I)) N (w (e p) (e q)) := by
      simp only [eventually_all]
      intro p q hpq
      obtain ⟨hc, hw, h⟩ := hpair _ _ (e.injective.ne hpq)
      simpa only [mul_sub] using eventually_hasWinding (f := fun b => a (e p) b - a (e q) b)
        ((ha (e p)).sub (ha (e q))).continuousOn (fun b hb => by
          rw [hN' _ b hb, hN' _ b hb, mul_sub]) hc hw h
    obtain ⟨s, ⟨h1, h2⟩, hs⟩ := ((h1.and hW).and (eventually_gt_atTop S)).exists
    have h3 := h2.comp_add_const (fun t => ?_) N 0
    · simp only [add_zero, mul_one] at h3
      refine h3.unique ?_
      convert hasWinding_pairProduct h1 using 2
      exact (pairProduct_comp e _).symm
    · have h4 (i : Fin n) : exp (φ * (t + 1 : ℝ) * I) * a i (s + τ * (t + 1 : ℝ) * I) =
          exp (φ * t * I) * a (σ i) (s + τ * t * I) := by
        have h5 : (s + τ * (t + 1 : ℝ) * I : ℂ) = s + τ * t * I + τ * I := by push_cast; ring
        have h6 : (φ * (t + 1 : ℝ) * I + -(φ * I) : ℂ) = φ * t * I := by push_cast; ring
        rw [h5, hσ _ _ (by simpa using hs), ← mul_assoc, ← exp_add, h6]
      simp only [h4]
      exact pairProduct_comp σ fun i => exp (φ * t * I) * a i (s + τ * t * I)
  have heq : ∀ p q, p ≠ q → w (e p) (e q) =
      max (m p.1 * ⌊d p.1 * (φ / (2 * π))⌋) (m q.1 * ⌊d q.1 * (φ / (2 * π))⌋) := by
    have h1 := sum_max_floor_eq hm (φ / (2 * π))
    have h2 : ∑ i, d i = n := by
      simpa using Fintype.card_congr e
    have h3 := hb l d (fun i => (hd i).1) h2
    have h4 : ∑ p : (i : Fin l) × Fin (d i), ∑ q with q ≠ p,
        max (m p.1 * ⌊d p.1 * (φ / (2 * π))⌋) (m q.1 * ⌊d q.1 * (φ / (2 * π))⌋) ≤
          ∑ p, ∑ q with q ≠ p, w (e p) (e q) := by
      rw [h1, ← hsum]
      refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ h3) (Nat.cast_nonneg _)
      rw [writheBound]
      congr!
    have h5 (p : (i : Fin l) × Fin (d i)) : ∑ q with q ≠ p, w (e p) (e q) ≤ ∑ q with q ≠ p,
        max (m p.1 * ⌊d p.1 * (φ / (2 * π))⌋) (m q.1 * ⌊d q.1 * (φ / (2 * π))⌋) :=
      Finset.sum_le_sum fun q hq => hle p q (Finset.mem_filter.1 hq).2.symm
    have h6 := (Finset.sum_eq_sum_iff_of_le fun p _ => h5 p).1
      ((Finset.sum_le_sum fun p _ => h5 p).antisymm h4)
    exact fun p q hpq => (Finset.sum_eq_sum_iff_of_le fun q hq =>
      hle p q (Finset.mem_filter.1 hq).2.symm).1 (h6 p (Finset.mem_univ p)) q
        (Finset.mem_filter.2 ⟨Finset.mem_univ q, hpq.symm⟩)
  have h1 : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → ∀ᶠ b in comap re atTop,
      c * ‖a i b‖ ≤ ‖a i b - a j b‖ := by
    simp only [eventually_all]
    intro i j hij
    obtain ⟨p, rfl⟩ := e.surjective i
    obtain ⟨q, rfl⟩ := e.surjective j
    obtain ⟨C, hC⟩ := (hsize p hij).1 (by
      rw [heq p q fun h => hij (h ▸ rfl)]
      exact le_max_left _ _)
    obtain ⟨hc, -, h⟩ := hpair _ _ hij
    have h1 := half_lt_self (norm_pos_iff.2 hc)
    have h2 : Tendsto (fun c => c * C) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_mul_const C).tendsto' 0 0 (zero_mul C)).mono_left nhdsWithin_le_nhds
    filter_upwards [h2.eventually_le_const (half_pos (norm_pos_iff.2 hc)), self_mem_nhdsWithin]
      with x hx hx0
    filter_upwards [hC, h.norm.eventually_const_le h1] with b h3 h4
    rw [norm_mul] at h3 h4
    refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 (exp_ne_zero (μ (e p) (e q) * b)))
    calc _ = x * (‖exp (μ (e p) (e q) * b)‖ * ‖a (e p) b‖) := by ring
      _ ≤ x * C := mul_le_mul_of_nonneg_left h3 (le_of_lt hx0)
      _ ≤ _ := hx.trans h4
  obtain ⟨c, hc, h0⟩ := (h1.and self_mem_nhdsWithin).exists
  have h2 : ∀ᶠ b in comap re atTop, ∀ i j, i ≠ j → c * ‖a i b‖ ≤ ‖a i b - a j b‖ := by
    simp only [eventually_all]
    exact hc
  obtain ⟨S', hS'⟩ := eventually_atTop.1 (eventually_comap.1 h2)
  exact ⟨c, max S S', h0, le_max_left _ _, fun i j hij b hb =>
    hS' b.re ((le_max_right _ _).trans hb.le) b rfl i j hij⟩

end SeibergWitten.VortexEnd
