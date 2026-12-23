/-
The sizes of sheets that wind as often as possible.
-/
import Canon.Lemmas.EmbeddedContact.Ends.OptimalSlopes
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetDistance
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetRates

/-!
# The sizes of sheets with many windings

The windings of the sheets of an end, and of the products of sheets, are those of their leading
terms. So sheets that turn round each other as often as possible cannot decay fast.

## Main results

* `SeibergWitten.VortexEnd.exists_rates`: the leading terms of sheets.
* `SeibergWitten.VortexEnd.exists_le_prod_univ`: the size of the product of all sheets.
* `SeibergWitten.VortexEnd.exists_le_prod`: the sizes of products of sheets with many windings.
-/

open Complex EmbeddedContact.Ends Filter Function Topology
open scoped Real

namespace SeibergWitten.VortexEnd

variable {τ φ ψ μ S : ℝ} {n : ℕ} {c : ℂ}

/-- A function is not smaller than its leading term. -/
private theorem le_of_tendsto {f : ℂ → ℂ} {μ' C : ℝ} (hc : c ≠ 0)
    (h : Tendsto (fun b => exp (μ * b) * f b) (comap re atTop) (𝓝 c))
    (h' : ∀ᶠ b in comap re atTop, ‖exp (μ' * b) * f b‖ ≤ C) : μ' ≤ μ := by
  have : (comap re atTop).NeBot := atTop_neBot.comap_of_surj re_surjective
  by_contra! hμ
  refine hc (tendsto_nhds_unique h (squeeze_zero_norm'
    (a := fun b => Real.exp ((μ - μ') * b.re) * C) (h'.mono fun b hb => ?_) ?_))
  · have h1 : exp (μ * b) * f b = exp ((μ - μ' : ℝ) * b) * (exp (μ' * b) * f b) := by
      rw [← mul_assoc, ← exp_add]
      push_cast
      ring_nf
    rw [h1, norm_mul, norm_exp, re_ofReal_mul]
    gcongr
  · rw [← zero_mul C]
    exact (Real.tendsto_exp_atBot.comp
      (tendsto_comap.const_mul_atTop_of_neg (sub_neg.2 hμ))).mul_const C

private theorem eventually_norm_le {f : ℂ → ℂ} {μ' : ℝ} (hμ : μ' ≤ μ)
    (h : Tendsto (fun b => exp (μ * b) * f b) (comap re atTop) (𝓝 c)) :
    ∀ᶠ b in comap re atTop, ‖exp (μ' * b) * f b‖ ≤ ‖c‖ + 1 := by
  filter_upwards [h.norm.eventually_le_const (lt_add_one _), preimage_mem_comap (Ioi_mem_atTop 0)]
    with b h1 (h2 : 0 < b.re)
  refine le_trans ?_ h1
  rw [norm_mul, norm_mul, norm_exp, norm_exp, re_ofReal_mul, re_ofReal_mul]
  gcongr

/-- The leading term after one period. -/
private theorem tendsto_of_apply_add {f g : ℂ → ℂ}
    (hf : ∀ b : ℂ, S < b.re → f (b + τ * I) = exp (-(ψ * I)) * g b)
    (h : Tendsto (fun b => exp (μ * b) * f b) (comap re atTop) (𝓝 c)) :
    Tendsto (fun b => exp (μ * b) * g b) (comap re atTop) (𝓝 (exp ((ψ - μ * τ : ℝ) * I) * c)) := by
  have h1 : Tendsto (fun b : ℂ => b + τ * I) (comap re atTop) (comap re atTop) := by
    rw [tendsto_comap_iff]
    exact tendsto_comap.congr fun b => by simp
  refine ((h.comp h1).const_mul _).congr' ?_
  filter_upwards [preimage_mem_comap (Ioi_mem_atTop S)] with b hb
  rw [comp_apply, hf _ hb, ← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]
  push_cast
  ring_nf

/-- **The windings of a function** that turns with the fibres are those of its leading term. -/
theorem exists_eventually_hasWinding {f : ℂ → ℂ} (hf : ContinuousOn f {b | S < b.re})
    (hfψ : ∀ b : ℂ, S < b.re → f (b + τ * I) = exp (-(ψ * I)) * f b) (hc : c ≠ 0)
    (h : Tendsto (fun b => exp (μ * b) * f b) (comap re atTop) (𝓝 c)) :
    ∃ w : ℤ, ψ - μ * τ = 2 * π * w ∧
      ∀ᶠ s : ℝ in atTop, HasWinding (fun t => exp (ψ * t * I) * f (s + τ * t * I)) 1 w := by
  have : (comap re atTop).NeBot := atTop_neBot.comap_of_surj re_surjective
  have h1 := tendsto_nhds_unique (tendsto_of_apply_add hfψ h) h
  obtain ⟨w, hw⟩ := exp_eq_one_iff.1 (mul_right_cancel₀ hc (h1.trans (one_mul c).symm))
  have h2 : ψ - μ * τ = 2 * π * w :=
    ofReal_injective (mul_right_cancel₀ I_ne_zero (hw.trans (by push_cast; ring)))
  refine ⟨w, h2, ?_⟩
  simpa only [Nat.cast_one] using eventually_hasWinding (N := 1) hf (by simpa using hfψ) hc
    (by rwa [Nat.cast_one, one_mul]) h

/-- **The rates of sheets** of which none is zero. -/
theorem exists_rates (hτ : 0 < τ) {a : Fin n → ℂ → ℂ}
    (ha : ∀ i, DifferentiableOn ℂ (a i) {b | S < b.re}) {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i b, S < b.re → a i (b + τ * I) = exp (-(φ * I)) * a (σ i) b)
    (h0 : ∀ i, Tendsto (a i) (comap re atTop) (𝓝 0)) (hne : ∀ i, ∃ b : ℂ, S < b.re ∧ a i b ≠ 0) :
    ∃ (μ : Fin n → ℝ) (c : Fin n → ℂ), (∀ i, 0 < μ i ∧ μ (σ i) = μ i ∧ c i ≠ 0) ∧
      ∀ i, Tendsto (fun b => exp (μ i * b) * a i b) (comap re atTop) (𝓝 (c i)) := by
  have h1 (i : Fin n) : ∃ (μ : ℝ) (c : ℂ), 0 < μ ∧ c ≠ 0 ∧
      Tendsto (fun b => exp (μ * b) * a i b) (comap re atTop) (𝓝 c) := by
    obtain h | ⟨μ, -, c, hμ, hc, -, h⟩ := exists_tendsto_exp_mul hτ (orderOf_pos σ) (ha i)
      (fun b hb => by rw [apply_add_nat hσ _ _ _ hb, pow_orderOf_eq_one, Equiv.Perm.one_apply])
      (h0 i)
    · obtain ⟨b, hb, hb0⟩ := hne i
      exact absurd (h b hb) hb0
    · exact ⟨μ, c, hμ, hc, h⟩
  choose μ c hμ hc h using h1
  refine ⟨μ, c, fun i => ⟨hμ i, ?_, hc i⟩, h⟩
  have h1 := tendsto_of_apply_add (hσ i) (h i)
  have h2 := mul_ne_zero (exp_ne_zero ((φ - μ i * τ : ℝ) * I)) (hc i)
  exact (le_of_tendsto h2 h1 ((h _).norm.eventually_le_const (lt_add_one _))).antisymm
    (le_of_tendsto (hc _) (h _) (h1.norm.eventually_le_const (lt_add_one _)))

/-- **The windings of the product** of some sheets that are permuted. -/
theorem exists_eventually_hasWinding_prod {a : Fin n → ℂ → ℂ}
    (ha : ∀ i, DifferentiableOn ℂ (a i) {b | S < b.re}) {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i b, S < b.re → a i (b + τ * I) = exp (-(φ * I)) * a (σ i) b) {μ : Fin n → ℝ}
    {c : Fin n → ℂ} (hc : ∀ i, c i ≠ 0)
    (h : ∀ i, Tendsto (fun b => exp (μ i * b) * a i b) (comap re atTop) (𝓝 (c i)))
    {J : Finset (Fin n)} (hJ : ∀ i, σ i ∈ J ↔ i ∈ J) :
    ∃ w : ℤ, J.card * φ - (∑ i ∈ J, μ i) * τ = 2 * π * w ∧ ∀ᶠ s : ℝ in atTop,
      HasWinding (fun t => ∏ i ∈ J, exp (φ * t * I) * a i (s + τ * t * I)) 1 w := by
  obtain ⟨w, hw, h1⟩ := exists_eventually_hasWinding (S := S) (τ := τ) (ψ := J.card * φ)
    (μ := ∑ i ∈ J, μ i) (f := fun b => ∏ i ∈ J, a i b)
    (continuousOn_finsetProd _ fun i _ => (ha i).continuousOn)
    (fun b hb => by
      simp only [hσ _ _ hb, Finset.prod_mul_distrib, Finset.prod_const, ← exp_nat_mul]
      rw [Finset.prod_equiv σ (t := J) (g := fun i => a i b) (fun i => (hJ i).symm) fun _ _ => rfl]
      push_cast
      ring_nf)
    (Finset.prod_ne_zero_iff.2 fun i _ => hc i)
    ((tendsto_finsetProd J fun i _ => h i).congr fun b => by
      rw [Finset.prod_mul_distrib, ← exp_sum, ← Finset.sum_mul]
      push_cast
      rfl)
  refine ⟨w, hw, h1.mono fun s h2 => ?_⟩
  convert h2 using 2 with t
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← exp_nat_mul]
  push_cast
  ring_nf

/-- Sheets turn round each other at most as often as the larger one of them round zero. -/
private theorem winding_le {a : Fin n → ℂ → ℂ} (hτ : 0 < τ)
    (ha : ∀ i, DifferentiableOn ℂ (a i) {b | S < b.re}) {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i b, S < b.re → a i (b + τ * I) = exp (-(φ * I)) * a (σ i) b)
    (h0 : ∀ i, Tendsto (a i) (comap re atTop) (𝓝 0))
    (hi : ∀ b : ℂ, S < b.re → Injective fun i => a i b) {W : ℤ}
    (hW : ∀ᶠ s : ℝ in atTop, HasWinding (fun t => pairProduct fun i =>
      exp (φ * t * I) * a i (s + τ * t * I)) 1 W) {μ : Fin n → ℝ} {c : Fin n → ℂ}
    (h : ∀ i, Tendsto (fun b => exp (μ i * b) * a i b) (comap re atTop) (𝓝 (c i))) :
    (W : ℝ) ≤ ∑ p : Fin n × Fin n with p.1 ≠ p.2, (φ - min (μ p.1) (μ p.2) * τ) / (2 * π) := by
  classical
  have h1 (p : Fin n × Fin n) : ∃ (r : ℝ) (d : ℂ), p.1 ≠ p.2 → min (μ p.1) (μ p.2) ≤ r ∧ d ≠ 0 ∧
      Tendsto (fun b => exp (r * b) * (a p.1 b - a p.2 b)) (comap re atTop) (𝓝 d) := by
    by_cases hp : p.1 = p.2
    · exact ⟨0, 0, fun h => absurd hp h⟩
    have h2 (i : Fin n) (b : ℂ) (hb : S < b.re) :
        a i (b + orderOf σ * τ * I) = exp (-(orderOf σ * φ * I)) * a i b := by
      rw [apply_add_nat hσ _ _ _ hb, pow_orderOf_eq_one, Equiv.Perm.one_apply]
    obtain h | ⟨r, -, d, -, hd, -, h3⟩ := exists_tendsto_exp_mul hτ (orderOf_pos σ)
      ((ha p.1).sub (ha p.2)) (fun b hb => by
        rw [Pi.sub_apply, Pi.sub_apply, h2 _ b hb, h2 _ b hb, mul_sub])
      (by have := (h0 p.1).sub (h0 p.2); rw [sub_zero] at this; exact this)
    · have h3 : S < ((S + 1 : ℝ) : ℂ).re := by simp
      exact absurd (hi _ h3 (sub_eq_zero.1 (h _ h3))) hp
    · refine ⟨r, d, fun _ => ⟨le_of_tendsto (C := ‖c p.1‖ + 1 + (‖c p.2‖ + 1)) hd h3 ?_, hd, h3⟩⟩
      filter_upwards [eventually_norm_le (min_le_left _ _) (h p.1),
        eventually_norm_le (min_le_right _ _) (h p.2)] with b h4 h5
      rw [Pi.sub_apply, mul_sub]
      exact (norm_sub_le _ _).trans (add_le_add h4 h5)
  choose r d hr using h1
  let P : Finset (Fin n × Fin n) := {p | p.1 ≠ p.2}
  have hP (y : Fin n → ℂ) : pairProduct y = ∏ p ∈ P, (y p.1 - y p.2) := by
    rw [pairProduct]
    congr!
  have hmul (z : ℂ) (y : Fin n → ℂ) :
      pairProduct (fun i => z * y i) = z ^ P.card * pairProduct y := by
    simp only [hP, ← mul_sub, Finset.prod_mul_distrib, Finset.prod_const]
  have h2 : Tendsto (fun b => exp ((∑ p ∈ P, r p : ℝ) * b) * pairProduct fun i => a i b)
      (comap re atTop) (𝓝 (∏ p ∈ P, d p)) := by
    refine (tendsto_finsetProd P fun p hp =>
      (hr p (Finset.mem_filter.1 hp).2).2.2).congr fun b => ?_
    rw [Finset.prod_mul_distrib, ← exp_sum, ← Finset.sum_mul, hP]
    push_cast
    rfl
  obtain ⟨w, hw, h3⟩ := exists_eventually_hasWinding (S := S) (τ := τ) (ψ := P.card * φ)
    (f := fun b => pairProduct fun i => a i b) (by
      simp only [hP]
      exact continuousOn_finsetProd _ fun p _ => (ha p.1).continuousOn.sub (ha p.2).continuousOn)
    (fun b hb => by
      simp only [hσ _ _ hb, hmul]
      rw [pairProduct_comp σ fun i => a i b, ← exp_nat_mul]
      push_cast
      ring_nf)
    (Finset.prod_ne_zero_iff.2 fun p hp => (hr p (Finset.mem_filter.1 hp).2).2.1) h2
  obtain ⟨s, h4, h5⟩ := (h3.and hW).exists
  obtain rfl : w = W := by
    refine h4.unique ?_
    convert h5 using 2 with t
    rw [hmul, ← exp_nat_mul]
    push_cast
    ring_nf
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul,
    le_div_iff₀ Real.two_pi_pos, mul_comm, ← hw]
  gcongr with p hp
  exact (hr p (Finset.mem_filter.1 hp).2).1

/-- The sum over pairs of the larger ones of two terms of an antitone sequence. -/
private theorem sum_pairs_eq {δ : ℕ → ℝ} (hδ : AntitoneOn δ (Set.Iio n)) :
    ∑ p : Fin n × Fin n with p.1 ≠ p.2, max (δ p.1) (δ p.2) =
      2 * ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range k, δ l := by
  have h1 (p : Fin n × Fin n) : (if p.1 ≠ p.2 then max (δ p.1) (δ p.2) else 0) =
      (if p.2 < p.1 then δ p.2 else 0) + if p.1 < p.2 then δ p.1 else 0 := by
    obtain h | h | h := lt_trichotomy p.1 p.2
    · rw [if_pos h.ne, if_neg h.not_gt, if_pos h, zero_add, max_eq_left (hδ p.1.2 p.2.2 h.le)]
    · simp [h]
    · rw [if_pos h.ne', if_pos h, if_neg h.not_gt, add_zero, max_eq_right (hδ p.2.2 p.1.2 h.le)]
  have h2 : ∑ p : Fin n × Fin n, (if p.2 < p.1 then δ p.2 else 0) =
      ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range k, δ l := by
    rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_filter, Finset.filter_gt_eq_Iio, ← Nat.Iio_eq_range,
      ← Fin.map_valEmbedding_Iio, Finset.sum_map]
    rfl
  rw [Finset.sum_filter, Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_add_distrib, h2,
    ← (Equiv.prodComm (Fin n) (Fin n)).sum_comp, two_mul]
  exact congrArg _ h2

/-- **The product of all sheets** has the size that its windings give. -/
theorem exists_le_prod_univ (hτ : 0 < τ) {a : Fin n → ℂ → ℂ}
    (ha : ∀ i, DifferentiableOn ℂ (a i) {b | S < b.re})
    (hp : ∃ σ : Equiv.Perm (Fin n), ∀ i b, S < b.re →
      a i (b + τ * I) = exp (-(φ * I)) * a (σ i) b)
    (h0 : ∀ i, Tendsto (a i) (comap re atTop) (𝓝 0))
    (hne : ∀ i, ∃ b : ℂ, S < b.re ∧ a i b ≠ 0) {w : ℤ} (hw : ∃ᶠ s : ℝ in atTop,
      HasWinding (fun t => ∏ i, exp (φ * t * I) * a i (s + τ * t * I)) 1 w) :
    w ≤ ⌊n * (φ / (2 * π))⌋ ∧ ∃ c > 0, ∃ S' : ℝ, ∀ b : ℂ, S' < b.re →
      c * Real.exp (-((n * φ - 2 * π * w) / τ * b.re)) ≤ ∏ i, ‖a i b‖ := by
  obtain ⟨σ, hσ⟩ := hp
  obtain ⟨μ, c, hμ, h⟩ := exists_rates hτ ha hσ h0 hne
  obtain ⟨w', hw', h1⟩ := exists_eventually_hasWinding_prod ha hσ (fun i => (hμ i).2.2) h
    (J := Finset.univ) (by simp)
  obtain ⟨s, h2, h3⟩ := (hw.and_eventually h1).exists
  obtain rfl := h2.unique h3
  rw [Finset.card_univ, Fintype.card_fin] at hw'
  refine ⟨?_, ?_⟩
  · rw [Int.le_floor, ← mul_div_assoc, le_div_iff₀ Real.two_pi_pos, mul_comm, ← hw']
    exact sub_le_self _ (mul_nonneg (Finset.sum_nonneg fun i _ => (hμ i).1.le) hτ.le)
  · have h4 : 0 < ‖∏ i, c i‖ := norm_pos_iff.2 (Finset.prod_ne_zero_iff.2 fun i _ => (hμ i).2.2)
    have h5 := (tendsto_finsetProd Finset.univ fun i _ => h i).norm.eventually_const_le
      (half_lt_self h4)
    obtain ⟨S', hS'⟩ := eventually_atTop.1 (eventually_comap.1 h5)
    refine ⟨_, half_pos h4, S', fun b hb => ?_⟩
    have h6 := hS' b.re hb.le b rfl
    rw [Finset.prod_mul_distrib, ← exp_sum, norm_mul, norm_exp, ← Finset.sum_mul, ← ofReal_sum,
      re_ofReal_mul, norm_prod, norm_prod] at h6
    rw [← hw', sub_sub_cancel, mul_div_cancel_right₀ _ hτ.ne', Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀' (Real.exp_pos _), norm_prod]
    exact h6

/-- **Sheets with many windings** decay at most at the rates which are possible for one more
sheet. -/
theorem exists_le_prod (hτ : 0 < τ) {a : Fin n → ℂ → ℂ}
    (ha : ∀ i, DifferentiableOn ℂ (a i) {b | S < b.re})
    (hp : ∃ σ : Equiv.Perm (Fin n), ∀ i b, S < b.re →
      a i (b + τ * I) = exp (-(φ * I)) * a (σ i) b)
    (h0 : ∀ i, Tendsto (a i) (comap re atTop) (𝓝 0))
    (hi : ∀ b : ℂ, S < b.re → Injective fun i => a i b)
    (hne : ∀ i, ∃ b : ℂ, S < b.re ∧ a i b ≠ 0) {W : ℤ}
    (hW : ∀ᶠ s : ℝ in atTop, HasWinding (fun t => pairProduct fun i =>
      exp (φ * t * I) * a i (s + τ * t * I)) 1 W)
    (hb : ∀ (l : ℕ) (b : Fin l → ℕ), (∀ i, 0 < b i) → ∑ i, b i = n →
      writheBound (φ / (2 * π)) b ≤ W) :
    ∃ S' : ℝ, ∀ k < n, ∀ μ : ℝ, 0 < μ → exp (μ * τ * I) = exp ((k + 1) * φ * I) →
      ∃ J : Finset (Fin n), J.card = k ∧ ∃ c > 0, ∀ b : ℂ, S' < b.re →
        c * Real.exp (-(μ * b.re)) ≤ ∏ i ∈ J, ‖a i b‖ := by
  obtain ⟨σ, hσ⟩ := hp
  obtain ⟨μ, c, hμ, h⟩ := exists_rates hτ ha hσ h0 hne
  -- the rates in their order
  set e := Tuple.sort μ
  have he : Monotone (μ ∘ e) := Tuple.monotone_sort μ
  let δ (l : ℕ) : ℝ := if h : l < n then (φ - μ (e ⟨l, h⟩) * τ) / (2 * π) else 0
  have hδ (i : Fin n) : δ i = (φ - μ (e i) * τ) / (2 * π) := dif_pos i.2
  have hδ₁ (i : Fin n) : 2 * π * δ i = φ - μ (e i) * τ := by
    rw [hδ, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  have hδ' : AntitoneOn δ (Set.Iio n) := fun k hk l hl hkl => by
    rw [hδ ⟨k, hk⟩, hδ ⟨l, hl⟩]
    gcongr
    exact he (show (⟨k, hk⟩ : Fin n) ≤ ⟨l, hl⟩ from hkl)
  have h1 : (W : ℝ) ≤ 2 * ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range k, δ l := by
    refine (winding_le hτ ha hσ h0 hi hW h).trans_eq (Eq.trans ?_ (sum_pairs_eq hδ'))
    refine (Finset.sum_equiv (e.prodCongr e) (by simp) fun p _ => ?_).symm
    have h1 : Antitone fun x => (φ - x * τ) / (2 * π) := fun x y hxy => by
      dsimp only
      gcongr
    rw [hδ, hδ]
    exact (h1.map_min (a := μ (e p.1)) (b := μ (e p.2))).symm
  -- the corners
  have h2 (k : ℕ) (hk : k ≤ n) (hδk : k < n → δ k < δ (k - 1)) :
      ∑ l ∈ Finset.range k, δ l ≤ ⌊k * (φ / (2 * π))⌋ := by
    let J : Finset (Fin n) := Finset.univ.map ((Fin.castLEEmb hk).trans e.toEmbedding)
    have hJ (i : Fin n) : i ∈ J ↔ (e.symm i : ℕ) < k := by
      simp only [J, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding]
      exact ⟨by rintro ⟨l, rfl⟩; simp, fun h => ⟨⟨_, h⟩, by simp⟩⟩
    have hJσ (i : Fin n) : σ i ∈ J ↔ i ∈ J := by
      obtain rfl | hkn := hk.eq_or_lt
      · simp [hJ]
      have hJ' (i : Fin n) : i ∈ J ↔ μ i < μ (e ⟨k, hkn⟩) := by
        rw [hJ]
        refine ⟨fun hi => ?_, fun hi => ?_⟩
        · have h2 : μ (e (e.symm i)) ≤ μ (e ⟨k - 1, by lia⟩) :=
            he (show e.symm i ≤ ⟨k - 1, by lia⟩ from Nat.le_sub_one_of_lt hi)
          have h3 := hδk hkn
          rw [hδ ⟨k, hkn⟩, hδ ⟨k - 1, by lia⟩, div_lt_div_iff_of_pos_right Real.two_pi_pos,
            sub_lt_sub_iff_left, mul_lt_mul_iff_left₀ hτ] at h3
          rw [e.apply_symm_apply] at h2
          exact h2.trans_lt h3
        · by_contra! h2
          have h3 : μ (e ⟨k, hkn⟩) ≤ μ (e (e.symm i)) := he (show ⟨k, hkn⟩ ≤ e.symm i from h2)
          rw [e.apply_symm_apply] at h3
          exact hi.not_ge h3
      rw [hJ', hJ', (hμ i).2.1]
    obtain ⟨w, hw, -⟩ := exists_eventually_hasWinding_prod ha hσ (fun i => (hμ i).2.2) h hJσ
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hw
    have h2 : ∑ l ∈ Finset.range k, δ l = w := by
      rw [eq_comm, ← mul_right_inj' Real.two_pi_pos.ne', ← hw, Finset.sum_map, Finset.sum_range,
        Finset.mul_sum, Finset.sum_mul]
      refine Eq.trans ?_ (Finset.sum_congr rfl fun l _ => (hδ₁ (Fin.castLE hk l)).symm)
      simp
    rw [h2]
    refine Int.cast_le.2 (Int.le_floor.2 ?_)
    rw [← mul_div_assoc, le_div_iff₀ Real.two_pi_pos, mul_comm, ← hw]
    exact sub_le_self _ (mul_nonneg (Finset.sum_nonneg fun i _ => (hμ i).1.le) hτ.le)
  have h3 (k : ℕ) (hk : k < n) := floor_le_sum_range h2 h1 hb hk
  refine exists_le_prod_norm hτ e.toEmbedding (δ := fun l => if l + 1 < n then δ l else φ / (2 * π))
    (fun i hi => ⟨c (e i), (hμ _).2.2, ?_⟩) (fun l hl => ?_) fun k hk => ?_
  · rw [if_pos hi, hδ₁, sub_sub_cancel, mul_div_cancel_right₀ _ hτ.ne']
    exact h (e i)
  · split_ifs
    · linarith [hδ₁ ⟨l, hl⟩, mul_pos (hμ (e ⟨l, hl⟩)).1 hτ]
    · rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
  · have h4 (k : ℕ) (hk : k < n) : ∑ i ∈ Finset.range k, (if i + 1 < n then δ i else φ / (2 * π)) =
        ∑ l ∈ Finset.range k, δ l :=
      Finset.sum_congr rfl fun l hl => if_pos (by have := Finset.mem_range.1 hl; lia)
    obtain rfl | hkn := hk.eq_or_lt
    · obtain _ | k := k
      · simp
      · rw [Finset.sum_range_succ, h4 k k.lt_succ_self, if_neg (by simp)]
        exact (h3 k k.lt_succ_self).2
    · rw [h4 k hkn]
      exact (h3 k hkn).1

end SeibergWitten.VortexEnd
