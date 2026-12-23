import Canon.Lemmas.SmallIndexSubfactors.Cyclotomic.MeanSquare
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient

/-!
# Cyclotomic integers of small mean square

By descent along the primes of the conductor (Cassels): a cyclotomic integer of mean square below
`3 / 2` is zero or a root of unity, and one of mean square below `9 / 4` is a sum of two roots of
unity or a root of unity times an element of `ℤ[ζ₂₁₀]`. This is the arithmetic step that replaces
the theorem of Calegari, Morrison and Snyder on translates of vines.

## Main results

* `SmallIndexSubfactors.isOfFinOrder_of_sum_sq_lt`: mean square below `3 / 2`.
* `SmallIndexSubfactors.exists_of_sum_sq_lt`: mean square below `9 / 4`.
-/

open Polynomial Finset

namespace SmallIndexSubfactors

/-- A finite family with few unordered unequal pairs is constant outside a small set: some value
is taken outside at most `k` indices, where the unequal ordered pairs number at least `p * k`,
and at least `2 * k * (p - k)`. -/
theorem exists_common_value {α : Type*} [DecidableEq α] {p : ℕ} (hp : 0 < p) (v : Fin p → α) :
    ∃ (a : Fin p) (s : Finset (Fin p)), (∀ i, i ∈ s ↔ v i ≠ v a) ∧
      p * s.card ≤ ((univ ×ˢ univ).filter fun ik : Fin p × Fin p => v ik.1 ≠ v ik.2).card ∧
      2 * (s.card * (p - s.card)) ≤
        ((univ ×ˢ univ).filter fun ik : Fin p × Fin p => v ik.1 ≠ v ik.2).card := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image univ
    (fun a => (univ.filter fun i => v i ≠ v a).card) univ_nonempty
  refine ⟨a, univ.filter fun i => v i ≠ v a, fun i => by simp, ?_, ?_⟩
  · rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ)
      (fun _ _ => Finset.mem_univ _)]
    calc p * (univ.filter fun i => v i ≠ v a).card
        = ∑ _k : Fin p, (univ.filter fun i => v i ≠ v a).card := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ => (ha k (mem_univ k)).trans <|
        Finset.card_le_card_of_injOn (fun i => (i, k)) (fun i hi => by simpa using hi)
          fun x _ y _ h => congrArg Prod.fst h
  · set s := univ.filter fun i => v i ≠ v a
    have hsub : s ×ˢ (univ \ s) ∪ (univ \ s) ×ˢ s ⊆
        (univ ×ˢ univ).filter fun ik : Fin p × Fin p => v ik.1 ≠ v ik.2 := by
      rintro ⟨i, k⟩ h
      simp only [mem_union, mem_product, mem_sdiff, mem_univ, true_and, s, mem_filter,
        not_not] at h ⊢
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact fun h => h1 (h.trans h2)
      · exact fun h => h2 (h.symm.trans h1)
    refine le_trans ?_ (Finset.card_le_card hsub)
    rw [Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product,
      Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin]
    · ring_nf; rfl
    · rw [Finset.disjoint_left]
      rintro ⟨i, k⟩ h1 h2
      simp only [mem_product, mem_sdiff] at h1 h2
      exact h2.1.2 h1.1

/-- The descent along a simple prime: the parts take one value outside a set of `k` indices, with
`p * k` and `2 * k * (p - k)` at most twice the mean square times `p - 1`. -/
theorem exists_common_part {p L : ℕ} (hp : p.Prime) (hL : 0 < L) (hpL : ¬ p ∣ L) {f : ℤ[X]}
    {c : ℝ} (h : ∑ w ∈ primitiveRoots (p * L) ℂ, ‖aeval w f‖ ^ 2 < c * (p * L).totient)
    {y : ℂ} (hy : IsPrimitiveRoot y L) :
    ∃ (g : Fin p → ℤ[X]) (a : Fin p) (s : Finset (Fin p)),
      (∀ x w : ℂ, x ^ p = 1 → aeval (x * w) f = ∑ i : Fin p, x ^ (i : ℕ) * aeval w (g i)) ∧
      (∀ i ∉ s, ∀ w : ℂ, IsPrimitiveRoot w L → aeval w (g i - g a) = 0) ∧
      (∀ i ∈ s, aeval y (g i - g a) ≠ 0) ∧
      ((p * s.card : ℕ) : ℝ) < 2 * c * (p - 1) ∧
      ((2 * (s.card * (p - s.card)) : ℕ) : ℝ) < 2 * c * (p - 1) ∧
      ((p - s.card : ℕ) : ℝ) * ∑ i ∈ s, ∑ w ∈ primitiveRoots L ℂ, ‖aeval w (g i - g a)‖ ^ 2 <
        c * (p - 1) * L.totient := by
  classical
  obtain ⟨g, hg, hsum⟩ := exists_split_simple hp hL hpL f
  obtain ⟨a, s, hs, hc₁, hc₂⟩ := exists_common_value hp.pos fun i => aeval y (g i)
  have hφ : ((p * L).totient : ℝ) = (p - 1) * L.totient := by
    rw [Nat.totient_mul (hp.coprime_iff_not_dvd.2 hpL), Nat.totient_prime hp, Nat.cast_mul,
      Nat.cast_sub hp.one_le, Nat.cast_one]
  rw [hφ] at h
  set P := (univ ×ˢ univ).filter fun ik : Fin p × Fin p =>
    aeval y (g ik.1) ≠ aeval y (g ik.2)
  set Φ : Fin p × Fin p → ℝ := fun ik =>
    ∑ w ∈ primitiveRoots L ℂ, ‖aeval w (g ik.1 - g ik.2)‖ ^ 2
  have hΦ : ∀ ik, 0 ≤ Φ ik := fun ik => Finset.sum_nonneg fun w _ => sq_nonneg _
  have htot : ∑ ik ∈ univ ×ˢ univ, Φ ik < 2 * c * (p - 1) * L.totient := by
    rw [Finset.sum_product, ← hsum]
    linarith
  have hpair : (P.card : ℝ) * L.totient < 2 * c * (p - 1) * L.totient := by
    refine lt_of_le_of_lt ?_ htot
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun ik hik => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ik _ _ => hΦ ik)
    refine totient_le_sum_sq hL hy ?_
    rw [map_sub, sub_ne_zero]
    exact (Finset.mem_filter.1 hik).2
  have hP : (P.card : ℝ) < 2 * c * (p - 1) :=
    lt_of_mul_lt_mul_right hpair (Nat.cast_nonneg _)
  have hzero : ∀ i ∉ s, ∀ w : ℂ, IsPrimitiveRoot w L → aeval w (g i - g a) = 0 := fun i hi w hw =>
    aeval_eq_zero_of_isPrimitiveRoot hL hy hw
      (by rw [map_sub, sub_eq_zero]; by_contra hne; exact hi ((hs i).2 hne))
  refine ⟨g, a, s, hg, hzero, fun i hi => by rw [map_sub, sub_ne_zero]; exact (hs i).1 hi,
    lt_of_le_of_lt (by exact_mod_cast hc₁) hP, lt_of_le_of_lt (by exact_mod_cast hc₂) hP, ?_⟩
  -- each index of the set pairs with every index outside, in both orders
  have hsub : s ×ˢ (univ \ s) ∪ (univ \ s) ×ˢ s ⊆ univ ×ˢ univ := fun _ _ => by simp
  have h2 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun ik _ _ => hΦ ik).trans_lt htot
  have hsame : ∀ i, ∀ k ∈ univ \ s, Φ (i, k) = Φ (i, a) ∧ Φ (k, i) = Φ (i, a) := by
    intro i k hk
    have hka : ∀ w ∈ primitiveRoots L ℂ, aeval w (g k) = aeval w (g a) := fun w hw => by
      have := hzero k (Finset.mem_sdiff.1 hk).2 w ((mem_primitiveRoots hL).1 hw)
      rwa [map_sub, sub_eq_zero] at this
    exact ⟨Finset.sum_congr rfl fun w hw => by simp [hka w hw],
      Finset.sum_congr rfl fun w hw => by simp [hka w hw, norm_sub_rev]⟩
  rw [Finset.sum_union (by
      rw [Finset.disjoint_left]
      rintro ⟨i, k⟩ h1 h2
      simp only [mem_product, mem_sdiff] at h1 h2
      exact h2.1.2 h1.1), Finset.sum_product, Finset.sum_product_right,
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k hk => (hsame i k hk).1,
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k hk => (hsame i k hk).2] at h2
  simp only [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ s),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at h2
  change ((p - s.card : ℕ) : ℝ) * ∑ i ∈ s, Φ (i, a) < _
  linarith

/-- A primitive root of order `p * L` with `p` prime to `L` is a product of one of order `p` and
one of order `L`. -/
theorem exists_eq_mul {p L : ℕ} (hp : 0 < p) (hL : 0 < L) (hcop : p.Coprime L) {z : ℂ}
    (hz : IsPrimitiveRoot z (p * L)) :
    ∃ x y : ℂ, IsPrimitiveRoot x p ∧ IsPrimitiveRoot y L ∧ z = x * y := by
  obtain ⟨u, v, huv⟩ := (Int.isCoprime_iff_gcd_eq_one.2 (by
    rw [Int.gcd_natCast_natCast]; exact hcop) : IsCoprime (p : ℤ) (L : ℤ))
  have hp0 := Nat.mul_pos hp hL
  have hx : IsPrimitiveRoot (z ^ L) p := hz.pow hp0 (mul_comm p L)
  have hy : IsPrimitiveRoot (z ^ p) L := hz.pow hp0 rfl
  refine ⟨(z ^ L) ^ v, (z ^ p) ^ u, hx.zpow_of_gcd_eq_one v ?_, hy.zpow_of_gcd_eq_one u ?_, ?_⟩
  · exact Int.isCoprime_iff_gcd_eq_one.1 ⟨(L : ℤ), u, by linarith⟩
  · exact Int.isCoprime_iff_gcd_eq_one.1 ⟨(p : ℤ), v, by linarith⟩
  · rw [← zpow_natCast z L, ← zpow_natCast z p, ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ (hz.ne_zero hp0.ne'), show (L : ℤ) * v + (p : ℤ) * u = 1 by linarith, zpow_one]

/-- A value of parts that agree outside a set `s` is the sum over `s` of the differences. -/
theorem sum_eq_sum_sub {p : ℕ} (hp : 1 < p) {x : ℂ} (hx : IsPrimitiveRoot x p) {b : Fin p → ℂ}
    {a : Fin p} {s : Finset (Fin p)} (h : ∀ i ∉ s, b i = b a) :
    ∑ i : Fin p, x ^ (i : ℕ) * b i = ∑ i ∈ s, x ^ (i : ℕ) * (b i - b a) := by
  rw [Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [h i hi, sub_self, mul_zero]]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [Fin.sum_univ_eq_sum_range fun i => x ^ i, hx.geom_sum_eq_zero hp, zero_mul, sub_zero]

/-- The mean square along a prime with a single part outside the common value. -/
theorem sum_sq_lt_of_single {p L : ℕ} (hp : p.Prime) {c S : ℝ}
    (h : ((p - 1 : ℕ) : ℝ) * S < c * (p - 1) * L.totient) :
    S < c * L.totient := by
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  rw [Nat.cast_sub hp.one_le, Nat.cast_one] at h
  by_contra hcon
  nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hcon) h1.le]

/-- Writing a conductor along one of its primes. -/
theorem exists_eq_prime_mul {N : ℕ} (hN : 1 < N) {p : ℕ} (hp : p.Prime) (h : p ∣ N) :
    ∃ L, N = p * L ∧ 0 < L ∧ L < N := by
  obtain ⟨L, rfl⟩ := h
  have hL : 0 < L := Nat.pos_of_ne_zero fun h => by simp [h] at hN
  exact ⟨L, rfl, hL, lt_mul_of_one_lt_left hL hp.one_lt⟩

/-- **Mean square below `3 / 2`**: a root of unity, if not zero. -/
theorem isOfFinOrder_of_sum_sq_lt : ∀ {N : ℕ} {f : ℤ[X]} {z : ℂ}, 0 < N →
    IsPrimitiveRoot z N → aeval z f ≠ 0 →
    ∑ w ∈ primitiveRoots N ℂ, ‖aeval w f‖ ^ 2 < 3 / 2 * N.totient → IsOfFinOrder (aeval z f) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro f z hN hz hne h
    rcases Nat.lt_or_ge 1 N with h1 | h1
    swap
    · obtain rfl : N = 1 := by omega
      obtain rfl : z = 1 := IsPrimitiveRoot.one_right_iff.1 hz
      have hev : aeval (1 : ℂ) f = ((f.eval 1 : ℤ) : ℂ) := by
        rw [← map_one (algebraMap ℤ ℂ), aeval_algebraMap_apply]; simp
      rw [IsPrimitiveRoot.primitiveRoots_one] at h
      simp only [Finset.sum_singleton, hev, Nat.totient_one,
        Complex.norm_intCast, sq_abs, Nat.cast_one, mul_one] at h
      rw [hev, Int.cast_ne_zero] at hne
      have hh : f.eval 1 ^ 2 < 2 := by exact_mod_cast h.trans (by norm_num : (3 / 2 : ℝ) < 2)
      rw [hev]
      rcases (show f.eval 1 = 1 ∨ f.eval 1 = -1 by
        have : -1 ≤ f.eval 1 ∧ f.eval 1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
        omega) with h' | h' <;> rw [h']
      · simp [IsOfFinOrder.one]
      · exact isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by norm_num⟩
    obtain ⟨p, hp, hpN⟩ := Nat.exists_prime_and_dvd h1.ne'
    obtain ⟨L, rfl, hL, hLN⟩ := exists_eq_prime_mul h1 hp hpN
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    by_cases hpL : p ∣ L
    · obtain ⟨g, hg, hsum⟩ := exists_split_sq hp hL hpL f
      have hy : IsPrimitiveRoot (z ^ p) L := hz.pow hN rfl
      rw [hsum, Nat.totient_mul_of_prime_of_dvd hp hpL, Nat.cast_mul] at h
      have h' : ∑ i, ∑ w ∈ primitiveRoots L ℂ, ‖aeval w (g i)‖ ^ 2 < 3 / 2 * L.totient :=
        lt_of_mul_lt_mul_left (by linarith) hp0.le
      obtain ⟨i, hi⟩ : ∃ i, aeval (z ^ p) (g i) ≠ 0 := by
        by_contra! hall
        exact hne (by rw [hg]; simp [hall])
      have huniq : ∀ j, j ≠ i → aeval (z ^ p) (g j) = 0 := by
        intro j hji
        by_contra hj
        have h2 := Finset.sum_le_univ_sum_of_nonneg (s := {i, j})
          fun k => Finset.sum_nonneg fun w (_ : w ∈ primitiveRoots L ℂ) =>
            sq_nonneg ‖aeval w (g k)‖
        rw [Finset.sum_pair (Ne.symm hji)] at h2
        have := totient_le_sum_sq hL hy hi
        have := totient_le_sum_sq hL hy hj
        have : (0 : ℝ) < L.totient := by exact_mod_cast Nat.totient_pos.2 hL
        linarith
      rw [hg, Finset.sum_eq_single i (fun j _ hj => by rw [huniq j hj, mul_zero]) (by simp)]
      refine ((isOfFinOrder_iff_pow_eq_one.2 ⟨p * L, hN, hz.pow_eq_one⟩).pow).mul
        (ih L hLN hL hy hi (lt_of_le_of_lt ?_ h'))
      exact Finset.single_le_sum (f := fun k => ∑ w ∈ primitiveRoots L ℂ, ‖aeval w (g k)‖ ^ 2)
        (fun k _ => Finset.sum_nonneg fun w _ => sq_nonneg _) (Finset.mem_univ i)
    · obtain ⟨x, y, hx, hy, rfl⟩ := exists_eq_mul hp.pos hL (hp.coprime_iff_not_dvd.2 hpL) hz
      obtain ⟨g, a, s, hg, hzero, hs, hc₁, hc₂, hsum⟩ := exists_common_part hp hL hpL h hy
      have hval := (hg x y hx.pow_eq_one).trans <| sum_eq_sum_sub (s := s) hp.one_lt hx
        fun i hi => by have := hzero i hi y hy; rwa [map_sub, sub_eq_zero] at this
      have hk : s.card ≤ 1 := by
        by_contra! hk
        have hsp : s.card ≤ p := (Finset.card_le_univ s).trans_eq (Fintype.card_fin p)
        rcases Nat.lt_or_ge (p - s.card) 2 with hm | hm
        · have hc : ((p * (p - 1) : ℕ) : ℝ) ≤ ((p * s.card : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_le_mul_left p (by omega)
          rw [Nat.cast_mul p (p - 1), Nat.cast_sub hp.one_le, Nat.cast_one] at hc
          have h3 : (p : ℝ) < 3 := lt_of_mul_lt_mul_right (by linarith)
            (by have : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
                linarith : (0 : ℝ) ≤ (p : ℝ) - 1)
          have : p < 3 := by exact_mod_cast h3
          have hp2 : p = 2 := by have := hp.two_le; omega
          have hs2 : s.card = 2 := by omega
          have : s = univ := Finset.eq_univ_of_card s (by rw [hs2, Fintype.card_fin, hp2])
          exact hs a (this ▸ Finset.mem_univ a) (by simp)
        · have h4 : 2 * (p - 2) ≤ s.card * (p - s.card) := by
            obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hk
            obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hm
            rw [hv, hu, show p - 2 = 2 + u + v by omega]
            nlinarith
          have h5 : ((4 * (p - 2) : ℕ) : ℝ) < 2 * (3 / 2) * (p - 1) :=
            lt_of_le_of_lt (by
              exact_mod_cast (by omega : 4 * (p - 2) ≤ 2 * (s.card * (p - s.card))))
              hc₂
          rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_ofNat, Nat.cast_ofNat] at h5
          have : (p : ℝ) < 5 := by linarith
          have : p < 5 := by exact_mod_cast this
          have hs4 : s.card + 2 ≤ p := by omega
          have := hp.two_le
          interval_cases p <;> first | omega | exact absurd hp (by decide)
      have : Nonempty (Fin p) := ⟨a⟩
      rcases Finset.card_le_one_iff_subset_singleton.1 hk with ⟨i, hi⟩
      rcases Finset.subset_singleton_iff.1 hi with rfl | rfl
      · simp [hval] at hne
      rw [hval, Finset.sum_singleton, ← map_sub] at hne ⊢
      rw [Finset.card_singleton, Finset.sum_singleton] at hsum
      refine ((isOfFinOrder_iff_pow_eq_one.2 ⟨p, hp.pos, hx.pow_eq_one⟩).pow).mul
        (ih L hLN hL hy (fun h0 => hne (by rw [h0, mul_zero])) ?_)
      exact sum_sq_lt_of_single hp hsum

/-- **Mean square below `9 / 4`**: a sum of two roots of unity, or a root of unity times an
element of `ℤ[ζ₂₁₀]`. -/
theorem exists_of_sum_sq_lt : ∀ {N : ℕ} {f : ℤ[X]} {z : ℂ}, 0 < N → IsPrimitiveRoot z N →
    ∑ w ∈ primitiveRoots N ℂ, ‖aeval w f‖ ^ 2 < 9 / 4 * N.totient →
    (∃ x y : ℂ, IsOfFinOrder x ∧ IsOfFinOrder y ∧ aeval z f = x + y) ∨
      ∃ (ξ ζ : ℂ) (g : ℤ[X]), IsOfFinOrder ξ ∧ ζ ^ 210 = 1 ∧ aeval z f = ξ * aeval ζ g := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro f z hN hz h
    have hzf : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN, hz.pow_eq_one⟩
    -- multiplying by a root of unity keeps both alternatives
    have hmul : ∀ {r w : ℂ}, IsOfFinOrder r →
        ((∃ x y : ℂ, IsOfFinOrder x ∧ IsOfFinOrder y ∧ w = x + y) ∨
          ∃ (ξ ζ : ℂ) (g : ℤ[X]), IsOfFinOrder ξ ∧ ζ ^ 210 = 1 ∧ w = ξ * aeval ζ g) →
        ((∃ x y : ℂ, IsOfFinOrder x ∧ IsOfFinOrder y ∧ r * w = x + y) ∨
          ∃ (ξ ζ : ℂ) (g : ℤ[X]), IsOfFinOrder ξ ∧ ζ ^ 210 = 1 ∧ r * w = ξ * aeval ζ g) := by
      rintro r w hr (⟨x, y, hx, hy, rfl⟩ | ⟨ξ, ζ, g, hξ, hζ, rfl⟩)
      · exact Or.inl ⟨r * x, r * y, hr.mul hx, hr.mul hy, mul_add r x y⟩
      · exact Or.inr ⟨r * ξ, ζ, g, hr.mul hξ, hζ, (mul_assoc r ξ _).symm⟩
    have hzero : ∀ {w : ℂ}, w = 0 →
        (∃ x y : ℂ, IsOfFinOrder x ∧ IsOfFinOrder y ∧ w = x + y) ∨
          ∃ (ξ ζ : ℂ) (g : ℤ[X]), IsOfFinOrder ξ ∧ ζ ^ 210 = 1 ∧ w = ξ * aeval ζ g := by
      rintro w rfl
      exact Or.inr ⟨1, 1, 0, IsOfFinOrder.one, one_pow _, by simp⟩
    by_cases hsq : ∃ p, p.Prime ∧ p * p ∣ N
    · obtain ⟨p, hp, L', rfl⟩ := hsq
      rw [mul_assoc] at *
      set L := p * L'
      have hL : 0 < L := Nat.pos_of_ne_zero fun h => by simp [h] at hN
      have hpL : p ∣ L := dvd_mul_right p L'
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      obtain ⟨g, hg, hsum⟩ := exists_split_sq hp hL hpL f
      have hy : IsPrimitiveRoot (z ^ p) L := hz.pow hN rfl
      rw [hsum, Nat.totient_mul_of_prime_of_dvd hp hpL, Nat.cast_mul] at h
      have h' : ∑ i, ∑ w ∈ primitiveRoots L ℂ, ‖aeval w (g i)‖ ^ 2 < 9 / 4 * L.totient :=
        lt_of_mul_lt_mul_left (by linarith) hp0.le
      set s := univ.filter fun i => aeval (z ^ p) (g i) ≠ 0
      have hval : aeval z f = ∑ i ∈ s, z ^ (i : ℕ) * aeval (z ^ p) (g i) := by
        rw [hg, Finset.sum_filter_of_ne fun i _ hi => right_ne_zero_of_mul hi]
      have hs := (Finset.sum_le_univ_sum_of_nonneg (s := s) fun k => Finset.sum_nonneg
        fun w (_ : w ∈ primitiveRoots L ℂ) => sq_nonneg ‖aeval w (g k)‖).trans_lt h'
      have hone : ∀ i ∈ s, (L.totient : ℝ) ≤ ∑ w ∈ primitiveRoots L ℂ, ‖aeval w (g i)‖ ^ 2 :=
        fun i hi => totient_le_sum_sq hL hy (Finset.mem_filter.1 hi).2
      have hφ : (0 : ℝ) < L.totient := by exact_mod_cast Nat.totient_pos.2 hL
      have hcard : (s.card : ℝ) < 3 := by
        have := (Finset.card_nsmul_le_sum s _ _ hone).trans_lt hs
        rw [nsmul_eq_mul] at this
        linarith [lt_of_mul_lt_mul_right this hφ.le]
      have hcard' : s.card < 3 := by exact_mod_cast hcard
      rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with h0 | h0 | h0
      · exact hzero (by rw [hval, Finset.card_eq_zero.1 h0, Finset.sum_empty])
      · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h0
        rw [hval, hi, Finset.sum_singleton]
        refine hmul hzf.pow (ih L (lt_mul_of_one_lt_left hL hp.one_lt) hL hy ?_)
        rwa [hi, Finset.sum_singleton] at hs
      · obtain ⟨i, j, hij, hi⟩ := Finset.card_eq_two.1 h0
        rw [hi, Finset.sum_pair hij] at hs
        have hi' := hone i (by rw [hi]; simp)
        have hj' := hone j (by rw [hi]; simp)
        refine Or.inl ⟨_, _, (hzf.pow (n := (i : ℕ))).mul (isOfFinOrder_of_sum_sq_lt
            (f := g i) hL hy
            (Finset.mem_filter.1 (show i ∈ s by rw [hi]; simp)).2 (by linarith)),
          (hzf.pow (n := (j : ℕ))).mul (isOfFinOrder_of_sum_sq_lt (f := g j) hL hy
            (Finset.mem_filter.1 (show j ∈ s by rw [hi]; simp)).2 (by linarith)), ?_⟩
        rw [hval, hi, Finset.sum_pair hij]
    have hsf : Squarefree N := Nat.squarefree_iff_prime_squarefree.2 fun p hp hd =>
      hsq ⟨p, hp, hd⟩
    by_cases hlarge : ∃ p, p.Prime ∧ p ∣ N ∧ 11 ≤ p
    swap
    · refine Or.inr ⟨1, z, f, IsOfFinOrder.one, ?_, (one_mul _).symm⟩
      have hdvd : N ∣ 210 := by
        rw [← Nat.prod_primeFactors_of_squarefree hsf]
        refine (Finset.prod_dvd_prod_of_subset _ ({2, 3, 5, 7} : Finset ℕ) id fun p hp => ?_).trans
          (by decide)
        have hp' := Nat.mem_primeFactors.1 hp
        have hlt : p < 11 := by
          by_contra! hge
          exact hlarge ⟨p, hp'.1, hp'.2.1, hge⟩
        have hpp := hp'.1
        interval_cases p <;> first | decide | exact absurd hpp (by decide)
      obtain ⟨k, hk⟩ := hdvd
      rw [hk, pow_mul, hz.pow_eq_one, one_pow]
    obtain ⟨p, hp, hpN, h11⟩ := hlarge
    obtain ⟨L, rfl, hL, hLN⟩ := exists_eq_prime_mul
      ((lt_of_lt_of_le (by omega) (Nat.le_of_dvd hN hpN) : 1 < N)) hp hpN
    have hpL : ¬ p ∣ L := fun hd => hsq ⟨p, hp, mul_dvd_mul_left p hd⟩
    obtain ⟨x, y, hx, hy, rfl⟩ := exists_eq_mul hp.pos hL (hp.coprime_iff_not_dvd.2 hpL) hz
    obtain ⟨g, a, s, hg, hzer, hs, hc₁, hc₂, hsum⟩ := exists_common_part hp hL hpL h hy
    have hxf : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.2 ⟨p, hp.pos, hx.pow_eq_one⟩
    have hval := (hg x y hx.pow_eq_one).trans <| sum_eq_sum_sub (s := s) hp.one_lt hx
      fun i hi => by have := hzer i hi y hy; rwa [map_sub, sub_eq_zero] at this
    have h11' : (11 : ℝ) ≤ p := by exact_mod_cast h11
    have hk : s.card < 3 := by
      by_contra! hk
      rcases Nat.lt_or_ge s.card 5 with h5 | h5
      · have hb : ((2 * (s.card * (p - s.card)) : ℕ) : ℝ) =
            2 * ((s.card : ℝ) * ((p : ℝ) - s.card)) := by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_ofNat]
        rw [hb] at hc₂
        interval_cases s.card <;> norm_num at hc₂ <;> linarith
      · have hb : ((p * 5 : ℕ) : ℝ) ≤ ((p * s.card : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_left p h5
        push_cast at hb hc₁
        linarith
    rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with h0 | h0 | h0
    · exact hzero (by rw [hval, Finset.card_eq_zero.1 h0, Finset.sum_empty])
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h0
      rw [hval, Finset.sum_singleton, ← map_sub]
      rw [Finset.sum_singleton, h0] at hsum
      exact hmul hxf.pow (ih L hLN hL hy (sum_sq_lt_of_single hp hsum))
    · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 h0
      rw [Finset.sum_pair hij, h0, Nat.cast_sub (by omega), Nat.cast_ofNat] at hsum
      have hi' := totient_le_sum_sq hL hy (hs i (by simp))
      have hj' := totient_le_sum_sq hL hy (hs j (by simp))
      set A := ∑ w ∈ primitiveRoots L ℂ, ‖aeval w (g i - g a)‖ ^ 2
      set B := ∑ w ∈ primitiveRoots L ℂ, ‖aeval w (g j - g a)‖ ^ 2
      have hAB : A + B < 5 / 2 * L.totient := by
        by_contra hcon
        have h1 := mul_le_mul_of_nonneg_left (not_lt.1 hcon)
          (by linarith : (0 : ℝ) ≤ (p : ℝ) - 2)
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (p : ℝ) - 11)
          (Nat.cast_nonneg L.totient : (0 : ℝ) ≤ L.totient)]
      refine Or.inl ⟨_, _, (hxf.pow (n := (i : ℕ))).mul (isOfFinOrder_of_sum_sq_lt
          (f := g i - g a) hL hy
          (hs i (by simp)) (by linarith)),
        (hxf.pow (n := (j : ℕ))).mul (isOfFinOrder_of_sum_sq_lt
          (f := g j - g a) hL hy (hs j (by simp))
          (by linarith)), ?_⟩
      rw [hval, Finset.sum_pair hij, map_sub, map_sub]

end SmallIndexSubfactors
