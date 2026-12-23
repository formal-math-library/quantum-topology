/-
Divisor classes of degree zero on a curve are divisible by the integers invertible in the constants.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.SimplePoleSpan
import Canon.Lemmas.StatementNotions.EtaleCohomology.CurveClassGroup.Link
import Canon.Lemmas.StatementNotions.EtaleCohomology.CurveClassGroup.Vanishing

/-!
# Divisibility of divisor classes

Let `l` be invertible in an algebraically closed field `k` of any characteristic.  Then two points
of a curve over `k` differ by the divisor of a function and `l` times a divisor: the generic points
near the two have a common specialisation.  So the divisor classes of degree zero are divisible by
`l`.

## Main results

* `CurveField.Divisible.exists_ord_eq`: the difference of two points.
-/

open AlgebraicSet CurveField PowerSeries

namespace StatementNotions.CurveField.Divisible

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The common order of two functions whose quotient is an `l`-th power, modulo `l`. -/
theorem exists_forall_ord_eq {l : ℕ} (hl : l ≠ 0) {f₀ f₁ f₂ : K} (h : f₁ ^ l = f₀ ^ (l - 1) * f₂)
    (h0 : f₀ ≠ 0 ∨ f₂ ≠ 0) : ∃ g : K, g ≠ 0 ∧ ∀ Q : Place k K, ∃ μ e : ℤ,
      (∀ n, f₀ ∈ ordGE Q n ∧ f₂ ∈ ordGE Q n ↔ n ≤ μ) ∧ ord Q g = μ + l * e := by
  by_cases hf₀ : f₀ = 0
  · have hf₂ : f₂ ≠ 0 := h0.resolve_left (not_not.2 hf₀)
    refine ⟨f₂, hf₂, fun Q => ⟨ord Q f₂, 0, fun n => ?_, by rw [mul_zero, add_zero]⟩⟩
    simp [hf₀, mem_ordGE, hf₂]
  by_cases hf₂ : f₂ = 0
  · refine ⟨f₀, hf₀, fun Q => ⟨ord Q f₀, 0, fun n => ?_, by rw [mul_zero, add_zero]⟩⟩
    simp [hf₀, mem_ordGE, hf₂]
  have hf₁ : f₁ ≠ 0 := fun h1 => mul_ne_zero (pow_ne_zero (l - 1) hf₀) hf₂ (by
    rw [← h, h1, zero_pow hl])
  refine ⟨f₀, hf₀, fun Q => ?_⟩
  have h1 := congrArg (ord Q) h
  rw [ord_pow, ord_mul Q (pow_ne_zero _ hf₀) hf₂, ord_pow,
    Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hl), Nat.cast_one] at h1
  rcases le_total (ord Q f₀) (ord Q f₂) with h2 | h2
  · refine ⟨ord Q f₀, 0, fun n => ?_, by rw [mul_zero, add_zero]⟩
    simp only [mem_ordGE, hf₀, hf₂, false_or]
    omega
  · refine ⟨ord Q f₂, ord Q f₀ - ord Q f₁, fun n => ?_, by linear_combination h1⟩
    simp only [mem_ordGE, hf₀, hf₂, false_or]
    omega

/-- The order of the multiples of two functions. -/
theorem span_le_ordGE_iff {V : Submodule k K} {Q : Place k K} {δ : ℤ} (hV : V ≤ ordGE Q δ)
    (hδ : ∃ r ∈ V, r ≠ 0 ∧ ord Q r = δ) {f₀ f₂ : K} {n : ℤ} :
    Submodule.span k {p | ∃ r ∈ V, p = r * f₀ ∨ p = r * f₂} ≤ ordGE Q n ↔
      f₀ ∈ ordGE Q (n - δ) ∧ f₂ ∈ ordGE Q (n - δ) := by
  constructor
  · intro h
    obtain ⟨r, hr, hr0, hrδ⟩ := hδ
    have h1 : ∀ f, r * f ∈ ordGE Q n → f ∈ ordGE Q (n - δ) := fun f hf => by
      have h2 := mul_mem_ordGE (Or.inr (by rw [ord_inv, hrδ]) : r⁻¹ ∈ ordGE Q (-δ)) hf
      rwa [inv_mul_cancel_left₀ hr0, neg_add_eq_sub] at h2
    exact ⟨h1 _ (h (Submodule.subset_span ⟨r, hr, Or.inl rfl⟩)),
      h1 _ (h (Submodule.subset_span ⟨r, hr, Or.inr rfl⟩))⟩
  · rintro ⟨h0, h2⟩
    refine Submodule.span_le.2 ?_
    rintro _ ⟨r, hr, rfl | rfl⟩
    · simpa using mul_mem_ordGE (hV hr) h0
    · simpa using mul_mem_ordGE (hV hr) h2

/-- Elements with one leading term have one order. -/
theorem ord_eq_of_sub_mem {Q : Place k K} {c f : K} (hc : c ≠ 0) {a : ℤ} (ha : ord Q c = a)
    (h : c - f ∈ ordGE Q (a + 1)) : f ≠ 0 ∧ ord Q f = a := by
  rcases eq_or_ne (c - f) 0 with h1 | h1
  · obtain rfl := sub_eq_zero.1 h1
    exact ⟨hc, ha⟩
  · have h2 := h.resolve_left h1
    have h3 := ord_add_eq_of_lt Q hc (neg_ne_zero.2 h1) (by rw [ord_neg]; omega)
    rwa [neg_sub, add_sub_cancel, ha] at h3

variable [IsAlgClosed k] [IsCurveField k K]

/-- **Functions with one further pole** `P` that serve all other places. -/
theorem exists_parameters (P : Place k K) {l : ℕ} (hl : l ≠ 0) : ∃ (n N : ℤ) (φ : K),
    0 ≤ n ∧ 0 ≤ N ∧ φ ∈ H0 (divisorLattice (Finsupp.single P n)) ∧ (∀ c : k, φ ≠ algebraMap k K c) ∧
    ∀ x, x ≠ P →
      (∀ c : K, ∃ u : K, c - u ∈ x.ring ∧
        ∀ Q, Q ≠ x → u ∈ divisorLattice (Finsupp.single P n) Q) ∧
      (∀ h ∈ H0 (divisorLattice (Finsupp.single P (N + l * n) - Finsupp.single x 1)),
        ∃ r ∈ H0 (divisorLattice (Finsupp.single P N - Finsupp.single x 1)),
          ∃ r' ∈ H0 (divisorLattice (Finsupp.single P N - Finsupp.single x 1)),
            h = r + r' * φ ^ l) ∧
      ∀ Q, Q ≠ P → ∃ r ∈ H0 (divisorLattice (Finsupp.single P N - Finsupp.single x 1)),
        r ≠ 0 ∧ ord Q r = Finsupp.single x 1 Q := by
  obtain ⟨d, hd⟩ := exists_forall_exists_sub_mem k K
  have hdeg : ∀ (D : Place k K →₀ ℤ) (Q : Place k K) (a : ℤ),
      degree (D - Finsupp.single Q a) = degree D - a := fun D Q a => by
    rw [degree, Finsupp.sum_sub_index fun _ _ _ => rfl, Finsupp.sum_single_index rfl]
    rfl
  have hdeg1 : ∀ a : ℤ, degree (Finsupp.single P a) = a := fun a => Finsupp.sum_single_index rfl
  obtain ⟨n, hn0, hnd⟩ : ∃ n : ℤ, 0 < n ∧ d < n := ⟨max d 0 + 1, by omega, by omega⟩
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one P
  have hln : 0 ≤ (l : ℤ) * n := by positivity
  have hl1 : (1 : ℤ) ≤ l := by omega
  -- the function with a pole at `P` only
  obtain ⟨φ, hφP, hφ⟩ := hd (Finsupp.single P (n - 1)) (by rw [hdeg1]; omega) P (π ^ (-n))
  rw [divisorLattice, Finsupp.single_eq_same, neg_sub, sub_eq_neg_add] at hφP
  obtain ⟨hφ0, hφn⟩ := ord_eq_of_sub_mem (zpow_ne_zero _ hπ0) (by rw [ord_zpow, hπ, mul_one]) hφP
  have hφQ : ∀ Q, Q ≠ P → φ ∈ ordGE Q 0 := fun Q hQ => by
    have h := hφ Q hQ
    rwa [divisorLattice, Finsupp.single_eq_of_ne hQ, neg_zero] at h
  have hP : ∀ {x}, x ≠ P → ∀ a : ℤ,
      divisorLattice (Finsupp.single P a - Finsupp.single x 1) P = ordGE P (-a) := fun hx a => by
    rw [divisorLattice, Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hx.symm,
      sub_zero]
  have hQ' : ∀ x Q, Q ≠ P → ∀ a : ℤ, divisorLattice (Finsupp.single P a - Finsupp.single x 1) Q =
      ordGE Q (Finsupp.single x 1 Q) := fun x Q hQ a => by
    rw [divisorLattice, Finsupp.sub_apply, Finsupp.single_eq_of_ne hQ, zero_sub, neg_neg]
  have hmono : ∀ (Q : Place k K) {a b : ℤ}, a ≤ b → ordGE Q b ≤ ordGE Q a := fun Q a b hab f =>
    Or.imp_right hab.trans
  refine ⟨n, l * n + n + 1, φ, hn0.le, by omega, mem_H0.2 fun Q => ?_, fun c hc => ?_, fun x hx =>
    ⟨fun c => ?_, fun h hh => ?_, fun Q hQ => ?_⟩⟩
  · rcases eq_or_ne Q P with rfl | hQ
    · rw [divisorLattice, Finsupp.single_eq_same]
      exact Or.inr hφn.ge
    · rw [divisorLattice, Finsupp.single_eq_of_ne hQ, neg_zero]
      exact hφQ Q hQ
  · rw [hc, ord_algebraMap] at hφn
    omega
  · obtain ⟨u, hu, hu'⟩ := hd (Finsupp.single P n) (by rw [hdeg1]; omega) x c
    refine ⟨u, ?_, hu'⟩
    rwa [divisorLattice, Finsupp.single_eq_of_ne hx, neg_zero, ordGE_zero] at hu
  · obtain ⟨f, hf, hf'⟩ := hd (Finsupp.single P (n + 1) - Finsupp.single x 1)
      (by rw [hdeg, hdeg1]; omega) P (h * (φ ^ l)⁻¹)
    have hl0 : φ ^ l ≠ 0 := pow_ne_zero l hφ0
    have hordl : ord P (φ ^ l) = -(l * n) := by rw [ord_pow, hφn, mul_neg]
    rw [hP hx] at hf
    refine ⟨h - f * φ ^ l, mem_H0.2 fun Q => ?_, f, mem_H0.2 fun Q => ?_, (sub_add_cancel _ _).symm⟩
    · rcases eq_or_ne Q P with rfl | hQ
      · have h1 := mul_mem_ordGE hf (Or.inr hordl.ge)
        rw [sub_mul, inv_mul_cancel_right₀ hl0] at h1
        rw [hP hx]
        exact hmono Q (by omega) h1
      · rw [hQ' x Q hQ]
        have h1 := mem_H0.1 hh Q
        have h2 := hf' Q hQ
        rw [hQ' x Q hQ] at h1 h2
        refine sub_mem h1 ?_
        have h3 : φ ^ l ∈ ordGE Q 0 := by
          have h4 := hφQ Q hQ
          rw [ordGE_zero, mem_regular] at h4 ⊢
          exact pow_mem h4 l
        rw [← add_zero (Finsupp.single x (1 : ℤ) Q)]
        exact mul_mem_ordGE h2 h3
    · rcases eq_or_ne Q P with rfl | hQ
      · have h1 := mem_H0.1 hh Q
        rw [hP hx] at h1 ⊢
        have h2 := mul_mem_ordGE h1
          (Or.inr (by rw [ord_inv, hordl, neg_neg]) : (φ ^ l)⁻¹ ∈ ordGE Q (l * n))
        have h3 := sub_mem (hmono Q (a := -(l * n + n + 1)) (by omega) h2) (hmono Q (by omega) hf)
        rwa [sub_sub_cancel] at h3
      · have h2 := hf' Q hQ
        rwa [hQ' x Q hQ] at h2 ⊢
  · obtain ⟨π', hπ'0, hπ'⟩ := exists_ord_eq_one Q
    have hln' : n ≤ l * n := le_mul_of_one_le_left hn0.le hl1
    obtain ⟨f, hf, hf'⟩ := hd (Finsupp.single P (l * n + n + 1) - Finsupp.single x 1 -
      Finsupp.single Q 1) (by rw [hdeg, hdeg, hdeg1]; omega) Q (π' ^ (Finsupp.single x (1 : ℤ) Q))
    rw [divisorLattice, Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.single_eq_of_ne hQ,
      Finsupp.single_eq_same, zero_sub, ← neg_add', neg_neg] at hf
    obtain ⟨hf0, hfQ⟩ := ord_eq_of_sub_mem (zpow_ne_zero _ hπ'0) (by rw [ord_zpow, hπ', mul_one]) hf
    refine ⟨f, mem_H0.2 fun Q' => ?_, hf0, hfQ⟩
    rcases eq_or_ne Q' Q with rfl | hQQ
    · rw [hQ' x Q' hQ]
      exact Or.inr hfQ.ge
    · have h1 := hf' Q' hQQ
      rwa [divisorLattice, Finsupp.sub_apply _ (Finsupp.single Q 1), Finsupp.single_eq_of_ne hQQ,
        sub_zero] at h1

/-- **Two points differ by a function** and a multiple of `l`. -/
theorem exists_ord_eq {l : ℕ} (hl : (l : k) ≠ 0) (x x' : Place k K) : ∃ f : K, f ≠ 0 ∧
    ∀ Q, ∃ e : ℤ, ord Q f = Finsupp.single x 1 Q - Finsupp.single x' 1 Q + l * e := by
  classical
  have hl0 : l ≠ 0 := fun h => hl (by rw [h, Nat.cast_zero])
  have := infinite_place (k := k) (K := K)
  obtain ⟨P, hP⟩ := Infinite.exists_notMem_finset ({x, x'} : Finset (Place k K))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hP
  obtain ⟨n, N, φ, hn, hN, hφ, hφc, hpar⟩ := exists_parameters P hl0
  have hN' : 0 ≤ N + l * n := by positivity
  obtain ⟨m, g, hg⟩ := exists_span_range_eq_H0 (k := k) (K := K) (Finsupp.single P (N + l * n))
  obtain ⟨hU, hV, hr⟩ := hpar x (Ne.symm hP.1)
  obtain ⟨hU', hV', hr'⟩ := hpar x' (Ne.symm hP.2)
  obtain ⟨y, E, hy, hE⟩ := exists_link (Ne.symm hP.1) hl hn hN' hφ hU hV g hg
  obtain ⟨y', E', hy', hE'⟩ := exists_link (Ne.symm hP.2) hl hn hN' hφ hU' hV' g hg
  obtain ⟨A, ψ, A', ψ', hA, hA', hψ⟩ := exists_common_point (K := K) hy hy' (E ∪ E')
  obtain ⟨c, f₀, f₁, f₂, hc, hf, hspan⟩ := hE A ψ fun a ha => hA a (Finset.mem_union_left _ ha)
  obtain ⟨c', f₀', f₁', f₂', hc', hf', hspan'⟩ :=
    hE' A' ψ' fun a ha => hA' a (Finset.mem_union_right _ ha)
  obtain rfl : c = c' := funext fun i => by
    obtain ⟨h1, h2, h3⟩ := hc i
    obtain ⟨h4, h5, h6⟩ := hc' i
    rw [← h3, ← h6]
    exact hψ _ _ h2 h5 rfl
  -- the two functions are not both zero
  have hφL : φ ∈ Submodule.span k (Set.range g) := hg ▸ mem_H0.2 fun Q =>
    divisorLattice_mono (Finsupp.single_mono (le_add_of_nonneg_of_le hN
      (le_mul_of_one_le_left hn (by omega))) Q) (mem_H0.1 hφ Q)
  have hne : ∀ {V : Submodule k K} {f₀ f₂ : K},
      Submodule.span k {p | ∃ r ∈ V, p = r * f₀ ∨ p = r * f₂} =
        Submodule.span k (Set.range fun i => g i - algebraMap k K (c i)) → f₀ ≠ 0 ∨ f₂ ≠ 0 := by
    intro V f₀ f₂ h
    by_contra! h0
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hφL
    refine hφc (∑ i, a i * c i) ?_
    rw [← ha, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : g i - algebraMap k K (c i) ∈ (⊥ : Submodule k K) := by
      have h2 : Submodule.span k {p | ∃ r ∈ V, p = r * f₀ ∨ p = r * f₂} ≤ ⊥ :=
        Submodule.span_le.2 (by
          rintro _ ⟨r, -, rfl | rfl⟩
          · simp [h0.1]
          · simp [h0.2])
      exact h2 (h ▸ Submodule.subset_span ⟨i, rfl⟩)
    rw [sub_eq_zero.1 h1, map_mul, Algebra.smul_def]
  obtain ⟨G, hG, hGQ⟩ := exists_forall_ord_eq (k := k) hl0 hf (hne hspan)
  obtain ⟨G', hG', hGQ'⟩ := exists_forall_ord_eq (k := k) hl0 hf' (hne hspan')
  have hlat : ∀ (z : Place k K), z ≠ P → ∀ Q, Q ≠ P →
      H0 (divisorLattice (Finsupp.single P N - Finsupp.single z 1)) ≤
        ordGE Q (Finsupp.single z (1 : ℤ) Q) := fun z hz Q hQ r hr => by
    have h := mem_H0.1 hr Q
    rwa [divisorLattice, Finsupp.sub_apply, Finsupp.single_eq_of_ne hQ, zero_sub, neg_neg] at h
  have hdvd : ∀ Q, Q ≠ P → ∃ e : ℤ, ord Q (G' * G⁻¹) =
      Finsupp.single x 1 Q - Finsupp.single x' 1 Q + l * e := fun Q hQ => by
    obtain ⟨μ, e, hμ, he⟩ := hGQ Q
    obtain ⟨μ', e', hμ', he'⟩ := hGQ' Q
    have h1 : ∀ i : ℤ, i - Finsupp.single x 1 Q ≤ μ ↔ i - Finsupp.single x' 1 Q ≤ μ' := fun i => by
      rw [← hμ, ← hμ', ← span_le_ordGE_iff (hlat x (Ne.symm hP.1) Q hQ) (hr Q hQ),
        ← span_le_ordGE_iff (hlat x' (Ne.symm hP.2) Q hQ) (hr' Q hQ), hspan, hspan']
    have h2 := (h1 (μ + Finsupp.single x 1 Q)).1 (by omega)
    have h3 := (h1 (μ' + Finsupp.single x' 1 Q)).2 (by omega)
    refine ⟨e' - e, ?_⟩
    rw [ord_mul Q hG' (inv_ne_zero hG), ord_inv, he, he', mul_sub]
    omega
  refine ⟨G' * G⁻¹, mul_ne_zero hG' (inv_ne_zero hG), fun Q => ?_⟩
  rcases ne_or_eq Q P with hQ | rfl
  · exact hdvd Q hQ
  -- the remaining place, by the degree
  set D : Place k K →₀ ℤ := principal (G' * G⁻¹) - Finsupp.single x 1 + Finsupp.single x' 1 with hD
  have h1 : degree D = 0 := by
    rw [hD, degree, Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl,
      Finsupp.sum_sub_index fun _ _ _ => rfl, Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl, ← degree, degree_principal]
    rfl
  have h2 := Finsupp.add_sum_erase' D Q (fun _ n => n) fun _ => rfl
  have h3 : (l : ℤ) ∣ (D.erase Q).sum fun _ n => n := Finset.dvd_sum fun R hR => by
    have hRQ : R ≠ Q := fun h => by simp [h] at hR
    obtain ⟨e, he⟩ := hdvd R hRQ
    refine ⟨e, ?_⟩
    rw [Finsupp.erase_ne hRQ, hD, Finsupp.add_apply, Finsupp.sub_apply, principal_apply, he]
    ring
  obtain ⟨e, he⟩ := h3
  refine ⟨-e, ?_⟩
  have h4 : D Q = ord Q (G' * G⁻¹) := by
    rw [hD, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_eq_of_ne hP.1,
      Finsupp.single_eq_of_ne hP.2, sub_zero, add_zero, principal_apply]
  rw [Finsupp.single_eq_of_ne hP.1, Finsupp.single_eq_of_ne hP.2, ← h4]
  rw [he, ← degree, h1] at h2
  linear_combination h2

end StatementNotions.CurveField.Divisible
