/-
The even part of the integral form of the Cartan part of a quantum group of rank one.
-/
import Canon.Lemmas.QuantumGroup.IntegralFree.CartanRankOne

/-!
# The even part of the integral Cartan part in rank one

Let `H` be a commutative algebra over a field `k`, let `v` be a unit of `k` which is not a root
of unity, and let `K`, `K'` be mutually inverse elements of `H`.  Let `A` be a coefficient ring
mapping to `k` whose image contains `v` and `v⁻¹`.

The integral Cartan part in rank one is spanned over `A` by the elements `[K; 0 choose t]` and
`K [K; 0 choose t]`.  Its elements that are Laurent polynomials in `K²` are described here: the
element `evenBinom v K K' t` is `[K; r choose t]` for `t = 2 r` and `K [K; r choose t]` for
`t = 2 r + 1`, and the `A`-span `evenSpan A v K K'` of these elements is stable under multiplication
by `K²` and `K'²` and contains every `K^(t mod 2) [K; c choose t]`
(`pow_mul_kBinom_mem_evenSpan`).  So the whole integral Cartan part is the sum of
`evenSpan A v K K'` and of its multiple by `K` (`binomSpan_le_evenSpan_sup`).
-/

namespace Published3.EvenPart

open _root_.QuantumGroup _root_.QuantumGroup.KBinomial

variable {A k H : Type*} [CommRing A] [Field k] [CommRing H] [Algebra A k] [Algebra k H]
  [Algebra A H] [IsScalarTower A k H]

/-- The element `K^(t mod 2) [K; ⌊t / 2⌋ choose t]`, a Laurent polynomial in `K²`. -/
noncomputable def evenBinom (v : kˣ) (K K' : H) (t : ℕ) : H :=
  K ^ (t % 2) * kBinom v K K' (t / 2 : ℕ) t

variable (A) in
/-- The `A`-span of the elements `K^(t mod 2) [K; ⌊t / 2⌋ choose t]`, `t ≥ 0`. -/
def evenSpan (v : kˣ) (K K' : H) : Submodule A H :=
  Submodule.span A (Set.range (evenBinom v K K'))

variable {v : kˣ} {K K' : H}

omit [Algebra A k] [IsScalarTower A k H] in
/-- The elements `evenBinom v K K' t` lie in their span. -/
theorem evenBinom_mem_evenSpan (t : ℕ) : evenBinom v K K' t ∈ evenSpan A v K K' :=
  Submodule.subset_span ⟨t, rfl⟩

section

variable (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1)

include hv in
/-- The scalar `(v^n - v^(-n)) [n]⁻¹ (v - v⁻¹)⁻¹` is `1` for `n ≠ 0`. -/
theorem sub_mul_inv_qInt_mul_inv {n : ℤ} (hn : n ≠ 0) :
    ((v : k) ^ n - (v : k) ^ (-n)) * (qInt v n)⁻¹ * ((v : k) - (v : k)⁻¹)⁻¹ = 1 := by
  have hd := sub_inv_ne_zero hv
  have h := qInt_ne_zero hv hn
  rw [qInt_eq_div v hd] at h ⊢
  have h2 : (v : k) ^ n - (v : k) ^ (-n) ≠ 0 := fun h0 => h (by rw [h0, zero_div])
  rw [inv_div, mul_assoc, div_mul_eq_mul_div, mul_inv_cancel₀ hd, one_div, mul_inv_cancel₀ h2]

include hv in
/-- The recurrence
`(v^(t+1) - v^(-(t+1))) [K; c choose t+1] = (v^(c-t) K - v^(t-c) K') [K; c choose t]`. -/
theorem sub_smul_kBinom_succ (c : ℤ) (t : ℕ) :
    ((v : k) ^ ((t : ℤ) + 1) - (v : k) ^ (-((t : ℤ) + 1))) • kBinom v K K' c (t + 1) =
      ((v : k) ^ (c - t) • K - (v : k) ^ (-(c - t)) • K') * kBinom v K K' c t := by
  have h1 := sub_mul_inv_qInt_mul_inv hv (n := (t : ℤ) + 1) (by omega)
  rw [kBinom, kBracket]
  simp only [mul_smul_comm, smul_smul]
  rw [← mul_assoc, h1, one_smul, mul_comm]

include hv in
/-- The recurrence
`(v^(t+1) - v^(-(t+1))) [K; c choose t+1] = (v^c K - v^(-c) K') [K; c-1 choose t]`. -/
theorem sub_smul_kBinom_succ_left (c : ℤ) (t : ℕ) :
    ((v : k) ^ ((t : ℤ) + 1) - (v : k) ^ (-((t : ℤ) + 1))) • kBinom v K K' c (t + 1) =
      ((v : k) ^ c • K - (v : k) ^ (-c) • K') * kBinom v K K' (c - 1) t := by
  have h1 := sub_mul_inv_qInt_mul_inv hv (n := (t : ℤ) + 1) (by omega)
  rw [kBinom_succ_left, kBracket]
  simp only [smul_mul_assoc, smul_smul]
  rw [← mul_assoc, h1, one_smul]

include hv in
/-- The recurrence from an even index `t = 2 r`:
`(v^(t+1) - v^(-(t+1))) Q (t+1) = v^(-r) K² Q t - v^r Q t` for `Q = evenBinom v K K'`. -/
theorem sub_smul_evenBinom_two_mul_add_one (hKK' : K * K' = 1) (r : ℕ) :
    ((v : k) ^ (((2 * r : ℕ) : ℤ) + 1) - (v : k) ^ (-(((2 * r : ℕ) : ℤ) + 1))) •
        evenBinom v K K' (2 * r + 1) =
      (v : k) ^ (-(r : ℤ)) • (K ^ 2 * evenBinom v K K' (2 * r)) -
        (v : k) ^ (r : ℤ) • evenBinom v K K' (2 * r) := by
  have h := sub_smul_kBinom_succ (K := K) (K' := K') hv r (2 * r)
  have e1 : (2 * r + 1) % 2 = 1 := by omega
  have e2 : (2 * r + 1) / 2 = r := by omega
  have e3 : (2 * r) % 2 = 0 := by omega
  have e4 : 2 * r / 2 = r := by omega
  have e5 : (r : ℤ) - ((2 * r : ℕ) : ℤ) = -r := by push_cast; ring
  have e6 : K * (K' * kBinom v K K' r (2 * r)) = kBinom v K K' r (2 * r) := by
    rw [← mul_assoc, hKK', one_mul]
  rw [evenBinom, evenBinom, e1, e2, e3, e4, pow_zero, one_mul, pow_one, ← mul_smul_comm, h, e5,
    neg_neg, sub_mul, mul_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, e6,
    ← mul_assoc, sq]

include hv in
/-- The recurrence from an odd index `t = 2 r + 1`:
`(v^(t+1) - v^(-(t+1))) Q (t+1) = v^(r+1) Q t - v^(-(r+1)) K'² Q t` for `Q = evenBinom v K K'`. -/
theorem sub_smul_evenBinom_two_mul_add_two (hKK' : K * K' = 1) (r : ℕ) :
    ((v : k) ^ (((2 * r + 1 : ℕ) : ℤ) + 1) - (v : k) ^ (-(((2 * r + 1 : ℕ) : ℤ) + 1))) •
        evenBinom v K K' (2 * r + 2) =
      (v : k) ^ ((r : ℤ) + 1) • evenBinom v K K' (2 * r + 1) -
        (v : k) ^ (-((r : ℤ) + 1)) • (K' ^ 2 * evenBinom v K K' (2 * r + 1)) := by
  have h := sub_smul_kBinom_succ_left (K := K) (K' := K') hv ((r : ℤ) + 1) (2 * r + 1)
  have e1 : (2 * r + 2) % 2 = 0 := by omega
  have e2 : (2 * r + 2) / 2 = r + 1 := by omega
  have e3 : (2 * r + 1) % 2 = 1 := by omega
  have e4 : (2 * r + 1) / 2 = r := by omega
  have e6 : K' ^ 2 * (K * kBinom v K K' r (2 * r + 1)) = K' * kBinom v K K' r (2 * r + 1) := by
    rw [sq, mul_assoc, ← mul_assoc K' K, mul_comm K' K, hKK', one_mul]
  rw [evenBinom, evenBinom, e1, e2, e3, e4, pow_zero, one_mul, pow_one, e6, Nat.cast_succ r,
    h, add_sub_cancel_right, sub_mul, smul_mul_assoc, smul_mul_assoc]

variable (hvA : (v : k) ∈ (algebraMap A k).range)
  (hvA' : ((v⁻¹ : kˣ) : k) ∈ (algebraMap A k).range)

include hvA hvA' in
/-- The difference of a power of `v` and its inverse comes from `A`. -/
theorem zpow_sub_zpow_mem_range (n : ℤ) :
    (v : k) ^ n - (v : k) ^ (-n) ∈ (algebraMap A k).range :=
  sub_mem (zpow_mem_range hvA hvA' _) (zpow_mem_range hvA hvA' _)

/-- From `b₁ = p x - p' b₀` with `p p' = 1` follows `x = p' b₁ + p'² b₀`. -/
theorem eq_of_eq_smul_sub_smul {p p' : k} {x b₀ b₁ : H} (hpp : p * p' = 1)
    (h : b₁ = p • x - p' • b₀) : x = p' • b₁ + (p' * p') • b₀ := by
  have e : p' * p = 1 := by rw [mul_comm, hpp]
  rw [h, smul_sub, smul_smul, smul_smul, e, one_smul, sub_add_cancel]

include hv hvA hvA' in
/-- The span of the elements `evenBinom v K K' t` is stable under multiplication by `K²` and by
`K'²`. -/
theorem sq_mul_evenBinom_mem (hKK' : K * K' = 1) (t : ℕ) :
    K ^ 2 * evenBinom v K K' t ∈ evenSpan A v K K' ∧
      K' ^ 2 * evenBinom v K K' t ∈ evenSpan A v K K' := by
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  have hz (n : ℤ) {x : H} (hx : x ∈ evenSpan A v K K') : (v : k) ^ n • x ∈ evenSpan A v K K' :=
    smul_mem_of_mem_range' _ (zpow_mem_range hvA hvA' n) hx
  have hd (n : ℤ) {x : H} (hx : x ∈ evenSpan A v K K') :
      ((v : k) ^ n - (v : k) ^ (-n)) • x ∈ evenSpan A v K K' :=
    smul_mem_of_mem_range' _ (zpow_sub_zpow_mem_range hvA hvA' n) hx
  have hp (n : ℤ) : (v : k) ^ n * (v : k) ^ (-n) = 1 := by
    rw [← zpow_add₀ hv0, add_neg_cancel, zpow_zero]
  have hp' (n : ℤ) : (v : k) ^ (-n) * (v : k) ^ n = 1 := by rw [mul_comm, hp]
  have hsq : K ^ 2 * K' ^ 2 = 1 := by rw [← mul_pow, hKK', one_pow]
  have hsq' : K' ^ 2 * K ^ 2 = 1 := by rw [mul_comm, hsq]
  have hmem (t : ℕ) := evenBinom_mem_evenSpan (A := A) (v := v) (K := K) (K' := K') t
  have h1 (r : ℕ) : K ^ 2 * evenBinom v K K' (2 * r) ∈ evenSpan A v K K' := by
    rw [eq_of_eq_smul_sub_smul (hp' r) (sub_smul_evenBinom_two_mul_add_one hv hKK' r),
      ← zpow_add₀ hv0]
    exact add_mem (hz _ (hd _ (hmem _))) (hz _ (hmem _))
  have h2 (r : ℕ) : K' ^ 2 * evenBinom v K K' (2 * r + 1) ∈ evenSpan A v K K' := by
    have h := sub_smul_evenBinom_two_mul_add_two hv hKK' r
    rw [← neg_inj, neg_sub] at h
    rw [eq_of_eq_smul_sub_smul (hp' _) h, ← zpow_add₀ hv0]
    exact add_mem (hz _ (neg_mem (hd _ (hmem _)))) (hz _ (hmem _))
  have h3 (r : ℕ) : K' ^ 2 * evenBinom v K K' (2 * r) ∈ evenSpan A v K K' := by
    have h := congrArg (K' ^ 2 * ·) (sub_smul_evenBinom_two_mul_add_one hv hKK' r)
    simp only [mul_sub, mul_smul_comm, ← mul_assoc, hsq', one_mul] at h
    rw [← neg_inj, neg_sub] at h
    rw [eq_of_eq_smul_sub_smul (hp _) h, ← zpow_add₀ hv0]
    exact add_mem (hz _ (neg_mem (hd _ (h2 _)))) (hz _ (hmem _))
  have h4 (r : ℕ) : K ^ 2 * evenBinom v K K' (2 * r + 1) ∈ evenSpan A v K K' := by
    have h := congrArg (K ^ 2 * ·) (sub_smul_evenBinom_two_mul_add_two hv hKK' r)
    simp only [mul_sub, mul_smul_comm, ← mul_assoc, hsq, one_mul] at h
    rw [eq_of_eq_smul_sub_smul (hp _) h, ← zpow_add₀ hv0]
    exact add_mem (hz _ (hd _ (h1 (r + 1)))) (hz _ (hmem _))
  obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' t
  · exact ⟨h1 r, h3 r⟩
  · exact ⟨h4 r, h2 r⟩

include hv hvA hvA' in
/-- The span of the elements `evenBinom v K K' t` is stable under multiplication by `K²`. -/
theorem sq_mul_mem_evenSpan (hKK' : K * K' = 1) {x : H} (hx : x ∈ evenSpan A v K K') :
    K ^ 2 * x ∈ evenSpan A v K K' := by
  have h : evenSpan A v K K' ≤ (evenSpan A v K K').comap (LinearMap.mulLeft A (K ^ 2)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨t, rfl⟩
    exact (sq_mul_evenBinom_mem hv hvA hvA' hKK' t).1
  exact h hx

include hv hvA hvA' in
/-- The span of the elements `evenBinom v K K' t` is stable under multiplication by `K'²`. -/
theorem sq_mul_mem_evenSpan' (hKK' : K * K' = 1) {x : H} (hx : x ∈ evenSpan A v K K') :
    K' ^ 2 * x ∈ evenSpan A v K K' := by
  have h : evenSpan A v K K' ≤ (evenSpan A v K K').comap (LinearMap.mulLeft A (K' ^ 2)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨t, rfl⟩
    exact (sq_mul_evenBinom_mem hv hvA hvA' hKK' t).2
  exact h hx

include hv hvA hvA' in
/-- Every element `K^(t mod 2) [K; c choose t]` lies in the span of the elements
`evenBinom v K K' s`. -/
theorem pow_mul_kBinom_mem_evenSpan (hKK' : K * K' = 1) (c : ℤ) (t : ℕ) :
    K ^ (t % 2) * kBinom v K K' c t ∈ evenSpan A v K K' := by
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  have hK'K : K' * K = 1 := by rw [mul_comm, hKK']
  induction t generalizing c with
  | zero =>
    have h := evenBinom_mem_evenSpan (A := A) (v := v) (K := K) (K' := K') 0
    exact h
  | succ t ih =>
    have hK' (c : ℤ) : K ^ ((t + 1) % 2) * (kBinom v K K' c t * K') ∈ evenSpan A v K K' := by
      obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' t
      · have h := ih c
        have e1 : 2 * r % 2 = 0 := by omega
        have e2 : (2 * r + 1) % 2 = 1 := by omega
        rw [e1, pow_zero, one_mul] at h
        rwa [e2, pow_one, mul_left_comm, hKK', mul_one]
      · have h := sq_mul_mem_evenSpan' hv hvA hvA' hKK' (ih c)
        have e1 : (2 * r + 1) % 2 = 1 := by omega
        have e2 : (2 * r + 1 + 1) % 2 = 0 := by omega
        rw [e1, pow_one, sq, mul_assoc, ← mul_assoc K' K, hK'K, one_mul] at h
        rwa [e2, pow_zero, one_mul, mul_comm]
    have hz (n : ℤ) {x : H} (hx : x ∈ evenSpan A v K K') : (v : k) ^ n • x ∈ evenSpan A v K K' :=
      smul_mem_of_mem_range' _ (zpow_mem_range hvA hvA' n) hx
    have key (c : ℤ) : K ^ ((t + 1) % 2) * kBinom v K K' (c + 1) (t + 1) ∈ evenSpan A v K K' ↔
        K ^ ((t + 1) % 2) * kBinom v K K' c (t + 1) ∈ evenSpan A v K K' := by
      rw [kBinom_succ_succ hv hKK' hK'K, mul_add, mul_smul_comm, mul_smul_comm,
        Submodule.add_mem_iff_left _ (hz _ (hK' c))]
      refine ⟨fun h => ?_, fun h => hz _ h⟩
      have h' := hz (-((t : ℤ) + 1)) h
      rwa [smul_smul, ← zpow_add₀ hv0, neg_add_cancel, zpow_zero, one_smul] at h'
    have hbase := evenBinom_mem_evenSpan (A := A) (v := v) (K := K) (K' := K') (t + 1)
    have hall (n : ℤ) : K ^ ((t + 1) % 2) * kBinom v K K' (((t + 1) / 2 : ℕ) + n) (t + 1) ∈
        evenSpan A v K K' := by
      induction n using Int.induction_on with
      | zero => rwa [add_zero]
      | succ n ih => rwa [← add_assoc, key]
      | pred n ih => rwa [← key, add_assoc, sub_add_cancel]
    have h := hall (c - ((t + 1) / 2 : ℕ))
    rwa [add_sub_cancel] at h

include hv hvA hvA' in
/-- **The two parities.**  The integral Cartan part in rank one is contained in the sum of the span
of the elements `evenBinom v K K' t` and of its multiple by `K`. -/
theorem binomSpan_le_evenSpan_sup (hKK' : K * K' = 1) :
    binomSpan A v K K' ≤
      evenSpan A v K K' ⊔ (evenSpan A v K K').map (LinearMap.mulLeft A K) := by
  have hK'K : K' * K = 1 := by rw [mul_comm, hKK']
  have h (t : ℕ) : (t % 2 = 0 → kBinom v K K' 0 t ∈ evenSpan A v K K') ∧
      (t % 2 = 1 → K * kBinom v K K' 0 t ∈ evenSpan A v K K') := by
    have h0 := pow_mul_kBinom_mem_evenSpan hv hvA hvA' hKK' 0 t
    refine ⟨fun ht => ?_, fun ht => ?_⟩
    · rwa [ht, pow_zero, one_mul] at h0
    · rwa [ht, pow_one] at h0
  refine binomSpan_le (fun t => ?_) (fun t => ?_)
  · obtain ht | ht := Nat.mod_two_eq_zero_or_one t
    · exact Submodule.mem_sup_left ((h t).1 ht)
    · refine Submodule.mem_sup_right ⟨K' ^ 2 * (K * kBinom v K K' 0 t),
        sq_mul_mem_evenSpan' hv hvA hvA' hKK' ((h t).2 ht), ?_⟩
      rw [LinearMap.mulLeft_apply, sq, mul_assoc K' K', ← mul_assoc K' K, hK'K, one_mul,
        ← mul_assoc, hKK', one_mul]
  · obtain ht | ht := Nat.mod_two_eq_zero_or_one t
    · exact Submodule.mem_sup_right ⟨_, (h t).1 ht, rfl⟩
    · exact Submodule.mem_sup_left ((h t).2 ht)

end

end Published3.EvenPart
