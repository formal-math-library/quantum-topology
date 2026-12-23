import Canon.NumberTheory.HabiroRing.Evaluation

noncomputable section

open Polynomial

namespace HabiroRing.FurtherChecks

/-- For all `k, n`, `(q)_n^(k + 1)` divides `(q)_N` in `ℤ[q]`, where `N = n (n + 1)^(k + 1)`:
the factor `1 - q^(i + 1)` of the `(t + 1)`-st copy of `(q)_n` divides the factor
`1 - q^((i + 1)(n + 1)^(t + 1))` of `(q)_N`, and these exponents are distinct and at most `N`.
See more: habiro-unified-wrt, §12.3.1, unnumbered (eq. 12.2-12.3), p. 41.
Catalogue: qt-con-the-derivation-d-dq-and-higher-derivations-on-q. -/
theorem qPochhammer_pow_dvd (k n : ℕ) :
    qPochhammer ℤ n ^ (k + 1) ∣ qPochhammer ℤ (n * (n + 1) ^ (k + 1)) := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : ℕ × ℕ → ℕ, ∀ ti, g ti + 1 = (ti.2 + 1) * (n + 1) ^ (ti.1 + 1) :=
    ⟨fun ti => (ti.2 + 1) * (n + 1) ^ (ti.1 + 1) - 1, fun ti =>
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (by positivity))⟩
  have key : ∀ a b j j', j < n → a < b →
      (j + 1) * (n + 1) ^ (a + 1) < (j' + 1) * (n + 1) ^ (b + 1) :=
    fun a b j j' hj hab => by
    have h1 : (j + 1) * (n + 1) ^ (a + 1) < (n + 1) * (n + 1) ^ (a + 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    have h2 : (n + 1) * (n + 1) ^ (a + 1) ≤ (n + 1) ^ (b + 1) := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
    exact lt_of_lt_of_le h1 (h2.trans (Nat.le_mul_of_pos_left _ (by omega)))
  set s := Finset.range (k + 1) ×ˢ Finset.range n with hs
  have hinj : Set.InjOn g s := by
    rintro ⟨t, i⟩ hti ⟨t', i'⟩ hti' h
    simp only [hs, Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]
      at hti hti'
    have h' : (i + 1) * (n + 1) ^ (t + 1) = (i' + 1) * (n + 1) ^ (t' + 1) :=
      (hg (t, i)).symm.trans ((congrArg (· + 1) h).trans (hg (t', i')))
    rcases lt_trichotomy t t' with htt | rfl | htt
    · exact absurd h' (key t t' i i' hti.2 htt).ne
    · have := Nat.eq_of_mul_eq_mul_right (by positivity) h'
      simp only [Prod.mk.injEq, true_and]; omega
    · exact absurd h' (key t' t i' i hti'.2 htt).ne'
  have e1 : qPochhammer ℤ n ^ (k + 1) = ∏ ti ∈ s, (1 - X ^ (ti.2 + 1) : ℤ[X]) := by
    simp only [hs, Finset.prod_product, qPochhammer, Finset.prod_const, Finset.card_range]
  have e2 :
      ∏ ti ∈ s, (1 - X ^ (ti.2 + 1) : ℤ[X]) ∣ ∏ ti ∈ s, (1 - X ^ (g ti + 1) : ℤ[X]) :=
    Finset.prod_dvd_prod_of_dvd _ _ fun ti _ => by
      rw [hg, pow_mul]; exact one_sub_dvd_one_sub_pow _ _
  have e3 :
      ∏ ti ∈ s, (1 - X ^ (g ti + 1) : ℤ[X]) = ∏ j ∈ s.image g, (1 - X ^ (j + 1) : ℤ[X]) :=
    (Finset.prod_image (f := fun j => (1 - X ^ (j + 1) : ℤ[X])) hinj).symm
  have e4 : s.image g ⊆ Finset.range (n * (n + 1) ^ (k + 1)) := fun j hj => by
    obtain ⟨⟨t, i⟩, hti, rfl⟩ := Finset.mem_image.1 hj
    simp only [hs, Finset.mem_product, Finset.mem_range] at hti
    have h1 : g (t, i) + 1 = (i + 1) * (n + 1) ^ (t + 1) := hg (t, i)
    have h2 : (i + 1) * (n + 1) ^ (t + 1) ≤ n * (n + 1) ^ (k + 1) :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Finset.mem_range]; omega
  rw [e1]
  exact e2.trans
    (e3 ▸ Finset.prod_dvd_prod_of_subset _ _ (fun j => (1 - X ^ (j + 1) : ℤ[X])) e4)

/-- For every ideal `I` of `ℤ[q]` and every `j`, the `j`-th Hasse derivative `(1/j!)(d/dq)^j` of
`ℤ[q]` maps `I^(j + 1)` into `I`.
See more: habiro-unified-wrt, §12.3.1, unnumbered (eq. 12.2-12.3), p. 41.
Catalogue: qt-con-the-derivation-d-dq-and-higher-derivations-on-q. -/
theorem hasseDeriv_mem_of_mem_pow (I : Ideal ℤ[X]) (j : ℕ) :
    ∀ y ∈ I ^ (j + 1), Polynomial.hasseDeriv j y ∈ I := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro x hx
    rw [pow_succ'] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun y z hy hz => ?_)
    · rw [hasseDeriv_mul]
      refine Ideal.sum_mem _ fun ij hij => ?_
      rw [Finset.mem_antidiagonal] at hij
      rcases Nat.eq_zero_or_pos ij.1 with h | h
      · rw [h, hasseDeriv_zero']; exact Ideal.mul_mem_right _ _ ha
      · exact Ideal.mul_mem_left _ _
          (ih ij.2 (by omega) b (Ideal.pow_le_pow_right (by omega) hb))
    · rw [map_add]; exact add_mem hy hz

/-- For `f ∈ (q)_N ℤ[q]` with `N = n (n + 1)^(k + 1)`, the `k`-th Hasse derivative
`(1/k!)(d/dq)^k f` of `f` lies in `(q)_n ℤ[q]`: the depth at which `hasseDeriv k` is read modulo
`(q)_n` is enough.
See more: habiro-unified-wrt, §12.3.1, unnumbered (eq. 12.2-12.3), p. 41.
Catalogue: qt-con-the-derivation-d-dq-and-higher-derivations-on-q. -/
theorem hasseDeriv_mem_span_qPochhammer (k n : ℕ) {f : ℤ[X]}
    (hf : f ∈ Ideal.span {qPochhammer ℤ (n * (n + 1) ^ (k + 1))}) :
    Polynomial.hasseDeriv k f ∈ Ideal.span {qPochhammer ℤ n} := by
  refine hasseDeriv_mem_of_mem_pow _ k f ?_
  rw [Ideal.span_singleton_pow]
  exact Ideal.span_singleton_le_span_singleton.2 (qPochhammer_pow_dvd k n) hf

/-- For `f ∈ (q)_N ℤ[q]` with `N = n (n + 1)^(k + 1)`, the `k`-th derivative `(d/dq)^k f` of `f`
lies in `(q)_n ℤ[q]`; it is `k!` times the `k`-th Hasse derivative.
See more: habiro-unified-wrt, §12.3.1, unnumbered (eq. 12.2-12.3), p. 41.
Catalogue: qt-con-the-derivation-d-dq-and-higher-derivations-on-q. -/
theorem iterate_derivative_mem_span_qPochhammer (k n : ℕ) {f : ℤ[X]}
    (hf : f ∈ Ideal.span {qPochhammer ℤ (n * (n + 1) ^ (k + 1))}) :
    (⇑Polynomial.derivative)^[k] f ∈ Ideal.span {qPochhammer ℤ n} := by
  rw [← Polynomial.factorial_smul_hasseDeriv, LinearMap.smul_apply]
  exact nsmul_mem (hasseDeriv_mem_span_qPochhammer k n hf) _

/-- The printed estimate (12.2): `d/dq (q)_{2n} ∈ (q)_n ℤ[q]`. Write `(q)_{2n} = (q)_n P` with
`P = (1 - q^(n + 1))⋯(1 - q^(2n))`; each factor `1 - q^(i + 1)`, `i < n`, of `(q)_n` divides
the factor of `P` whose exponent is the least multiple of `i + 1` above `n`.
See more: habiro-unified-wrt, §12.3.1, unnumbered (eq. 12.2-12.3), p. 41.
Catalogue: qt-con-the-derivation-d-dq-and-higher-derivations-on-q. -/
theorem derivative_qPochhammer_two_mul_mem (n : ℕ) :
    Polynomial.derivative (qPochhammer ℤ (2 * n)) ∈ Ideal.span {qPochhammer ℤ n} := by
  classical
  set P := ∏ x ∈ Finset.range n, (1 - X ^ (n + x + 1) : ℤ[X]) with hPdef
  have hP : ∀ i ∈ Finset.range n, (1 - X ^ (i + 1) : ℤ[X]) ∣ P := by
    intro i hi
    rw [Finset.mem_range] at hi
    have h1 := Nat.div_add_mod n (i + 1)
    have h2 : n % (i + 1) < i + 1 := Nat.mod_lt n (by omega)
    have h3 : (i + 1) * (n / (i + 1) + 1) = (i + 1) * (n / (i + 1)) + (i + 1) := Nat.mul_succ _ _
    have hx : (i + 1) * (n / (i + 1) + 1) - n - 1 < n := by omega
    have he : n + ((i + 1) * (n / (i + 1) + 1) - n - 1) + 1 = (i + 1) * (n / (i + 1) + 1) := by
      omega
    refine Dvd.dvd.trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hx))
    rw [he, pow_mul]
    exact one_sub_dvd_one_sub_pow _ _
  have hsplit : qPochhammer ℤ (2 * n) = qPochhammer ℤ n * P := by
    rw [two_mul, qPochhammer, qPochhammer, Finset.prod_range_add]
  rw [hsplit, derivative_mul]
  refine add_mem ?_ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [Ideal.mem_span_singleton, qPochhammer, derivative_prod_finset, Finset.sum_mul]
  refine Finset.dvd_sum fun i hi => ?_
  rw [← Finset.mul_prod_erase _ _ hi, mul_right_comm, mul_comm (1 - X ^ (i + 1) : ℤ[X])]
  exact Dvd.dvd.mul_right (mul_dvd_mul_left _ (hP i hi)) _

/-- The printed estimate (12.2) in its ideal form: `d/dq` maps `(q)_{2n} ℤ[q]` into `(q)_n ℤ[q]`.
See more: habiro-unified-wrt, §12.3.1, unnumbered (eq. 12.2-12.3), p. 41.
Catalogue: qt-con-the-derivation-d-dq-and-higher-derivations-on-q. -/
theorem derivative_mem_span_qPochhammer_of_mem_two_mul (n : ℕ) {f : ℤ[X]}
    (hf : f ∈ Ideal.span {qPochhammer ℤ (2 * n)}) :
    Polynomial.derivative f ∈ Ideal.span {qPochhammer ℤ n} := by
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 hf
  have hdvd : qPochhammer ℤ n ∣ qPochhammer ℤ (2 * n) := by
    rw [two_mul, qPochhammer, qPochhammer, Finset.prod_range_add]
    exact dvd_mul_right _ _
  rw [derivative_mul]
  exact add_mem (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton.2 hdvd))
    (Ideal.mul_mem_left _ _ (derivative_qPochhammer_two_mul_mem n))

end HabiroRing.FurtherChecks
