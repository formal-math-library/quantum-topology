/-
Continuous rational functions on an affine variety are integral.
-/
import Canon.Lemmas.FurtherTheory.Grassmannian.ZariskiDensity

/-!
# Continuous rational functions are integral

## Main results

* `Supplements.exists_monic_of_continuousOn`: on an irreducible affine variety a quotient of two
  polynomials that is continuous where the polynomial `s` is not zero becomes integral over the
  polynomials when it is multiplied by a power of `s`.
-/

open MvPolynomial Set Topology

namespace Supplements

variable {σ : Type*} {P : Ideal (MvPolynomial σ ℂ)}

/-- A function on an irreducible variety is zero at a point where it is continuous if it is zero
where a polynomial that is not in the ideal of the variety does not vanish. -/
theorem eq_zero_of_forall_ne_zero [Finite σ] [P.IsPrime] {Q : MvPolynomial σ ℂ} (hQ : Q ∉ P)
    {b : (σ → ℂ) → ℂ} {x : σ → ℂ} (hx : ∀ p ∈ P, eval x p = 0)
    (hb : ContinuousWithinAt b {x | (∀ p ∈ P, eval x p = 0) ∧ eval x Q ≠ 0} x)
    (h : ∀ x, (∀ p ∈ P, eval x p = 0) → eval x Q ≠ 0 → b x = 0) : b x = 0 := by
  have := mem_closure_iff_nhdsWithin_neBot.1 (FurtherTheory.mem_closure_of_isPrime hQ hx)
  refine tendsto_nhds_unique hb (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy using (h y hy.1 hy.2).symm

/-- The inverse of a function does not tend to zero where the function is continuous. -/
theorem apply_none_ne_zero {b : (σ → ℂ) → ℂ} {s : MvPolynomial σ ℂ}
    (hb : ContinuousOn b {x | (∀ p ∈ P, eval x p = 0) ∧ eval x s ≠ 0}) {D : Set (Option σ → ℂ)}
    (hD : ∀ w ∈ D, ((∀ p ∈ P, eval (w ∘ some) p = 0) ∧ eval (w ∘ some) s ≠ 0) ∧
      b (w ∘ some) * w none = 1) {w : Option σ → ℂ} (hw : w ∈ closure D)
    (hs : eval (w ∘ some) s ≠ 0) : w none ≠ 0 := by
  have hc : Continuous fun w : Option σ → ℂ => w ∘ some := by fun_prop
  have hP : ∀ p ∈ P, eval (w ∘ some) p = 0 := fun p hp => by
    have hc : IsClosed {w : Option σ → ℂ | eval (w ∘ some) p = 0} :=
      isClosed_eq ((MvPolynomial.continuous_eval p).comp hc) continuous_const
    exact hc.closure_subset_iff.2 (fun y hy => (hD y hy).1.1 p hp) hw
  have hc : ContinuousWithinAt (fun w : Option σ → ℂ => b (w ∘ some) * w none) D w :=
    ((hb _ ⟨hP, hs⟩).comp (f := fun w : Option σ → ℂ => w ∘ some) hc.continuousWithinAt
      fun y hy => (hD y hy).1).mul (continuous_apply none).continuousWithinAt
  have := mem_closure_iff_nhdsWithin_neBot.1 hw
  have h1 : b (w ∘ some) * w none = 1 := tendsto_nhds_unique hc
    (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with y hy using (hD y hy).2.symm))
  exact right_ne_zero_of_mul (h1.trans_ne one_ne_zero)

/-- The inverse of a quotient of two polynomials that is continuous where `s` is not zero satisfies
an equation. -/
theorem exists_polynomial_inv [Finite σ] {b : (σ → ℂ) → ℂ} {s : MvPolynomial σ ℂ}
    (hb : ContinuousOn b {x | (∀ p ∈ P, eval x p = 0) ∧ eval x s ≠ 0}) {N Q : MvPolynomial σ ℂ}
    (h : ∀ x, (∀ p ∈ P, eval x p = 0) → eval x s ≠ 0 → eval x Q * b x = eval x N) :
    ∃ (e : ℕ) (g : Polynomial (MvPolynomial σ ℂ)), ∀ x, (∀ p ∈ P, eval x p = 0) →
      eval x (s * (N * Q)) ≠ 0 → (g.map (eval x)).eval (b x)⁻¹ = eval x s ^ e * b x := by
  -- the graph of `1 / b`
  let I : Set (MvPolynomial (Option σ) ℂ) :=
    insert (rename some N * X none - rename some Q) (rename some '' P)
  let D : Set (Option σ → ℂ) :=
    {w | (∀ q ∈ I, eval w q = 0) ∧ ∃ q ∈ ({rename some (s * (N * Q))} : Set _), eval w q ≠ 0}
  have hD {w : Option σ → ℂ} : w ∈ D ↔ (∀ p ∈ P, eval (w ∘ some) p = 0) ∧
      eval (w ∘ some) N * w none = eval (w ∘ some) Q ∧ eval (w ∘ some) (s * (N * Q)) ≠ 0 := by
    simp only [D, I, mem_ofPred_eq, forall_mem_insert, forall_mem_image, mem_singleton_iff,
      exists_eq_left, eval_rename, map_sub, map_mul, eval_X, sub_eq_zero, SetLike.mem_coe]
    tauto
  have hsD {w : Option σ → ℂ} (hw : w ∈ D) : eval (w ∘ some) s ≠ 0 :=
    left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne (hD.1 hw).2.2)
  have hbD {w : Option σ → ℂ} (hw : w ∈ D) : b (w ∘ some) * w none = 1 := by
    obtain ⟨hx, h1, h2⟩ := hD.1 hw
    rw [map_mul] at h2
    have h3 := h _ hx (left_ne_zero_of_mul h2)
    have h2 := (map_mul (eval (w ∘ some)) N Q).symm.trans_ne (right_ne_zero_of_mul h2)
    refine mul_left_cancel₀ h2 ?_
    rw [mul_one]
    linear_combination eval (w ∘ some) N * w none * h3 + eval (w ∘ some) N * h1
  let K : Ideal (MvPolynomial (Option σ) ℂ) := vanishingIdeal ℂ D
  have hK {q} : q ∈ K ↔ ∀ w ∈ D, eval w q = 0 := by
    simp only [K, mem_vanishingIdeal_iff, aeval_eq_eval]
  have hrad : rename some s ∈ (K ⊔ Ideal.span {X none}).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
    intro w hw
    rw [mem_zeroLocus_iff] at hw
    rw [aeval_eq_eval, eval_rename]
    by_contra hs
    refine apply_none_ne_zero hb (fun w hw => ⟨⟨(hD.1 hw).1, hsD hw⟩, hbD hw⟩)
      (FurtherTheory.mem_closure_of_forall_eval_eq_zero fun q hq => ?_) hs ?_
    · simpa [aeval_eq_eval] using hw q (Ideal.mem_sup_left (hK.2 fun y hy => hq y hy.1 hy.2))
    · simpa using hw _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  obtain ⟨e, he⟩ := hrad
  obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.1 he
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  refine ⟨e, optionEquivLeft ℂ σ g, fun x hx hxN => ?_⟩
  let w : Option σ → ℂ := fun o => o.elim (eval x Q / eval x N) x
  have hN0 : eval x N ≠ 0 := by
    rw [map_mul, map_mul] at hxN
    exact left_ne_zero_of_mul (right_ne_zero_of_mul hxN)
  have hw : w ∈ D := hD.2 ⟨hx, mul_div_cancel₀ _ hN0, hxN⟩
  have hb1 : b x * (eval x Q / eval x N) = 1 := hbD hw
  have h1 := congrArg (eval w) hac
  rw [map_add, hK.1 ha w hw, zero_add, map_mul, eval_X, map_pow, eval_rename,
    optionEquivLeft_elim_eval] at h1
  rw [inv_eq_of_mul_eq_one_right hb1]
  refine mul_right_cancel₀ (right_ne_zero_of_mul (hb1.trans_ne one_ne_zero)) (h1.trans ?_)
  rw [mul_assoc, hb1, mul_one]
  rfl

/-- An equation that gives a number as a polynomial in its inverse becomes monic. -/
theorem exists_monic_of_inv {A : Type*} [CommRing A] (g : Polynomial A) :
    ∃ m : Polynomial A, m.Monic ∧ ∀ (φ : A →+* ℂ) (t : ℂ), t ≠ 0 → (g.map φ).eval t⁻¹ = t →
      (m.map φ).eval t = 0 := by
  have hm : (Polynomial.X ^ (g.natDegree + 1) - g.reverse).Monic :=
    Polynomial.monic_X_pow_sub ((Polynomial.degree_le_natDegree.trans
      (Nat.cast_le.2 g.reverse_natDegree_le)).trans_lt (Nat.cast_lt.2 (Nat.lt_succ_self _)))
  refine ⟨_, hm, fun φ t ht h => ?_⟩
  let _ := invertibleOfNonzero (inv_ne_zero ht)
  have h1 := Polynomial.eval₂_reverse_mul_pow φ t⁻¹ g
  rw [invOf_eq_inv, inv_inv, ← Polynomial.eval_map φ t⁻¹, h] at h1
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero, Polynomial.eval_map, pow_succ]
  nth_rw 2 [← h1]
  rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]

/-- **Continuous rational functions are integral**: on an irreducible affine variety let a quotient
of two polynomials be continuous where the polynomial `s` is not zero.  Its product with a power of
`s` is a root of a monic polynomial with polynomial coefficients. -/
theorem exists_monic_of_continuousOn [Finite σ] [P.IsPrime] {b : (σ → ℂ) → ℂ}
    {s : MvPolynomial σ ℂ} (hs : s ∉ P)
    (hb : ContinuousOn b {x | (∀ p ∈ P, eval x p = 0) ∧ eval x s ≠ 0}) {N Q : MvPolynomial σ ℂ}
    (hQ : Q ∉ P) (h : ∀ x, (∀ p ∈ P, eval x p = 0) → eval x s ≠ 0 → eval x Q * b x = eval x N) :
    ∃ (e : ℕ) (m : Polynomial (MvPolynomial σ ℂ)), m.Monic ∧
      ∀ x, (∀ p ∈ P, eval x p = 0) → eval x s ≠ 0 →
        (m.map (eval x)).eval (eval x s ^ e * b x) = 0 := by
  by_cases hN : N ∈ P
  · refine ⟨0, .X, Polynomial.monic_X, fun x hx hxs => ?_⟩
    rw [Polynomial.map_X, Polynomial.eval_X, pow_zero, one_mul]
    have hsQ : s * Q ∉ P := fun h0 => (Ideal.IsPrime.mem_or_mem ‹_› h0).elim hs hQ
    refine eq_zero_of_forall_ne_zero hsQ hx ((hb x ⟨hx, hxs⟩).mono fun y hy => ⟨hy.1, ?_⟩)
      fun y hy hyQ => ?_
    · exact left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne hy.2)
    · rw [map_mul] at hyQ
      exact (mul_eq_zero.1 ((h y hy (left_ne_zero_of_mul hyQ)).trans (hy N hN))).resolve_left
        (right_ne_zero_of_mul hyQ)
  have hNQ : s * (N * Q) ∉ P := fun h0 => (Ideal.IsPrime.mem_or_mem ‹_› h0).elim hs fun h0 =>
    (Ideal.IsPrime.mem_or_mem ‹_› h0).elim hN hQ
  obtain ⟨e, g, hg⟩ := exists_polynomial_inv hb h
  obtain ⟨m, hm, hmg⟩ := exists_monic_of_inv (g.comp (.C (s ^ e) * .X))
  have hsy {y : σ → ℂ} (hy : eval y (s * (N * Q)) ≠ 0) : eval y s ≠ 0 :=
    left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne hy)
  refine ⟨e, m, hm, fun x hx hxs => eq_zero_of_forall_ne_zero (P := P) hNQ hx
    (b := fun x => (m.map (eval x)).eval (eval x s ^ e * b x)) ?_ fun y hy hyQ => ?_⟩
  · have hb' : ContinuousWithinAt b {x | (∀ p ∈ P, eval x p = 0) ∧ eval x (s * (N * Q)) ≠ 0} x :=
      (hb x ⟨hx, hxs⟩).mono fun y hy => ⟨hy.1, hsy hy.2⟩
    have hc (p : MvPolynomial σ ℂ) : ContinuousWithinAt (fun x => eval x p)
        {x | (∀ p ∈ P, eval x p = 0) ∧ eval x (s * (N * Q)) ≠ 0} x :=
      (MvPolynomial.continuous_eval p).continuousWithinAt
    simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
    exact tendsto_finsetSum _ fun i _ => (hc _).mul ((((hc s).pow e).mul hb').pow _)
  · have hbi : eval y s ^ e * b y ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ (hsy hyQ)) fun h0 => hyQ ?_
      rw [map_mul, map_mul, ← h y hy (hsy hyQ), h0, mul_zero, zero_mul, mul_zero]
    refine hmg _ _ hbi ?_
    rw [Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, map_pow, mul_inv,
      mul_inv_cancel_left₀ (pow_ne_zero _ (hsy hyQ)), hg y hy hyQ]

end Supplements
