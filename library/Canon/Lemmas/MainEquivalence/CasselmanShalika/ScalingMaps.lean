import Canon.Lemmas.MainEquivalence.CasselmanShalika.TriangularMaps

/-!
# Polynomial maps with positive weights

Let the variables have positive weights.  A polynomial map of an affine space over an infinite field
that commutes with the scaling of the variables, and is the identity on the coordinate axes, is an
isomorphism: a monomial of another variable in the value of a variable has variables of smaller
weight only.

## Main results

* `MvPolynomial.bijective_of_scaling`: this statement.
-/

open MvPolynomial

namespace MvPolynomial

variable {k σ : Type*} [Field k]

/-- Scaling of the variables scales the coefficients. -/
theorem coeff_bind₁_mul_X (u : σ → k) (f : MvPolynomial σ k) (d : σ →₀ ℕ) :
    coeff d (bind₁ (fun b => C (u b) * X b) f) = (d.prod fun b e => u b ^ e) * coeff d f := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial e c =>
    have h : (e.prod fun b n => (C (u b) * X b) ^ n : MvPolynomial σ k) =
        monomial e (e.prod fun b n => u b ^ n) := by
      rw [monomial_eq, map_finsuppProd, Finsupp.prod, Finsupp.prod, Finsupp.prod,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun b _ => by rw [mul_pow, map_pow]
    rw [bind₁_monomial]
    change coeff d (C c * (e.prod fun b n => (C (u b) * X b) ^ n)) = _
    rw [h, C_mul_monomial, coeff_monomial, coeff_monomial]
    split_ifs with he
    · rw [he, mul_comm]
    · rw [mul_zero]
  | add p q hp hq => rw [map_add, coeff_add, hp, hq, coeff_add, mul_add]

variable [Infinite k]

/-- Over an infinite field powers with the same values have the same exponent. -/
theorem eq_of_forall_pow_eq {m n : ℕ} (h : ∀ s : k, s ≠ 0 → s ^ m = s ^ n) : m = n := by
  have h1 : (Polynomial.X ^ (m + 1) : Polynomial k) = Polynomial.X ^ (n + 1) := by
    refine Polynomial.funext fun s => ?_
    by_cases hs : s = 0
    · simp [hs]
    · simp [pow_succ, h s hs]
  have h2 := congrArg Polynomial.natDegree h1
  simpa using h2

/-- Polynomials that agree on a coordinate axis have the same coefficients there. -/
theorem coeff_single_eq_of_forall_eval [DecidableEq σ] {f g : MvPolynomial σ k} {b : σ}
    (h : ∀ x : k, eval (Pi.single b x) f = eval (Pi.single b x) g) (n : ℕ) :
    coeff (Finsupp.single b n) f = coeff (Finsupp.single b n) g := by
  have h1 : bind₁ (fun a => C ((Pi.single b 1 : σ → k) a) * X a) f =
      bind₁ (fun a => C ((Pi.single b 1 : σ → k) a) * X a) g := MvPolynomial.funext fun x => by
    have e (f : MvPolynomial σ k) :
        eval x (bind₁ (fun a => C ((Pi.single b 1 : σ → k) a) * X a) f) =
          eval (Pi.single b (x b)) f := by
      rw [← coe_aeval_eq_eval, RingHom.coe_coe, aeval_bind₁, aeval_eq_eval]
      refine congrArg (fun v => eval v f) (_root_.funext fun a => ?_)
      by_cases ha : a = b
      · subst ha; simp
      · simp [Pi.single_eq_of_ne ha]
    rw [e, e, h]
  have h2 := congrArg (coeff (Finsupp.single b n)) h1
  simpa [coeff_bind₁_mul_X, Finsupp.prod_single_index] using h2

/-- A polynomial that scales has only monomials of its weight. -/
theorem weight_eq_of_forall_eval {w : σ → ℕ} {n : ℕ} {f : MvPolynomial σ k}
    (h : ∀ s : k, s ≠ 0 → ∀ c, eval (fun b => s ^ w b * c b) f = s ^ n * eval c f) {d : σ →₀ ℕ}
    (hd : coeff d f ≠ 0) : (d.sum fun b e => w b * e) = n := by
  refine eq_of_forall_pow_eq (k := k) fun s hs => ?_
  have h1 : bind₁ (fun b => C (s ^ w b) * X b) f = C (s ^ n) * f := MvPolynomial.funext fun c => by
    rw [eval_mul, eval_C, ← h s hs, ← coe_aeval_eq_eval, RingHom.coe_coe, aeval_bind₁]
    simp [aeval_eq_eval]
  have h2 := congrArg (coeff d) h1
  rw [coeff_bind₁_mul_X, coeff_C_mul] at h2
  rw [← mul_right_cancel₀ hd h2, Finsupp.sum, Finsupp.prod, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun b _ => pow_mul s _ _

/-- **A polynomial map with positive weights** that is the identity on the coordinate axes is an
isomorphism. -/
theorem bijective_of_scaling [Finite σ] {w : σ → ℕ} (hw : ∀ a, 0 < w a)
    {Θ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k}
    (hs : ∀ a, ∀ s : k, s ≠ 0 → ∀ c,
      eval (fun b => s ^ w b * c b) (Θ (X a)) = s ^ w a * eval c (Θ (X a)))
    (hl : ∀ a b, coeff (Finsupp.single b 1) (Θ (X a)) =
      coeff (Finsupp.single b 1) (X a : MvPolynomial σ k)) :
    Function.Bijective Θ := by
  classical
  suffices hX : ∀ (n : ℕ) (a : σ), w a ≤ n → X a ∈ Θ.range by
    have hs : Function.Surjective Θ := by
      rw [← AlgHom.range_eq_top, eq_top_iff, ← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      exact hX _ a le_rfl
    exact ⟨FDComod.injective_of_surjective_endomorphism Θ.toRingHom hs, hs⟩
  intro n
  induction n with
  | zero => exact fun a ha => absurd (hw a) (by omega)
  | succ n ih =>
    intro a ha
    have e : X a = Θ (X a) - ∑ d ∈ (Θ (X a)).support.erase (Finsupp.single a 1),
        monomial d (coeff d (Θ (X a))) := by
      have h1 : (X a : MvPolynomial σ k) =
          monomial (Finsupp.single a 1) (coeff (Finsupp.single a 1) (Θ (X a))) := by
        rw [hl]
        simp [X]
      have h2 : Finsupp.single a 1 ∈ (Θ (X a)).support := by
        rw [mem_support_iff, hl]
        simp
      conv_lhs => rw [h1]
      rw [eq_sub_iff_add_eq, add_comm]
      exact (Finset.sum_erase_add _ _ h2).trans (Θ (X a)).as_sum.symm
    rw [e]
    refine sub_mem ⟨_, rfl⟩ (sum_mem fun d hd => ?_)
    obtain ⟨hda, hd⟩ := Finset.mem_erase.1 hd
    have hwd := weight_eq_of_forall_eval (hs a) (mem_support_iff.1 hd)
    rw [monomial_eq]
    refine mul_mem (algebraMap_mem _ _) (prod_mem fun b hb => pow_mem (ih b ?_) _)
    have hb' : 0 < d b := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hb)
    have hle : w b * d b ≤ w a := hwd ▸ Finset.single_le_sum (f := fun b => w b * d b)
      (fun _ _ => Nat.zero_le _) hb
    by_contra hn
    have hwb : w b = w a := by nlinarith
    have hd1 : d b = 1 := by
      have := hw b
      nlinarith
    have hdb : d = Finsupp.single b 1 := by
      ext c
      by_cases hc : c = b
      · rw [hc, hd1, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne hc]
        by_contra h0
        have hcs : c ∈ d.support := Finsupp.mem_support_iff.2 h0
        have h3 : w b * d b + w c * d c ≤ w a := by
          rw [← hwd, Finsupp.sum, ← Finset.add_sum_erase _ _ hb]
          exact Nat.add_le_add_left (Finset.single_le_sum (f := fun b => w b * d b)
            (fun _ _ => Nat.zero_le _) (Finset.mem_erase.2 ⟨hc, hcs⟩)) _
        rw [hd1, mul_one, hwb] at h3
        have := Nat.mul_pos (hw c) (Nat.pos_of_ne_zero h0)
        omega
    refine hda ?_
    have h4 := mem_support_iff.1 hd
    rw [hdb, hl, coeff_X] at h4
    rw [hdb]
    by_contra h5
    exact h4 (if_neg fun h6 => h5 h6.symm)

end MvPolynomial
