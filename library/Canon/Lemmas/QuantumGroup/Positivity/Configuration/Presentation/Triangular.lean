/-
Normal forms for triangular monic relations.
-/
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Real.Basic

/-!
# Normal forms for triangular monic relations

Give every variable `i` a rank `ρ i` and a bound `m i`, and let an ideal reduce `X i ^ m i` to
monomials of the same degree in which `i` has a smaller exponent and the other variables have
smaller rank.  Rewriting lowers the weight `∑ d i * ρ i` of a monomial, so the standard monomials,
those with every exponent below the bound, span the quotient, degree by degree, and a monomial of
the top standard degree that is not standard and has weight at most that of the top standard
monomial is in the ideal.

* `HodgeRiemann.Triangular.monomial_mem_standard_sup`: the reduction.
* `HodgeRiemann.Triangular.finite_and_finrank_quotient_le`: the rank of the quotient.
* `HodgeRiemann.Triangular.monomial_mem_of_weight_le`: monomials of top degree in the ideal.
-/

open Finset MvPolynomial

namespace HodgeRiemann.Triangular

variable {σ R : Type*} [Fintype σ] [CommRing R]

/-- The weight of an exponent. -/
def weight (ρ : σ → ℕ) (d : σ →₀ ℕ) : ℕ := ∑ i, d i * ρ i

omit [CommRing R] in
theorem weight_add (ρ : σ → ℕ) (d e : σ →₀ ℕ) : weight ρ (d + e) = weight ρ d + weight ρ e := by
  simp [weight, add_mul, sum_add_distrib]

/-- The exponents that `X i ^ m` may be reduced to. -/
def IsLower (ρ : σ → ℕ) (i : σ) (m : ℕ) (e : σ →₀ ℕ) : Prop :=
  e.degree = m ∧ e i < m ∧ ∀ j, e j ≠ 0 → j = i ∨ ρ j < ρ i

theorem IsLower.weight_lt [DecidableEq σ] {ρ : σ → ℕ} {i : σ} {m : ℕ} {e : σ →₀ ℕ}
    (h : IsLower ρ i m e) : weight ρ e < weight ρ (Finsupp.single i m) := by
  have hm : weight ρ (Finsupp.single i m) = ∑ j, e j * ρ i := by
    rw [← sum_mul, ← Finsupp.degree_eq_sum, h.1, weight, sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [hm]
  obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ e j ≠ 0 := by
    by_contra hc
    push Not at hc
    have h1 := h.1
    rw [Finsupp.degree_eq_sum, sum_eq_single i (fun j _ hj => hc j hj)
      (by simp)] at h1
    exact h.2.1.ne h1
  refine sum_lt_sum (fun j _ => ?_) ⟨j, mem_univ j, ?_⟩
  · rcases Nat.eq_zero_or_pos (e j) with h0 | h0
    · simp [h0]
    · rcases h.2.2 j h0.ne' with rfl | hlt
      · exact le_rfl
      · exact Nat.mul_le_mul_left _ hlt.le
  · rcases h.2.2 j hj with rfl | hlt
    · exact absurd rfl hji
    · exact Nat.mul_lt_mul_of_pos_left hlt (Nat.pos_of_ne_zero hj)

variable (ρ m : σ → ℕ) {I : Ideal (MvPolynomial σ R)}
  (hI : ∀ i, X i ^ m i ∈ Submodule.span R ((fun e => monomial e (1 : R)) ''
    {e | IsLower ρ i (m i) e})
    ⊔ I.restrictScalars R)

include hI

/-- A monomial is a combination of standard monomials of its degree and no higher weight, modulo
the ideal; a monomial that is not standard only needs those of lower weight. -/
theorem monomial_mem_standard_sup (d : σ →₀ ℕ) :
    monomial d (1 : R) ∈ Submodule.span R ((fun e => monomial e (1 : R)) '' {e | (∀ i, e i < m i) ∧
      e.degree = d.degree ∧ (e = d ∨ weight ρ e < weight ρ d)}) ⊔ I.restrictScalars R := by
  classical
  suffices h : ∀ n, ∀ d : σ →₀ ℕ, weight ρ d = n →
      monomial d (1 : R) ∈ Submodule.span R ((fun e => monomial e (1 : R)) ''
        {e | (∀ i, e i < m i) ∧
        e.degree = d.degree ∧ (e = d ∨ weight ρ e < weight ρ d)}) ⊔ I.restrictScalars R from
    h _ d rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro d hd
    by_cases hstd : ∀ i, d i < m i
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨d, ⟨hstd, rfl, Or.inl rfl⟩, rfl⟩)
    push Not at hstd
    obtain ⟨i, hi⟩ := hstd
    have hsplit : d - Finsupp.single i (m i) + Finsupp.single i (m i) = d := by
      refine tsub_add_cancel_of_le fun j => ?_
      rcases eq_or_ne j i with rfl | hj <;> simp_all
    have hmul : monomial d (1 : R) = monomial (d - Finsupp.single i (m i)) 1 * X i ^ m i := by
      rw [X_pow_eq_monomial, monomial_mul, one_mul, hsplit]
    set d' := d - Finsupp.single i (m i)
    rw [hmul]
    set T := Submodule.span R ((fun e => monomial e (1 : R)) '' {e | (∀ i, e i < m i) ∧
      e.degree = d.degree ∧ (e = d ∨ weight ρ e < weight ρ d)}) ⊔ I.restrictScalars R
    suffices Submodule.span R ((fun e => monomial e (1 : R)) '' {e | IsLower ρ i (m i) e}) ⊔
        I.restrictScalars R ≤ T.comap (LinearMap.mulLeft R (monomial d' 1)) from this (hI i)
    refine sup_le (Submodule.span_le.2 ?_) fun f hf =>
      Submodule.mem_sup_right (I.mul_mem_left _ hf)
    rintro _ ⟨e, he, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, monomial_mul, one_mul]
    have hw : weight ρ (d' + e) < weight ρ d := by
      have h := IsLower.weight_lt he
      rw [← hsplit, weight_add, weight_add]
      omega
    have hdeg : (d' + e).degree = d.degree := by
      conv_rhs => rw [← hsplit]
      rw [map_add, map_add, he.1, Finsupp.degree_single]
    refine (sup_le (Submodule.span_mono ?_ |>.trans le_sup_left) le_sup_right :
      _ ≤ T) (ih _ (hd ▸ hw) (d' + e) rfl)
    refine Set.image_mono fun e' h' => ⟨h'.1, h'.2.1.trans hdeg, Or.inr ?_⟩
    rcases h'.2.2 with rfl | h''
    · exact hw
    · exact h''.trans hw

/-- The standard monomials span the quotient. -/
theorem finite_and_finrank_quotient_le [StrongRankCondition R] :
    Module.Finite R (MvPolynomial σ R ⧸ I.restrictScalars R) ∧
      Module.finrank R (MvPolynomial σ R ⧸ I.restrictScalars R) ≤ ∏ i, m i := by
  classical
  let b : (∀ i, Fin (m i)) → MvPolynomial σ R ⧸ I.restrictScalars R := fun k =>
    Submodule.Quotient.mk (monomial (Finsupp.equivFunOnFinite.symm fun i => (k i : ℕ)) 1)
  have htop : ⊤ ≤ Submodule.span R (Set.range b) := by
    intro x _
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    suffices f ∈ (Submodule.span R (Set.range b)).comap (I.restrictScalars R).mkQ from this
    rw [f.as_sum]
    refine Submodule.sum_mem _ fun d _ => ?_
    rw [← mul_one (coeff d f), ← smul_eq_mul, ← smul_monomial]
    refine Submodule.smul_mem _ _ ?_
    refine (sup_le ?_ ?_ : _ ≤ (Submodule.span R (Set.range b)).comap (I.restrictScalars R).mkQ)
      (monomial_mem_standard_sup ρ m hI d)
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨e, he, rfl⟩
      refine Submodule.subset_span ⟨fun i => ⟨e i, he.1 i⟩, ?_⟩
      simp [b]
    · intro g hg
      rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hg]
      exact zero_mem _
  have hfin : Module.Finite R (MvPolynomial σ R ⧸ I.restrictScalars R) :=
    ⟨Submodule.fg_def.2 ⟨Set.range b, Set.finite_range b, top_le_iff.1 htop⟩⟩
  refine ⟨hfin, ?_⟩
  rw [← finrank_top, ← top_le_iff.1 htop]
  exact (finrank_range_le_card b).trans_eq (by simp [Fintype.card_pi])

/-- A monomial of the top standard degree that is not standard and has at most the weight of
the top standard monomial is in the ideal. -/
theorem monomial_mem_of_weight_le {top d : σ →₀ ℕ} (htop : ∀ i, top i + 1 = m i)
    (hdeg : d.degree = top.degree) (hw : weight ρ d ≤ weight ρ top) (hne : d ≠ top) :
    monomial d (1 : R) ∈ I := by
  refine (sup_le ?_ le_rfl : _ ≤ I.restrictScalars R) (monomial_mem_standard_sup ρ m hI d)
  refine Submodule.span_le.2 ?_
  rintro _ ⟨e, ⟨he, hedeg, hew⟩, rfl⟩
  have hle : ∀ i ∈ (univ : Finset σ), e i ≤ top i := fun i _ => by
    have := he i
    have := htop i
    omega
  have he' : e = top := by
    rw [hdeg, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum] at hedeg
    exact Finsupp.ext fun i => (sum_eq_sum_iff_of_le hle).1 hedeg i (mem_univ i)
  subst he'
  rcases hew with h | h
  · exact absurd h.symm hne
  · omega

end HodgeRiemann.Triangular
