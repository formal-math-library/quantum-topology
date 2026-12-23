/-
Struts of the new colour pushed through a diagram.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.Beads.Strut
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Module.End
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Conjugation by struts of the new colour

With a number `P z` for every strand, the alternating powers over factorials of the commutator
with `∑ z, P z • X_z`, `X_z` the strut from `z` to the new colour, give the terms of the series
of the diagram in which every leg on `z` is marked `exp (P z x)`.

## Main definitions

* `SkeinStructure.LoopExpansion.Beads.colourAd k κ P`: the commutator.
* `SkeinStructure.LoopExpansion.Beads.colourLift k κ P N`: `(-1) ^ N / N!` times its `N`-th power.

## Main results

* `SkeinStructure.LoopExpansion.Beads.colourLift_term`: its value on the terms of a series.
* `SkeinStructure.LoopExpansion.Beads.colourLift_term_zero`: marks `exp (P z x)` on the legs.
-/

noncomputable section

open Jacobi Finset
open scoped Nat

namespace SkeinStructure.LoopExpansion.Beads

variable {k : Type*} [Field k] [CharZero k] {S : Type} {κ : S → SiteKind}

omit [CharZero k] in
/-- A product of monomials is a monomial. -/
theorem prod_monomial {σ α : Type*} (t : Finset α) (f : α → σ →₀ ℕ) (a : α → k) :
    ∏ i ∈ t, MvPolynomial.monomial (f i) (a i) =
      MvPolynomial.monomial (∑ i ∈ t, f i) (∏ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, Finset.prod_empty]; rfl
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi, ih,
      MvPolynomial.monomial_mul]

section

variable (D : TangleDiagram S) (n : HalfEdge D.V D.L → ℕ)

/-- The numbers of new vertices at the legs. -/
abbrev atLegs (m : D.L → ℕ) : HalfEdge D.V D.L → ℕ := Sum.elim (fun _ => 0) m

/-- A polynomial in the legs as a combination of the terms with new vertices at the legs. -/
def legTerms : MvPolynomial D.L k →ₗ[k] TangleSpace k (withColour κ) :=
  (MvPolynomial.basisMonomials D.L k).constr k fun m => term k κ D (n + atLegs D m)

omit [CharZero k] in
/-- The value on a monomial. -/
theorem legTerms_monomial (m : D.L →₀ ℕ) (c : k) :
    legTerms (κ := κ) D n (MvPolynomial.monomial m c) = c • term k κ D (n + atLegs D m) := by
  have h : MvPolynomial.monomial m c = c • MvPolynomial.basisMonomials D.L k m := by
    rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, legTerms, Module.Basis.constr_basis]

end

section

variable [Fintype S] [DecidableEq S] (P : S → k) (D : TangleDiagram S)

/-- The number at the strand of a leg. -/
def legWeight (q : D.L) : k := ∑ z, if q ∈ D.legs z then P z else 0

omit [CharZero k] [DecidableEq S] in
/-- The number at the strand of a leg is the number of that strand. -/
theorem legWeight_eq {z : S} {q : D.L} (hq : q ∈ D.legs z) : legWeight P D q = P z := by
  rw [legWeight, Finset.sum_eq_single z (fun t _ ht => if_neg fun h => D.legs_disjoint t z ht h hq)
    (fun h => absurd (Finset.mem_univ z) h), if_pos hq]

/-- The marks `exp (P z x)` on the legs on every strand `z`, and `1` elsewhere. -/
def legMarks : HalfEdge D.V D.L → PowerSeries k :=
  Sum.elim (fun _ => 1) fun q => PowerSeries.rescale (legWeight P D q) (PowerSeries.exp k)

end

variable [Fintype S] [DecidableEq S]
  [Fact (∀ s, withColour κ s = SiteKind.interval ∨ withColour κ s = SiteKind.asterisk)]

section

variable (k κ) (P : S → k)

/-- The commutator with the struts to the new colour, weighted by `P`. -/
def colourAd : Module.End k (TangleSpace k (withColour κ)) :=
  ∑ z, P z • (LinearMap.mulLeft k (colourStrut k κ z) - LinearMap.mulRight k (colourStrut k κ z))

/-- The part of degree `N` of the conjugation by the exponential of the weighted struts. -/
def colourLift (N : ℕ) : Module.End k (TangleSpace k (withColour κ)) :=
  ((-1 : k) ^ N * (N ! : k)⁻¹) • colourAd k κ P ^ N

end

variable {P : S → k} (D : TangleDiagram S) (n : HalfEdge D.V D.L → ℕ)
  (hP : ∀ z, P z ≠ 0 → κ z = SiteKind.interval)
include hP

omit [CharZero k] in
/-- The commutator on a term of a series. -/
theorem colourAd_term :
    colourAd k κ P (term k κ D n) =
      -∑ q, legWeight P D q • term k κ D (incr n (Sum.inr q)) := by
  have h : ∀ z, P z • (colourStrut k κ z * term k κ D n - term k κ D n * colourStrut k κ z) =
      -∑ q, (if q ∈ D.legs z then P z else 0) • term k κ D (incr n (Sum.inr q)) := fun z => by
    by_cases hz : P z = 0
    · simp [hz]
    · rw [colourStrut_mul_term_sub k D n (hP z hz), smul_neg, Finset.smul_sum, neg_inj]
      simp only [ite_smul, zero_smul]
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (Finset.ext fun q => by simp) fun _ _ => rfl
  simp only [colourAd, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, h, Finset.sum_neg_distrib, legWeight,
    Finset.sum_smul]
  rw [Finset.sum_comm]

omit [CharZero k] in
/-- The commutator is multiplication by the weighted sum of the legs. -/
theorem colourAd_legTerms (p : MvPolynomial D.L k) :
    colourAd k κ P (legTerms D n p) =
      -legTerms D n ((∑ q, MvPolynomial.monomial (Finsupp.single q 1) (legWeight P D q)) * p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, mul_add, map_add, neg_add]
  | monomial m c =>
    rw [legTerms_monomial, map_smul, colourAd_term D _ hP, smul_neg, Finset.smul_sum,
      Finset.sum_mul, map_sum, neg_inj]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [MvPolynomial.monomial_mul, legTerms_monomial, smul_smul, mul_comm c]
    refine congrArg (fun f => (legWeight P D q * c) • term k κ D f) (funext fun h => ?_)
    rcases h with v | l
    · simp [incr]
    · simp only [incr, Sum.inr.injEq, Pi.add_apply, Sum.elim_inr, Finsupp.coe_add,
        Finsupp.single_apply]
      split_ifs <;> first | omega | (subst_vars; exact absurd rfl ‹_›)

omit [CharZero k] in
/-- A power of the commutator. -/
theorem colourAd_pow_term (N : ℕ) :
    (colourAd k κ P ^ N) (term k κ D n) = (-1 : k) ^ N • legTerms D n
      ((∑ q, MvPolynomial.monomial (Finsupp.single q 1) (legWeight P D q)) ^ N) := by
  induction N with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, one_smul, Module.End.one_apply,
      ← MvPolynomial.C_1, ← MvPolynomial.monomial_zero', legTerms_monomial, one_smul]
    exact congrArg _ (funext fun h => by rcases h with v | l <;> simp)
  | succ N ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, colourAd_legTerms D n hP, smul_neg,
      ← pow_succ', pow_succ (-1 : k), mul_neg_one, neg_smul]

/-- **Struts pushed through a diagram.** The legs receive the coefficients of exponentials. -/
theorem colourLift_term (N : ℕ) :
    colourLift k κ P N (term k κ D n) = ∑ m ∈ piAntidiag (univ : Finset D.L) N,
      (∏ q, legWeight P D q ^ m q / ((m q) ! : k)) • term k κ D (n + atLegs D m) := by
  rw [colourLift, LinearMap.smul_apply, colourAd_pow_term D n hP, smul_smul,
    Finset.sum_pow_eq_sum_piAntidiag, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨hm, -⟩ := mem_piAntidiag.1 hm
  have e : (Nat.multinomial univ m : MvPolynomial D.L k) *
      ∏ q, MvPolynomial.monomial (Finsupp.single q 1) (legWeight P D q) ^ m q =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m)
        ((Nat.multinomial univ m : k) * ∏ q, legWeight P D q ^ m q) := by
    have hs : ∀ q, MvPolynomial.monomial (Finsupp.single q 1) (legWeight P D q) ^ m q =
        MvPolynomial.monomial (Finsupp.single q (m q)) (legWeight P D q ^ m q) := fun q => by
      rw [MvPolynomial.monomial_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
    simp only [hs]
    rw [← map_natCast (MvPolynomial.C (σ := D.L) (R := k)),
      prod_monomial, MvPolynomial.C_mul_monomial]
    rw [show (Finsupp.equivFunOnFinite.symm m) = ∑ q, Finsupp.single q (m q) from
      (Finsupp.univ_sum_single _).symm]
  rw [e, legTerms_monomial, smul_smul, Finset.prod_div_distrib, Finsupp.coe_equivFunOnFinite_symm]
  refine congrArg (· • _) ?_
  have hspec : (∏ q, ((m q) ! : k)) * (Nat.multinomial univ m : k) = (N ! : k) := by
    rw [← hm]
    exact_mod_cast congrArg (Nat.cast (R := k)) (Nat.multinomial_spec univ m)
  have hN : (N ! : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hd : (∏ q, ((m q) ! : k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun q _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h1 : ((-1 : k) ^ N * (-1 : k) ^ N) = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [eq_div_iff hd]
  calc _ = ((-1 : k) ^ N * (-1 : k) ^ N) * (N ! : k)⁻¹ *
        ((∏ q, ((m q) ! : k)) * (Nat.multinomial univ m : k)) * ∏ q, legWeight P D q ^ m q := by
        ring
    _ = _ := by rw [h1, hspec, one_mul, inv_mul_cancel₀ hN, one_mul]

/-- **The pushed struts mark the legs by exponentials.** -/
theorem colourLift_term_zero (N : ℕ) :
    colourLift k κ P N (term k κ D 0) = expand k κ D (legMarks P D) (D.degree + N) := by
  classical
  have hinj : Function.Injective (atLegs D) := fun m m' h => funext fun q => congrFun h (Sum.inr q)
  rw [colourLift_term D 0 hP, expand]
  refine ((Finset.sum_image (g := atLegs D) fun _ _ _ _ h => hinj h).trans
    (Finset.sum_congr rfl fun m _ => ?_)).symm.trans
      (Finset.sum_subset (fun n hn => ?_) fun n hn hn' => ?_)
  · rw [Pi.add_def]
    simp only [Pi.zero_apply, zero_add]
    refine congrArg (· • term k κ D (atLegs D m)) ?_
    rw [Fintype.prod_sum_type]
    simp [legMarks, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, div_eq_mul_inv]
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    rw [mem_degreeSet, Fintype.sum_sum_type]
    simp [(mem_piAntidiag.1 hm).1]
  · have h0 : ∃ h, n h ≠ 0 ∧ legMarks P D h = 1 := by
      by_contra hc
      push Not at hc
      have hinl : ∀ v, n (Sum.inl v) = 0 := fun v => by_contra fun h => hc _ h rfl
      refine hn' (Finset.mem_image.2 ⟨fun q => n (Sum.inr q), ?_, ?_⟩)
      · have hd := mem_degreeSet.1 hn
        rw [Fintype.sum_sum_type, Finset.sum_eq_zero fun v _ => hinl v, zero_add,
          Nat.add_left_cancel_iff] at hd
        exact mem_piAntidiag.2 ⟨hd, fun q _ => Finset.mem_univ q⟩
      · funext h
        rcases h with v | q
        · exact (hinl v).symm
        · rfl
    obtain ⟨h, hh, hh'⟩ := h0
    rw [Finset.prod_eq_zero (Finset.mem_univ h) (by rw [hh', PowerSeries.coeff_one, if_neg hh]),
      zero_smul]

end SkeinStructure.LoopExpansion.Beads

end
