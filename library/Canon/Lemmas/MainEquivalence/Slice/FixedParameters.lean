import Canon.Lemmas.MainEquivalence.Separated.Coproduct
import Canon.MainEquivalence.SliceFamily
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The weights of the functions on a slice family

The functions on a slice family over `R[a, b]`, `a b = s`, are sums of terms `r a ^ n` and
`r b ^ n`, of weights `n` and `-n` for the multiplicative group. Those that one point of infinite
order does not change come from `R`.

## Main results

* `MainEquivalence.SliceFamily.exists_eq_sum`: sums of terms
* `MainEquivalence.SliceFamily.exists_weights`: the terms are determined
* `MainEquivalence.SliceFamily.exists_param_of_move`: the fixed functions
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands

namespace MainEquivalence

variable {R B : Type*} [CommRing R] [CommRing B]

/-- A product of powers of two elements is a power of one of them times a power of their product. -/
theorem exists_pow_mul_pow_eq (a b : B) (i j : ℕ) : ∃ (n : ℤ) (m : ℕ),
    a ^ i * b ^ j = (a * b) ^ m * (a ^ n.toNat * b ^ (-n).toNat) := by
  obtain h | h := le_total i j
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨-j, i, by simp; ring⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨i, j, by simp; ring⟩

/-- Each value of a polynomial at `a` and `b` is a sum of terms `r a ^ n` and `r b ^ n`. -/
theorem exists_eval₂_eq_sum {p : R →+* B} {a b : B} {s : R} (h : a * b = p s)
    (f : MvPolynomial Bool R) : ∃ r : ℤ →₀ R, f.eval₂ p (Bool.rec b a) =
      ∑ n ∈ r.support, p (r n) * (a ^ n.toNat * b ^ (-n).toNat) := by
  suffices ∃ r : ℤ →₀ R, f.eval₂ p (Bool.rec b a) =
      r.sum fun n c => p c * (a ^ n.toNat * b ^ (-n).toNat) from this
  induction f using MvPolynomial.induction_on' with
  | monomial u c =>
    obtain ⟨n, m, hnm⟩ := exists_pow_mul_pow_eq a b (u true) (u false)
    refine ⟨.single n (c * s ^ m), ?_⟩
    rw [MvPolynomial.eval₂_monomial, Finsupp.sum_single_index (by simp), Finsupp.prod_fintype _ _
      (by simp), Fintype.prod_bool]
    simp only [hnm, h, map_mul, map_pow, mul_assoc]
  | add f g hf hg =>
    obtain ⟨r, hr⟩ := hf
    obtain ⟨r', hr'⟩ := hg
    refine ⟨r + r', ?_⟩
    rw [MvPolynomial.eval₂_add, hr, hr', Finsupp.sum_add_index' (by simp) (by simp [add_mul])]

/-- Elements of different weights are independent. -/
theorem eq_zero_of_sum_eq_zero (δ : B →+ LaurentPolynomial B) {y : ℤ → B}
    (hy : ∀ n, δ (y n) = .single n (y n)) {I : Finset ℤ} (h : ∑ n ∈ I, y n = 0) {n : ℤ}
    (hn : n ∈ I) : y n = 0 := by
  have h₀ := congr(AddMonoidAlgebra.coeff (δ $h) n)
  rw [map_zero, map_sum] at h₀
  simp only [hy, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq'] at h₀
  rwa [if_pos hn] at h₀

end MainEquivalence

namespace MainEquivalence.SliceFamily

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {R : Type u} [CommRing R] [Algebra k R]
  {s : R} (S : SliceFamily H X s)

/-- The function `r a ^ n` or `r b ^ (-n)`, of weight `n`. -/
def term (n : ℤ) (r : R) : S.family.toBunPoint.algebra :=
  S.param r * (S.pos ^ n.toNat * S.neg ^ (-n).toNat)

theorem term_zero (r : R) : S.term 0 r = S.param r := by simp [term]

/-- Each function is a sum of functions of different weights. -/
theorem exists_eq_sum (x : S.family.toBunPoint.algebra) :
    ∃ r : ℤ →₀ R, x = ∑ n ∈ r.support, S.term n (r n) := by
  obtain ⟨f, rfl⟩ := S.exists_eq x
  have h : S.pos * S.neg = (S.param : R →+* _) s := S.pos_mul_neg
  exact exists_eval₂_eq_sum h f

/-- The values of the functions of weight `n` at a member that the torus has moved. -/
theorem move_term {ρ : LocalSystemPoint X _} (t) (m : S.family ⟶ ρ) (n : ℤ) (r : R) :
    (S.move t m).toBunHom.map.hom (S.term n r) =
      t (.ofAdd ⟨n⟩) * m.toBunHom.map.hom (S.term n r) := by
  have h : t (.ofAdd ⟨n⟩) = t (.ofAdd ⟨1⟩) ^ n.toNat * t (.ofAdd ⟨-1⟩) ^ (-n).toNat := by
    rw [← map_pow t, ← map_pow t, ← map_mul t]
    exact congrArg t (Multiplicative.toAdd.injective (ULift.ext _ _ (by simp; lia)))
  rw [term, map_mul, map_mul, map_pow, map_pow, S.move_param, S.move_pos, S.move_neg, h]
  simp only [map_mul, map_pow]
  ring

/-- The torus grades the functions on the family. -/
theorem exists_weights :
    ∃ δ : S.family.toBunPoint.algebra →ₐ[k] LaurentPolynomial S.family.toBunPoint.algebra,
      ∀ n r, δ (S.term n r) = .single n (S.term n r) := by
  obtain ⟨ρ, e, m, hm⟩ := S.family.exists_lift_equiv
    (AddMonoidAlgebra.singleZeroAlgHom : S.family.toBunPoint.algebra →ₐ[k]
      LaurentPolynomial S.family.toBunPoint.algebra)
  let t : Multiplicative (ULift.{u} ℤ) →* ρ.toBunPoint.algebra :=
    { toFun := fun n => e.symm (LaurentPolynomial.T n.toAdd.down)
      map_one' := (congrArg e.symm LaurentPolynomial.T_zero).trans (map_one _)
      map_mul' := fun a b => (congrArg e.symm (LaurentPolynomial.T_add _ _)).trans (map_mul _ _ _) }
  refine ⟨e.toAlgHom.comp (S.move t m).toBunHom.map.hom, fun n r => ?_⟩
  refine (congrArg e (S.move_term t m n r)).trans ((map_mul e _ _).trans ?_)
  rw [hm, mul_comm, LaurentPolynomial.single_eq_C_mul_T]
  exact congrArg (_ * ·) (e.apply_symm_apply _)

variable {g : Multiplicative (ULift.{u} ℤ) →* S.family.toBunPoint.algebra} {c : k}
  (hg : g (.ofAdd ⟨1⟩) = algebraMap k _ c)

include hg in
/-- The functions that a point of infinite order of the torus does not change are the
invariant parameters, and each function is the sum of one of them and a difference. -/
theorem exists_param_of_move (hc : ∀ n : ℕ, 0 < n → c ^ n ≠ 1) :
    (∀ x, (S.move g (𝟙 _)).toBunHom.map.hom x = x → ∃ r, S.param r = x) ∧
      ∀ x, ∃ r z, S.param r + ((S.move g (𝟙 _)).toBunHom.map.hom z - z) = x := by
  obtain _ | _ := subsingleton_or_nontrivial S.family.toBunPoint.algebra
  · exact ⟨fun x _ => ⟨0, Subsingleton.elim _ _⟩, fun x => ⟨0, 0, Subsingleton.elim _ _⟩⟩
  have hpow (n : ℕ) : g (.ofAdd ⟨n⟩) = algebraMap k _ (c ^ n) := by
    rw [map_pow, ← hg, ← map_pow]
    exact congrArg g (Multiplicative.toAdd.injective (ULift.ext _ _ (by simp)))
  have hneg (n : ℕ) : algebraMap k _ (c ^ n) * g (.ofAdd ⟨-n⟩) = 1 := by
    rw [← hpow, ← map_mul, ← map_one g]
    exact congrArg g (Multiplicative.toAdd.injective (ULift.ext _ _ (by simp)))
  have hc₀ : c ≠ 0 := by
    rintro rfl
    simpa using hneg 1
  have hz (n : ℤ) : g (.ofAdd ⟨n⟩) = algebraMap k _ (c ^ n) := by
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [hpow, zpow_natCast]
    · refine ((IsUnit.mk0 (c ^ n) (pow_ne_zero n hc₀)).map (algebraMap k _)).mul_left_cancel ?_
      rw [hneg, ← map_mul, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero n hc₀), map_one]
  have hc' (n : ℤ) (hn : n ≠ 0) : c ^ n - 1 ≠ 0 := by
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
    · simpa [sub_eq_zero] using hc n (by lia)
    · simpa [sub_eq_zero] using hc n (by lia)
  have hθ (n : ℤ) (r : R) : (S.move g (𝟙 _)).toBunHom.map.hom (S.term n r) - S.term n r =
      (c ^ n - 1) • S.term n r := by
    rw [S.move_term, hz, ← Algebra.smul_def, sub_smul, one_smul]
    rfl
  refine ⟨fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨r, rfl⟩ := S.exists_eq_sum x
    rw [← sub_eq_zero, map_sum, ← Finset.sum_sub_distrib] at hx
    simp only [hθ] at hx
    obtain ⟨δ, hδ⟩ := S.exists_weights
    have h₀ := fun n => eq_zero_of_sum_eq_zero (δ : _ →+ _)
      (y := fun n => (c ^ n - 1) • S.term n (r n)) (fun n =>
        (map_smul δ _ _).trans (by rw [hδ, AddMonoidAlgebra.smul_single])) hx (n := n)
    refine ⟨r 0, (S.term_zero _).symm.trans (Finset.sum_eq_single (f := fun n => S.term n (r n)) 0
      (fun n hn h => ?_) fun h => ?_).symm⟩
    · exact (smul_eq_zero.1 (h₀ n hn)).resolve_left (hc' n h)
    · rw [Finsupp.notMem_support_iff.1 h, S.term_zero, map_zero]
  · obtain ⟨r, rfl⟩ := S.exists_eq_sum x
    refine ⟨r 0, ∑ n ∈ r.support, (c ^ n - 1)⁻¹ • S.term n (r n), ?_⟩
    rw [map_sum, ← Finset.sum_sub_distrib]
    simp only [map_smul, ← smul_sub, hθ, smul_smul]
    have h₀ : S.param (r 0) = ∑ n ∈ r.support, if n = 0 then S.term n (r n) else 0 := by
      rw [Finset.sum_ite_eq', S.term_zero]
      split_ifs with h
      · rfl
      · rw [Finsupp.notMem_support_iff.1 h, map_zero]
    rw [h₀, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : n = 0
    · simp [hn]
    · rw [if_neg hn, zero_add, inv_mul_cancel₀ (hc' n hn), one_smul]

end MainEquivalence.SliceFamily
