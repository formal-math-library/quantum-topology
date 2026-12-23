import Canon.Lemmas.QuantumAffine.ScreeningDominant
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# A basis of the screening module

If `q` is not a root of unity, the relations `S_{i,x q_i²} = A_{i,x q_i} S_{i,x}` leave one free
symbol for each class of `ℂ^×` modulo the even powers of `q_i`.

## Main statements

* `QuantumGroup.QuantumAffine.exists_basis_quotient_screeningRelations`.
-/

open AddMonoidAlgebra

namespace QuantumGroup.QuantumAffine

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ) (i : I)

/-- The symbols `S_{i,x}`, for one `x` in each class of `ℂ^×` modulo the even powers of `q_i`, are
a basis of the free module on all the symbols modulo the relations of the screening operator. -/
theorem exists_basis_quotient_screeningRelations (hq : ¬ IsOfFinOrder q)
    (r : ℂˣ ⧸ Subgroup.zpowers (qPow C q i ^ 2) → ℂˣ) (hr : ∀ c, (r c : ℂˣ ⧸ _) = c) :
    ∃ b : Module.Basis (ℂˣ ⧸ Subgroup.zpowers (qPow C q i ^ 2)) (QCharacterRing I)
        ((ℂˣ →₀ QCharacterRing I) ⧸ screeningRelations C q i),
      ∀ c, b c = Submodule.Quotient.mk (Finsupp.single (r c) 1) := by
  have hinj : Function.Injective fun n : ℤ => (qPow C q i ^ 2) ^ n :=
    injective_zpow_iff_not_isOfFinOrder.2 fun h =>
      hq ((h.of_pow two_ne_zero).of_pow (C.d_pos i).ne')
  -- each point is a power of `q_i²` times the representative of its class
  have hex : ∀ x : ℂˣ, ∃ n : ℤ, r x * (qPow C q i ^ 2) ^ n = x := fun x => by
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (QuotientGroup.eq.1 (hr x))
    exact ⟨n, by rw [hn, mul_inv_cancel_left]⟩
  choose k hk using hex
  have hclass : ∀ (x : ℂˣ) (n : ℤ), ((x * (qPow C q i ^ 2) ^ n : ℂˣ) :
      ℂˣ ⧸ Subgroup.zpowers (qPow C q i ^ 2)) = x := fun x n =>
    QuotientGroup.mk_mul_of_mem _ (Subgroup.zpow_mem_zpowers _ n)
  have hkn : ∀ (x : ℂˣ) (n : ℤ), k (x * (qPow C q i ^ 2) ^ n) = k x + n := fun x n => by
    refine hinj (mul_left_cancel (a := r x) ?_)
    have := hk (x * (qPow C q i ^ 2) ^ n)
    rw [hclass] at this
    refine this.trans (.symm ?_)
    beta_reduce
    rw [zpow_add, ← mul_assoc, hk]
  choose F hF0 hF using fun c => _root_.QuantumAffine.exists_primitive fun n : ℤ =>
    aExponent C q i (r c * (qPow C q i ^ 2) ^ n * qPow C q i)
  let S : ℂˣ → (ℂˣ →₀ QCharacterRing I) ⧸ screeningRelations C q i := fun x =>
    Submodule.Quotient.mk (Finsupp.single x 1)
  have hS : ∀ x, S (x * qPow C q i ^ 2) =
      (single (aExponent C q i (x * qPow C q i)) 1 : QCharacterRing I) • S x := fun x => by
    refine ((Submodule.Quotient.eq _).2 ?_).trans (Submodule.Quotient.mk_smul _ _ _)
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    exact Submodule.subset_span ⟨x, rfl⟩
  have hSn : ∀ c (n : ℤ), S (r c * (qPow C q i ^ 2) ^ n) =
      (single (F c n) 1 : QCharacterRing I) • S (r c) := fun c n => by
    have hstep : ∀ n : ℤ, S (r c * (qPow C q i ^ 2) ^ (n + 1)) =
        (single (aExponent C q i (r c * (qPow C q i ^ 2) ^ n * qPow C q i)) 1 :
          QCharacterRing I) • S (r c * (qPow C q i ^ 2) ^ n) := fun n => by
      rw [zpow_add_one, ← mul_assoc, hS]
    induction n with
    | zero => rw [hF0, zpow_zero, mul_one, ← one_def, one_smul]
    | succ n ih => rw [hstep, ih, smul_smul, single_mul_single, one_mul, hF, add_comm]
    | pred n ih =>
      have h := hstep (-n - 1)
      have hF' := hF c (-n - 1)
      rw [sub_add_cancel] at hF'
      rw [sub_add_cancel, ih, hF', add_comm, ← one_mul (1 : ℤ), ← single_mul_single, one_mul,
        ← smul_smul] at h
      have hu : IsUnit (single (aExponent C q i
          (r c * (qPow C q i ^ 2) ^ (-n - 1 : ℤ) * qPow C q i)) 1 : QCharacterRing I) :=
        .of_mul_eq_one (single (-aExponent C q i
          (r c * (qPow C q i ^ 2) ^ (-n - 1 : ℤ) * qPow C q i)) 1) <| by
            rw [single_mul_single, add_neg_cancel, one_mul, one_def]
      exact (hu.smul_left_cancel.1 h).symm
  let φ : ℂˣ → ℂˣ ⧸ Subgroup.zpowers (qPow C q i ^ 2) →₀ QCharacterRing I := fun x =>
    Finsupp.single x (single (F x (k x)) 1)
  have hφ : screeningRelations C q i ≤ (Finsupp.linearCombination (QCharacterRing I) φ).ker := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, rfl⟩
    have h1 := hclass x 1
    have h2 := hkn x 1
    rw [zpow_one] at h1 h2
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul]
    simp only [φ, h1, h2, hF, hk, Finsupp.smul_single, smul_eq_mul, single_mul_single, one_mul,
      add_comm]
  have hk0 : ∀ c, k (r c) = 0 := fun c => by
    refine hinj (mul_left_cancel (a := r c) ?_)
    have := hk (r c)
    rw [hr] at this
    simpa using this
  refine ⟨.ofRepr (.ofLinearMap ((screeningRelations C q i).liftQ _ hφ)
    (Finsupp.linearCombination (QCharacterRing I) fun c => S (r c)) ?_ ?_), fun c => ?_⟩
  · refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
    simp [S, φ, hk0, hr, hF0, ← one_def]
  · refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_)
    have := hSn x (k x)
    rw [hk] at this
    simp [φ, ← this, S]
  · simp [S]

end QuantumGroup.QuantumAffine
