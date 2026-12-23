/-
The Laurent polynomials in a cluster are integrally closed.
-/
import Canon.Cluster.SemifieldSeed
import Canon.Lemmas.Cluster.SemifieldGroupRing
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Laurent polynomials and integral elements

If the ground ring is integrally closed, then the ring of Laurent polynomials in a cluster, a
localization of a polynomial ring, is integrally closed in the field of the cluster.

## Main result

* `StatementNotions.mem_laurentRing_of_isIntegral`: elements that are integral over the Laurent
  polynomials in a cluster are Laurent polynomials.
-/

noncomputable section

namespace StatementNotions

open Cluster ClusterAlgebra MvPolynomial

/-- Polynomial rings over an integrally closed domain are integrally closed. -/
theorem isIntegrallyClosed_mvPolynomial (R ι : Type*) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] : IsIntegrallyClosed (MvPolynomial ι R) := by
  let K := FractionRing R
  let _ := MvPolynomial.algebraMvPolynomial (σ := ι) (R := R) (S := K)
  have : IsIntegrallyClosed (MvPolynomial ι K) := UniqueFactorizationMonoid.instIsIntegrallyClosed
  suffices IsIntegrallyClosedIn (MvPolynomial ι R) (MvPolynomial ι K) from
    .of_isIntegrallyClosed_of_isIntegrallyClosedIn _ (MvPolynomial ι K)
  refine isIntegrallyClosedIn_iff.mpr ⟨map_injective _ (IsFractionRing.injective _ _), ?_⟩
  refine fun {p} hp => mem_range_map_iff_coeffs_subset.2 fun c hc => ?_
  obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hc
  exact IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_iff_isIntegral_coeff.1 hp n)

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] {ι : Type*} [Fintype ι]

/-- A Laurent polynomial in the cluster, times a power of the product of the cluster, is a
polynomial. -/
theorem exists_mul_prod_pow_eq (S : SemifieldSeed P F ι) {z : F} (hz : z ∈ S.laurentRing) :
    ∃ (N : ℕ) (p : MvPolynomial ι (MonoidAlgebra ℤ P)), z * (∏ i, S.x i) ^ N = aeval S.x p := by
  classical
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨0, X i, by simp⟩
    · refine ⟨1, ∏ j ∈ Finset.univ.erase i, X j, ?_⟩
      rw [pow_one, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc,
        inv_mul_cancel₀ (S.algebraicIndependent.ne_zero i), one_mul]
      simp
  | algebraMap r => exact ⟨0, C r, by simp⟩
  | add z w _ _ hz hw =>
    obtain ⟨N, a, ha⟩ := hz
    obtain ⟨M, b, hb⟩ := hw
    refine ⟨N + M, a * (∏ i, X i) ^ M + b * (∏ i, X i) ^ N, ?_⟩
    simp only [map_add, map_mul, map_pow, map_prod, aeval_X, ← ha, ← hb]
    ring
  | mul z w _ _ hz hw =>
    obtain ⟨N, a, ha⟩ := hz
    obtain ⟨M, b, hb⟩ := hw
    refine ⟨N + M, a * b, ?_⟩
    rw [map_mul, ← ha, ← hb]
    ring

/-- **Elements that are integral over the Laurent polynomials in a cluster are Laurent
polynomials**, if the ground ring is integrally closed. -/
theorem mem_laurentRing_of_isIntegral [IsIntegrallyClosed (MonoidAlgebra ℤ P)]
    (S : SemifieldSeed P F ι) {z : F} (hz : IsIntegral S.laurentRing z) : z ∈ S.laurentRing := by
  have := CoefficientSemifield.isDomain_groupRing P
  have := isIntegrallyClosed_mvPolynomial (MonoidAlgebra ℤ P) ι
  have hmem : ∀ i, S.x i ∈ S.laurentRing ∧ (S.x i)⁻¹ ∈ S.laurentRing := fun i =>
    ⟨Algebra.subset_adjoin (.inl ⟨i, rfl⟩), Algebra.subset_adjoin (.inr ⟨i, rfl⟩)⟩
  have hx : ∀ i, S.x i ≠ 0 := fun i => S.algebraicIndependent.ne_zero i
  let f : MvPolynomial ι (MonoidAlgebra ℤ P) →ₐ[MonoidAlgebra ℤ P] S.laurentRing :=
    aeval fun i => ⟨S.x i, (hmem i).1⟩
  have hf : ∀ p, (f p : F) = aeval S.x p := fun p =>
    DFunLike.congr_fun (algHom_ext (f := S.laurentRing.val.comp f) (g := aeval S.x)
      fun i => by simp [f]) p
  have hinj : Function.Injective f := fun p q h =>
    S.algebraicIndependent (by rw [← hf, ← hf, h])
  let m : MvPolynomial ι (MonoidAlgebra ℤ P) := ∏ i, X i
  have hm : (f m : F) = ∏ i, S.x i := by simp [hf, m, map_prod]
  let _ := f.toRingHom.toAlgebra
  have hunit : IsUnit (f m) := by
    refine IsUnit.of_mul_eq_one ⟨(∏ i, S.x i)⁻¹, ?_⟩ (Subtype.ext ?_)
    · rw [← Finset.prod_inv_distrib]
      exact prod_mem fun i _ => (hmem i).2
    · rw [MulMemClass.coe_mul, hm, OneMemClass.coe_one]
      exact mul_inv_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ => hx i)
  have hloc : IsLocalization (Submonoid.powers m) S.laurentRing := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, n, rfl⟩
      change IsUnit (f (m ^ n))
      rw [map_pow]
      exact hunit.pow n
    · intro z
      obtain ⟨N, p, hp⟩ := exists_mul_prod_pow_eq S z.2
      refine ⟨(p, ⟨m ^ N, N, rfl⟩), Subtype.ext ?_⟩
      change (z : F) * (f (m ^ N) : F) = f p
      rw [hf p, ← hp, map_pow, SubmonoidClass.coe_pow, hm]
    · intro p q h
      exact ⟨1, by rw [hinj h]⟩
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => X_ne_zero i
  have : IsIntegrallyClosed S.laurentRing := isIntegrallyClosed_of_isLocalization _
    (Submonoid.powers m) (powers_le_nonZeroDivisors_of_noZeroDivisors hm0)
  have : IsFractionRing S.laurentRing F := .of_field _ _ fun z => by
    have hle : Subring.closure (Set.range (algebraMap (MonoidAlgebra ℤ P) F) ∪ Set.range S.x) ≤
        S.laurentRing.toSubring := by
      refine Subring.closure_le.2 ?_
      rintro _ (⟨a, rfl⟩ | ⟨i, rfl⟩)
      · exact S.laurentRing.algebraMap_mem a
      · exact (hmem i).1
    obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.1 (S.generates ▸ Subfield.mem_top z :
      z ∈ Subfield.closure (Set.range (algebraMap (MonoidAlgebra ℤ P) F) ∪ Set.range S.x))
    exact ⟨⟨a, hle ha⟩, ⟨b, hle hb⟩, rfl⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hz
  exact y.2

end StatementNotions
