/-
Endomorphisms of vector bundles on a curve have constant eigenvalues.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Basic
import Canon.Lemmas.MainEquivalence.CurveBundle.SelfDual
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Endomorphisms of vector bundles on a curve

The characteristic polynomial of an endomorphism of a vector bundle on a projective curve has
regular, hence constant coefficients.  So over an algebraically closed field the generic fibre is
the sum of generalised eigenspaces with constant eigenvalues, and the projections to these are
endomorphisms of the bundle.

## Main results

* `CurveField.exists_map_eq_charpoly`
* `CurveField.iSup_maxGenEigenspace_eq_top`
* `CurveField.exists_fitting`
-/

open AlgebraicSet Module Polynomial

namespace CurveField

section General

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The kernel of a polynomial with all roots in the field is spanned by generalised
eigenvectors. -/
theorem ker_aeval_le_iSup_maxGenEigenspace {p : K[X]} (hp : p.Splits) (h0 : p ≠ 0) (T : End K V) :
    LinearMap.ker (aeval T p) ≤ ⨆ μ, T.maxGenEigenspace μ := by
  induction hn : p.natDegree using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases hd : p.degree = 0
    · obtain ⟨c, hc, hcp⟩ := Polynomial.isUnit_iff.1 (isUnit_iff_degree_eq_zero.2 hd)
      intro v hv
      rw [← hcp, LinearMap.mem_ker, aeval_C, algebraMap_end_apply] at hv
      rw [(smul_eq_zero.1 hv).resolve_left hc.ne_zero]
      exact zero_mem _
    · obtain ⟨a, ha⟩ := hp.exists_eval_eq_zero hd
      obtain ⟨q, hq, hdvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd h0 a
      have hm := (rootMultiplicity_pos h0).2 ha
      set m := p.rootMultiplicity a
      have hq0 : q ≠ 0 := fun h => h0 (by rw [hq, h, mul_zero])
      have hcop : IsCoprime ((X - C a) ^ m) q :=
        ((irreducible_X_sub_C a).coprime_iff_not_dvd.2 hdvd).pow_left
      rw [hq, ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime T hcop]
      refine sup_le (le_trans (fun v hv => ?_) (le_iSup _ a)) (ih _ ?_ (hp.of_dvd h0 ⟨_, by
        rw [mul_comm]; exact hq⟩) hq0 rfl)
      · exact (End.mem_maxGenEigenspace _ _ _).2 ⟨m, by
          simpa [Algebra.algebraMap_eq_smul_one] using hv⟩
      · rw [← hn, hq, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero a)) hq0, natDegree_pow,
          natDegree_X_sub_C]
        omega

end General

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  {L : Place k K → Submodule k V}

/-- Polynomials with constant coefficients in an endomorphism of a bundle are endomorphisms. -/
theorem aeval_mem {x : Place k K} {T : End K V} (hT : ∀ v ∈ L x, T v ∈ L x) (p : k[X]) {v : V}
    (hv : v ∈ L x) : aeval T p v ∈ L x := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply]
  refine sum_mem fun i _ => ?_
  rw [LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ ?_
  clear * - hT hv
  induction i with
  | zero => exact hv
  | succ i hi => rw [pow_succ']; exact hT _ hi

variable [IsAlgClosed k] [IsCurveField k K]

/-- **The characteristic polynomial of an endomorphism of a bundle is constant.** -/
theorem exists_map_eq_charpoly [FiniteDimensional K V] (hL : IsLatticeFamily L) {T : End K V}
    (hT : ∀ x, ∀ v ∈ L x, T v ∈ L x) :
    ∃ p : k[X], p.Monic ∧ p.map (algebraMap k K) = T.charpoly := by
  have h1 : T.charpoly ∈ lifts (algebraMap k K) := by
    refine (lifts_iff_coeff_lifts _).2 fun n => ?_
    have h2 : T.charpoly.coeff n ∈ H0 (regular : Place k K → Submodule k K) := mem_H0.2 fun x => by
      obtain ⟨b, hb⟩ := hL.exists_basis x
      have h3 (i j) : LinearMap.toMatrix b b T i j ∈ x.ring := by
        rw [LinearMap.toMatrix_apply]
        exact mem_basisLattice.1 (hb ▸ hT x _ (hb ▸ self_mem_basisLattice b x j)) i
      let M : Matrix _ _ x.ring := fun i j => ⟨_, h3 i j⟩
      have h4 : M.map x.ring.subtype = LinearMap.toMatrix b b T := rfl
      rw [← LinearMap.charpoly_toMatrix T b, ← h4, Matrix.charpoly_map, coeff_map]
      exact (M.charpoly.coeff n).2
    rw [H0_regular] at h2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h2
    exact ⟨c, by rw [← hc, Algebra.smul_def, mul_one]⟩
  obtain ⟨p, hp, -, hm⟩ := lifts_and_natDegree_eq_and_monic h1 T.charpoly_monic
  exact ⟨p, hm, hp⟩

/-- **The generic fibre is the sum of the generalised eigenspaces of an endomorphism.** -/
theorem iSup_maxGenEigenspace_eq_top [FiniteDimensional K V] (hL : IsLatticeFamily L) {T : End K V}
    (hT : ∀ x, ∀ v ∈ L x, T v ∈ L x) : ⨆ μ, T.maxGenEigenspace μ = ⊤ := by
  obtain ⟨p, hp, hpT⟩ := exists_map_eq_charpoly hL hT
  have h1 := ker_aeval_le_iSup_maxGenEigenspace (hpT ▸ (IsAlgClosed.splits p).map _)
    T.charpoly_monic.ne_zero T
  rwa [LinearMap.aeval_self_charpoly, LinearMap.ker_zero, top_le_iff] at h1

/-- The eigenvalues of an endomorphism are constant. -/
theorem mem_range_of_hasEigenvalue [FiniteDimensional K V] (hL : IsLatticeFamily L) {T : End K V}
    (hT : ∀ x, ∀ v ∈ L x, T v ∈ L x) {μ : K} (hμ : T.HasEigenvalue μ) :
    μ ∈ Set.range (algebraMap k K) := by
  obtain ⟨p, hp, hpT⟩ := exists_map_eq_charpoly hL hT
  have h1 := (End.hasEigenvalue_iff_isRoot_charpoly _ _).1 hμ
  exact (IsAlgClosed.splits p).mem_range_of_isRoot hp.ne_zero (hpT ▸ h1)

/-- **The Fitting projection is an endomorphism of the bundle.** It is a polynomial in the
given endomorphism, divisible by it. -/
theorem exists_fitting [FiniteDimensional K V] (hL : IsLatticeFamily L) {T : End K V}
    (hT : ∀ x, ∀ v ∈ L x, T v ∈ L x) :
    ∃ p : k[X], ∀ v, (v ∈ T.maxGenEigenspace 0 → aeval T (p * X) v = 0) ∧
      v - aeval T (p * X) v ∈ T.maxGenEigenspace 0 := by
  obtain ⟨p, hp, hpT⟩ := exists_map_eq_charpoly hL hT
  obtain ⟨q, hq, hdvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp.ne_zero 0
  rw [C_0, sub_zero] at hq hdvd
  obtain ⟨a, b, hab⟩ : IsCoprime (X ^ (finrank K V + 1)) q :=
    (prime_X.irreducible.coprime_iff_not_dvd.2 hdvd).pow_left
  have h0 : aeval T p = 0 := by
    rw [← aeval_map_algebraMap K, hpT, LinearMap.aeval_self_charpoly]
  refine ⟨a * X ^ finrank K V, fun v => ⟨fun hv => ?_, ?_⟩⟩
  · rw [End.maxGenEigenspace_eq_genEigenspace_finrank, End.mem_genEigenspace_nat, zero_smul,
      sub_zero, LinearMap.mem_ker] at hv
    rw [mul_right_comm, map_mul, map_pow, aeval_X, Module.End.mul_apply, hv, map_zero]
  · refine (End.mem_maxGenEigenspace _ _ _).2 ⟨p.rootMultiplicity 0, ?_⟩
    have h1 : X ^ p.rootMultiplicity 0 * (1 - a * X ^ finrank K V * X) = b * p := by
      linear_combination -b * hq - X ^ p.rootMultiplicity 0 * hab
    have h2 := congrArg (fun r => aeval T r v) h1
    simpa [h0] using h2

end CurveField
