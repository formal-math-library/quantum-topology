import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Frames in a von Neumann algebra

Finitely many operators `t i` of a von Neumann algebra `A` whose adjoints have no common kernel
vector can be normalised: with `R` the square root of `∑ i, t i * star (t i)`, there are
operators `V i` of `A` with `R * V i = t i` and `∑ i, V i * star (V i) = 1`
(`VonNeumannAlgebra.exists_frame`). The operators `star (V i)` are the closures of
`R v ↦ star (t i) v`; no polar decomposition is used.
-/

open scoped InnerProductSpace

namespace VonNeumannAlgebra

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- An injective self-adjoint bounded operator has dense range. -/
theorem denseRange_of_isSelfAdjoint_of_injective {R : K →L[ℂ] K} (hR : star R = R)
    (hinj : ∀ v, R v = 0 → v = 0) : DenseRange R := by
  have h1 : (R.range)ᗮ = ⊥ := by
    rw [ContinuousLinearMap.orthogonal_range, ← ContinuousLinearMap.star_eq_adjoint, hR]
    exact (Submodule.eq_bot_iff _).mpr fun v hv => hinj v hv
  have h2 : (R.range).topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr h1
  intro v
  have : v ∈ ((R.range).topologicalClosure : Set K) := by rw [h2]; trivial
  exact this

omit [CompleteSpace K] in
/-- Right cancellation of an operator with dense range. -/
theorem eq_of_mul_eq_mul_of_denseRange {R X Y : K →L[ℂ] K} (hR : DenseRange R)
    (h : X * R = Y * R) : X = Y := by
  have : (X : K → K) = Y := by
    refine Continuous.ext_on hR X.continuous Y.continuous ?_
    rintro _ ⟨v, rfl⟩
    have := congrArg (fun T : K →L[ℂ] K => T v) h
    simpa using this
  exact DFunLike.coe_injective this

omit [CompleteSpace K] in
/-- Left cancellation of an injective operator. -/
theorem eq_of_mul_eq_mul_of_injective {R X Y : K →L[ℂ] K} (hinj : ∀ v, R v = 0 → v = 0)
    (h : R * X = R * Y) : X = Y := by
  ext v
  have h1 := congrArg (fun T : K →L[ℂ] K => T v) h
  have h2 : R (X v - Y v) = 0 := by
    simp only [mul_apply_eq_comp] at h1
    rw [map_sub, h1, sub_self]
  exact sub_eq_zero.mp (hinj _ h2)

/-- **Frame lemma.** Let `t i` be finitely many operators of a von Neumann algebra `A` whose
adjoints have no common kernel vector. Then there are an injective operator `R` and operators
`V i` of `A` with `R * V i = t i` and `∑ i, V i * star (V i) = 1`. -/
theorem exists_frame (A : VonNeumannAlgebra K) {n : ℕ} (t : Fin n → K →L[ℂ] K)
    (ht : ∀ i, t i ∈ A) (hinj : ∀ v, (∀ i, star (t i) v = 0) → v = 0) :
    ∃ (R : K →L[ℂ] K) (V : Fin n → K →L[ℂ] K), (∀ v, R v = 0 → v = 0) ∧ (∀ i, V i ∈ A) ∧
      (∀ i, R * V i = t i) ∧ ∑ i, V i * star (V i) = 1 := by
  set S : K →L[ℂ] K := ∑ i, t i * star (t i) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_star_self_nonneg (t i)
  set R : K →L[ℂ] K := CFC.sqrt S with hRdef
  have hR0 : 0 ≤ R := CFC.sqrt_nonneg S
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS0
  have hRs : star R = R := (IsSelfAdjoint.of_nonneg hR0).star_eq
  have hnorm : ∀ v, ‖R v‖ ^ 2 = ∑ i, ‖star (t i) v‖ ^ 2 := by
    intro v
    have e1 : ⟪R v, R v⟫_ℂ = ⟪v, S v⟫_ℂ := by
      rw [← hRR, mul_apply_eq_comp]
      nth_rewrite 3 [← hRs]
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have e2 : ⟪v, S v⟫_ℂ = ∑ i, ⟪star (t i) v, star (t i) v⟫_ℂ := by
      rw [hS, sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
    have e3 : ((‖R v‖ : ℂ)) ^ 2 = ∑ i, ((‖star (t i) v‖ : ℂ)) ^ 2 := by
      have := e1.trans e2
      simp only [inner_self_eq_norm_sq_to_K] at this
      exact_mod_cast this
    exact_mod_cast e3
  have hbound : ∀ i v, ‖star (t i) v‖ ≤ 1 * ‖R v‖ := by
    intro i v
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hnorm v]
    exact Finset.single_le_sum (f := fun i => ‖star (t i) v‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hRinj : ∀ v, R v = 0 → v = 0 := by
    intro v hv
    refine hinj v fun i => ?_
    have h0 : ∑ i, ‖star (t i) v‖ ^ 2 = 0 := by rw [← hnorm v, hv, norm_zero]; simp
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp h0 i (Finset.mem_univ i)
    simpa using this
  have hRd : DenseRange R := denseRange_of_isSelfAdjoint_of_injective hRs hRinj
  have hRd' : DenseRange (R : K →ₗ[ℂ] K) := hRd
  let G : Fin n → K →L[ℂ] K := fun i =>
    LinearMap.extendOfNorm (f := ((star (t i) : K →L[ℂ] K) : K →ₗ[ℂ] K)) (e := (R : K →ₗ[ℂ] K))
  have hG : ∀ i, G i * R = star (t i) := by
    intro i
    ext v
    exact LinearMap.extendOfNorm_eq (f := ((star (t i) : K →L[ℂ] K) : K →ₗ[ℂ] K))
      (e := (R : K →ₗ[ℂ] K)) hRd' ⟨1, hbound i⟩ v
  have hRV : ∀ i, R * star (G i) = t i := by
    intro i
    have := congrArg star (hG i)
    rwa [star_mul, hRs, star_star] at this
  refine ⟨R, fun i => star (G i), hRinj, ?_, hRV, ?_⟩
  · intro i
    rw [← A.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
    intro g hg
    have hgt : ∀ j, g * t j = t j * g := fun j =>
      (VonNeumannAlgebra.mem_commutant_iff.mp hg (t j) (ht j)).symm
    have hgt' : ∀ j, g * star (t j) = star (t j) * g := fun j =>
      (VonNeumannAlgebra.mem_commutant_iff.mp hg (star (t j)) (star_mem (ht j))).symm
    have hgS : Commute g S := by
      rw [hS]
      refine Commute.sum_right _ _ _ fun j _ => ?_
      show g * (t j * star (t j)) = t j * star (t j) * g
      rw [← mul_assoc, hgt j, mul_assoc, hgt' j, mul_assoc]
    have hgR : g * R = R * g := (hgS.symm.cfcₙ_nnreal NNReal.sqrt).symm
    refine eq_of_mul_eq_mul_of_injective hRinj ?_
    rw [← mul_assoc, ← hgR, mul_assoc, hRV i, ← mul_assoc, hRV i, hgt i]
  · simp only [star_star]
    refine eq_of_mul_eq_mul_of_denseRange hRd ?_
    refine eq_of_mul_eq_mul_of_injective hRinj ?_
    rw [one_mul, hRR, Finset.sum_mul, Finset.mul_sum, hS]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, hG i, ← mul_assoc, hRV i]

end VonNeumannAlgebra
