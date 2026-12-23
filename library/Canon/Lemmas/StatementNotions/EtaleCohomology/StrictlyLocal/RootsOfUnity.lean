import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.IntegralFields
import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Roots

/-!
# Roots of unity in integral algebras over strictly local rings

Let `N` be invertible in a ring with étale sections. Then `N`-th roots of unity lift uniquely modulo
every ideal in the Jacobson radical. So the `N`-th roots of unity of an integral algebra over a
strictly local ring do not change under base change to a field which is integral over the ring.
-/

universe u v w

open Polynomial TensorProduct

namespace StatementNotions

/-- Two `N`-th roots of unity which are equal modulo the Jacobson radical are equal if `N` is
invertible. -/
theorem eq_of_pow_eq_one_of_sub_mem_jacobson {D : Type u} [CommRing D] {N : ℕ} (hN0 : N ≠ 0)
    (hN : IsUnit (N : D)) {x y : D} (hx : x ^ N = 1) (hy : y ^ N = 1)
    (h : x - y ∈ Ideal.jacobson (⊥ : Ideal D)) : x = y := by
  have hu : IsUnit (∑ i ∈ Finset.range N, x ^ i * y ^ (N - 1 - i)) := by
    have := isLocalHom_of_le_jacobson_bot (Ideal.jacobson (⊥ : Ideal D)) le_rfl
    refine .of_map (Ideal.Quotient.mk (Ideal.jacobson (⊥ : Ideal D))) _ ?_
    simp only [map_sum, map_mul, map_pow, ← Ideal.Quotient.eq.2 h, geom_sum₂_self]
    rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow, ← map_mul]
    exact (hN.mul ((IsUnit.of_pow_eq_one hx hN0).pow _)).map _
  rw [← sub_eq_zero, ← hu.mul_right_eq_zero, geom_sum₂_mul, hx, hy, sub_self]

/-- In a ring with étale sections, `N`-th roots of unity lift modulo every ideal in the Jacobson
radical if `N` is invertible. -/
theorem HasEtaleSections.exists_pow_eq_one_sub_mem (D : Type u) [CommRing D] [HasEtaleSections D]
    {N : ℕ} (hN0 : N ≠ 0) (hN : IsUnit (N : D)) {I : Ideal D} (hI : I ≤ Ideal.jacobson ⊥) {x : D}
    (hx : x ^ N - 1 ∈ I) : ∃ y : D, y ^ N = 1 ∧ y - x ∈ I := by
  obtain ⟨M, hM⟩ := hN.exists_right_inv
  let g : D[X] := ∑ i ∈ Finset.range N, X ^ i * C x ^ (N - 1 - i)
  let P : StandardEtalePair D := ⟨X ^ N - 1, by simpa using monic_X_pow_sub_C (1 : D) hN0, g,
    C M * X * g, -g, 1, by
      have h₁ : (C (N : D) * C M : D[X]) = 1 := by rw [← C_mul, hM, C_1]
      rw [derivative_sub, derivative_one, sub_zero, derivative_X_pow]
      have h₃ : (X ^ (N - 1) * X : D[X]) = X ^ N := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hN0)]
      rw [← h₃]
      linear_combination (X ^ (N - 1) * X * g) * h₁⟩
  have := Module.FaithfullyFlat.of_forall_exists_algHom (D := D) (E := P.Ring) fun n hn => by
    have hxn : Ideal.Quotient.mk n x ^ N = 1 := by
      rw [← map_pow, ← map_one (Ideal.Quotient.mk n), Ideal.Quotient.eq]
      exact (hI.trans (sInf_le ⟨bot_le, hn⟩)) hx
    refine ⟨D ⧸ n, inferInstance, Ideal.Quotient.nontrivial_iff.2 hn.ne_top, inferInstance,
      Ideal.mk_ker.ge, ⟨P.lift (Ideal.Quotient.mk n x) ⟨by simp [P, hxn], ?_⟩⟩⟩
    simp only [P, g, map_sum, map_mul, map_pow, aeval_X, aeval_C, Ideal.Quotient.algebraMap_eq,
      geom_sum₂_self]
    rw [← map_natCast (Ideal.Quotient.mk n)]
    exact (hN.map _).mul ((IsUnit.of_pow_eq_one hxn hN0).pow _)
  obtain ⟨s⟩ := nonempty_algHom (C := D) P.Ring
  obtain ⟨h₁, h₂⟩ := P.hasMap_X.map s
  simp only [P, g, map_sub, map_sum, map_one, map_mul, map_pow, aeval_X, aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply] at h₁ h₂
  refine ⟨s P.X, sub_eq_zero.1 h₁, (Ideal.unit_mul_mem_iff_mem _ h₂).1 ?_⟩
  rw [geom_sum₂_mul, sub_eq_zero.1 h₁, ← neg_mem_iff, neg_sub]
  exact hx

namespace HasEtaleSections

variable (C : Type u) [CommRing C] [IsLocalRing C] [HasEtaleSections C] (K : Type v) [Field K]
  [Algebra C K] [Algebra.IsIntegral C K] (E : Type w) [CommRing E] [Algebra C E]
  [Algebra.IsIntegral C E] {N : ℕ} (hN0 : N ≠ 0) (hN : IsUnit (N : C))

include hN0 hN

omit [HasEtaleSections C] in
/-- Roots of unity of an integral algebra over a local ring are determined by their images in the
base change to a field which is integral over the ring. -/
theorem eq_of_pow_eq_one_of_tmul_eq {x y : E} (hx : x ^ N = 1) (hy : y ^ N = 1)
    (h : x ⊗ₜ[C] (1 : K) = y ⊗ₜ 1) : x = y := by
  have hN' : IsUnit (N : E) := by simpa using hN.map (algebraMap C E)
  refine eq_of_pow_eq_one_of_sub_mem_jacobson hN0 hN' hx hy (ker_includeLeft_le_jacobson C K E ?_)
  rw [RingHom.mem_ker, map_sub, sub_eq_zero]
  exact h

/-- Roots of unity of the base change of an integral algebra to a field come from the algebra. -/
theorem exists_pow_eq_one_tmul_eq {z : E ⊗[C] K} (hz : z ^ N = 1) :
    ∃ x : E, x ^ N = 1 ∧ x ⊗ₜ[C] (1 : K) = z := by
  have := of_isIntegral C E
  have hN' : IsUnit (N : E) := by simpa using hN.map (algebraMap C E)
  obtain ⟨q, _⟩ := ExpChar.exists K
  obtain ⟨n, x, hx⟩ := exists_pow_expChar_pow_eq_tmul C K E q z
  have hcop : (q ^ n).Coprime N := by
    refine Nat.Coprime.pow_left n ?_
    rcases ‹ExpChar K q› with _ | hq
    · exact Nat.coprime_one_left N
    · refine (hq.coprime_iff_not_dvd).2 fun h => ?_
      have hK : IsUnit (N : K) := by simpa using hN.map (algebraMap C K)
      exact hK.ne_zero ((CharP.cast_eq_zero_iff K q N).2 h)
  obtain ⟨M, hM⟩ := exists_pow_eq_self_of_coprime
    (hcop.coprime_dvd_right (orderOf_dvd_of_pow_eq_one hz))
  rw [hx, Algebra.TensorProduct.tmul_pow, one_pow] at hM
  have hxN : (x ^ M) ^ N - 1 ∈ RingHom.ker (Algebra.TensorProduct.includeLeft (R := C) (S := C)
      (A := E) (B := K)) := by
    rw [RingHom.mem_ker, map_sub, map_pow, map_one]
    have : Algebra.TensorProduct.includeLeft (R := C) (S := C) (A := E) (B := K) (x ^ M) = z := hM
    rw [this, hz, sub_self]
  obtain ⟨y, hy, hyx⟩ := exists_pow_eq_one_sub_mem E hN0 hN' (ker_includeLeft_le_jacobson C K E) hxN
  refine ⟨y, hy, ?_⟩
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hyx
  exact hyx.trans hM

end HasEtaleSections

end StatementNotions
