import Canon.Lemmas.SharedLemmas.Switch.TrigonometricRMatrix.Tensor
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Laurent polynomials of operators

An entire family `K` of operators that is a Laurent polynomial in `exp (u / N)` and that an
automorphism moves along the period is the numerator of the kernel of a family on a periodic
grading: the grading is by the eigenspaces of the automorphism, and the operators of the family are
the partial sums of the coefficients.

## Main results

* `SharedLemmas.Trigonometric.exists_loopKernel_eq_of_laurent`: the family.
-/

noncomputable section

open Module Module.End TensorProduct LieAlgebra LieAlgebra.BelavinDrinfeld
open Complex Filter Topology Set

namespace SharedLemmas.Trigonometric

attribute [local instance] basisNormedAddCommGroup basisNormedSpace

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]

/-- An entire family `K` of operators that is a Laurent polynomial in `exp (u / N)`, with value `1`
at the origin, and that an automorphism `A` commuting with it moves along the period, is the
numerator of the kernel of a family on the eigenspaces of `A`. -/
theorem exists_loopKernel_eq_of_laurent (A : g ≃ₗ⁅ℂ⁆ g) {N : ℕ} (hN : N ≠ 0)
    {K : ℂ → Module.End ℂ g} (Q : ℤ →₀ Module.End ℂ g)
    (hK : ∀ u, K u = ∑ j ∈ Q.support, loopExp N j u • Q j) (h1 : K 0 = 1)
    (hA : ∀ u x, K (u + 2 * Real.pi * I) x = A (K u x)) (hA' : ∀ u x, K u (A x) = A (K u x)) :
    (A : g →ₗ[ℂ] g) ^ N = 1 ∧ ∃ (V : ℤ → Submodule ℂ g) (F : ℤ → Module.End ℂ g) (D : ℕ),
      (∀ x, A x = x ↔ x ∈ V 0) ∧ IsPeriodicGrading (killingForm ℂ g) N V ∧
      (∀ {n : ℤ} {x : g}, x ∈ V n → F n x ∈ V n) ∧
      (∀ (n : ℤ) (x : g), x ∈ V n → ((D : ℤ) < n → F n x = x) ∧ (n < -(D : ℤ) → F n x = 0)) ∧
      ∀ u, exp u ≠ 1 → loopKernel N V F u = (exp u - 1)⁻¹ • K u := by
  have hζ := Complex.isPrimitiveRoot_exp N hN
  set ζ := exp (2 * Real.pi * I / N)
  have hζ0 : ζ ≠ 0 := exp_ne_zero _
  -- the coefficients are determined by the values
  have hind : ∀ C : ℤ → g, (∀ j ∉ Q.support, C j = 0) →
      (∀ u, ∑ j ∈ Q.support, loopExp N j u • C j = 0) → ∀ j, C j = 0 := fun C hC h j ↦
    (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ ↦ eq_zero_of_hasSum_loopExp hN
      (c := fun j ↦ φ (C j)) (fun u _ ↦ by
        have h0 := congrArg φ (h u)
        rw [map_sum, map_zero] at h0
        refine h0 ▸ (hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_).congr_fun fun j ↦ ?_
        · rw [hC j hj, smul_zero, map_zero]
        · rw [map_smul, smul_eq_mul]) j
  have hQ0 : ∀ j ∉ Q.support, Q j = 0 := fun j hj ↦ Finsupp.notMem_support_iff.1 hj
  have hQ : ∀ j x, A (Q j x) = ζ ^ j • Q j x := fun j x ↦ sub_eq_zero.1 (hind
    (fun j ↦ A (Q j x) - ζ ^ j • Q j x) (fun j hj ↦ by simp [hQ0 j hj]) (fun u ↦ by
      have h := hA u x
      simp only [hK, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, loopExp_add_arg,
        mul_smul] at h
      simp only [smul_sub, Finset.sum_sub_distrib, ← h, sub_eq_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 2
      rw [loopExp, ← exp_int_mul]
      ring_nf) j)
  have hQ' : ∀ j x, Q j (A x) = ζ ^ j • Q j x := fun j x ↦ (sub_eq_zero.1 (hind
    (fun j ↦ Q j (A x) - A (Q j x)) (fun j hj ↦ by simp [hQ0 j hj]) (fun u ↦ by
      have h := hA' u x
      simp only [hK, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul] at h
      simp only [smul_sub, Finset.sum_sub_distrib, ← h, sub_self]) j)).trans (hQ j x)
  replace h1 : ∑ j ∈ Q.support, Q j = 1 := by simpa [hK, loopExp] using h1
  have hsum : ∀ x, ∑ j ∈ Q.support, Q j x = x := fun x ↦ by
    simpa using LinearMap.congr_fun h1 x
  have hpow : ∀ (k : ℕ) j x, ((A : g →ₗ[ℂ] g) ^ k) (Q j x) = (ζ ^ j) ^ k • Q j x := fun k j x ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, pow_succ, mul_smul]
      exact congrArg _ (hQ j x)
  let V : ℤ → Submodule ℂ g := fun n ↦ eigenspace (A : g →ₗ[ℂ] g) (ζ ^ n)
  have hVA : ∀ {n x}, x ∈ V n ↔ A x = ζ ^ n • x := mem_eigenspace_iff
  have hV : IsPeriodicGrading (killingForm ℂ g) N V := by
    refine ⟨hN, fun n ↦ ?_, ?_, fun {m n x y} hx hy ↦ ?_, fun {m n x y} hd hx hy ↦ ?_⟩
    · simp only [V, zpow_add₀ hζ0, zpow_natCast, hζ.pow_eq_one, mul_one]
    · refine eq_top_iff.2 fun x _ ↦ hsum x ▸ sum_mem fun j _ ↦ Submodule.mem_iSup_of_mem j ?_
      exact hVA.2 (hQ j x)
    · rw [hVA] at hx hy ⊢
      rw [LieEquiv.map_lie, hx, hy, smul_lie, lie_smul, smul_smul, zpow_add₀ hζ0]
    · rw [hVA] at hx hy
      have h := killingForm_of_equiv_apply A x y
      rw [hx, hy, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        ← zpow_add₀ hζ0, add_comm] at h
      by_contra h0
      exact hd ((hζ.zpow_eq_one_iff_dvd _).1 (mul_right_cancel₀ h0 (h.trans (one_mul _).symm)))
  have hB := IsKilling.killingForm_nondegenerate ℂ g
  -- the coefficients respect the grading
  have hQV : ∀ {j m : ℤ} {x}, x ∈ V m → ¬(N : ℤ) ∣ j - m → Q j x = 0 := fun {j m x} hx hd ↦ by
    by_contra h0
    have h := hQ' j x
    rw [hVA.1 hx, map_smul] at h
    refine hd ((hζ.zpow_eq_one_iff_dvd _).1 ?_)
    rw [zpow_sub₀ hζ0, ← smul_left_injective ℂ h0 h, div_self (zpow_ne_zero _ hζ0)]
  let F : ℤ → Module.End ℂ g := fun n ↦ ∑ j ∈ Q.support with j ≤ n, Q j
  obtain ⟨D, hD⟩ : ∃ D : ℕ, ∀ j ∈ Q.support, j.natAbs ≤ D :=
    ⟨Q.support.sup Int.natAbs, fun j hj ↦ Finset.le_sup hj⟩
  have hFD : ∀ (n : ℤ) (x : g), x ∈ V n →
      ((D : ℤ) < n → F n x = x) ∧ (n < -(D : ℤ) → F n x = 0) := fun n x _ ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simp only [F]
      rw [Finset.filter_true_of_mem fun j hj ↦ by have := hD j hj; omega, h1, Module.End.one_apply]
    · simp only [F]
      rw [Finset.filter_false_of_mem fun j hj ↦ by have := hD j hj; omega, Finset.sum_empty,
        LinearMap.zero_apply]
  refine ⟨LinearMap.ext fun x ↦ ?_, V, F, D, fun x ↦ by rw [hVA, zpow_zero, one_smul], hV,
    fun {n x} hx ↦ ?_, hFD, fun u hu ↦ ?_⟩
  · conv_lhs => rw [← hsum x]
    rw [map_sum, Module.End.one_apply]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (hsum x)
    rw [hpow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow,
      one_smul]
  · rw [LinearMap.sum_apply]
    refine sum_mem fun j _ ↦ ?_
    by_cases hd : (N : ℤ) ∣ j - n
    · exact hV.eq_of_dvd hd ▸ hVA.2 (hQ j x)
    · rw [hQV hx hd]
      exact zero_mem _
  have key : ∀ n η, F n (gradingProj N V n η) - F (n - N) (gradingProj N V n η) = Q n η :=
    fun n η ↦ by
      refine LinearMap.congr_fun (hV.hom_ext (f := (F n - F (n - N)) ∘ₗ gradingProj N V n)
        (f' := Q n) fun m x hx ↦ ?_) η
      rw [LinearMap.comp_apply, hV.gradingProj_apply hB hx]
      split_ifs with hd
      · have h : ∀ j ∈ Q.support, (if j ≤ n then Q j x else 0) - (if j ≤ n - N then Q j x else 0) =
            if j = n then Q n x else 0 := fun j _ ↦ by
          by_cases hj : (N : ℤ) ∣ j - m
          · obtain ⟨k, hk⟩ : (N : ℤ) ∣ j - n := by simpa using dvd_add hj hd
            have hN' : (0 : ℤ) < N := by omega
            rcases lt_trichotomy k 0 with h | rfl | h
            · have : (N : ℤ) * k ≤ N * (-1) := mul_le_mul_of_nonneg_left (by omega) hN'.le
              rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), sub_self]
            · obtain rfl : j = n := by omega
              rw [if_pos le_rfl, if_neg (by omega), if_pos rfl, sub_zero]
            · have : (0 : ℤ) < N * k := mul_pos hN' h
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), sub_self]
          · have hj' : j ≠ n := fun h ↦ hj (dvd_sub_comm.1 (h ▸ hd))
            simp [hQV hx hj, hj']
        simp only [F, LinearMap.sub_apply, LinearMap.sum_apply, Finset.sum_filter,
          apply_ite (fun f : Module.End ℂ g ↦ f x), LinearMap.zero_apply]
        rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl h]
        simp +contextual
      · rw [map_zero, hQV hx fun h ↦ hd ((dvd_sub_comm).1 h)]
  rw [← inv_smul_smul₀ (sub_ne_zero.2 hu) (loopKernel N V F u), ← loopNumerator_eq_smul hu, hK]
  congr 1
  have hd : ∀ φ : Dual ℂ (Module.End ℂ g), Differentiable ℂ fun u ↦
      φ (loopNumerator N V F u - ∑ j ∈ Q.support, loopExp N j u • Q j) := fun φ ↦ by
    simp only [loopNumerator, loopPrincipal, loopTail_eq_sum hFD, map_sub, map_sum, map_smul,
      smul_eq_mul]
    have := fun n ↦ differentiable_loopExp (N := N) n
    fun_prop
  refine sub_eq_zero.1 (eq_zero_of_eventually (z₀ := -1)
    (f := fun u ↦ loopNumerator N V F u - ∑ j ∈ Q.support, loopExp N j u • Q j)
    (fun φ v _ ↦ ((hd φ).analyticAt v).meromorphicAt) ?_ fun φ ↦ (hd φ).analyticAt u)
  filter_upwards [((continuous_re.tendsto (-1)).eventually_lt_const
    (show (-1 : ℂ).re < 0 by simp)).filter_mono nhdsWithin_le_nhds] with v hv
  refine LinearMap.ext fun η ↦ ?_
  have h := (hasSum_loopKernel_apply hV hB hFD hv η).1
  have hs : HasSum (fun n ↦ loopExp N n v • Q n η) (∑ n ∈ Q.support, loopExp N n v • Q n η) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      rw [Finsupp.notMem_support_iff.1 hn, LinearMap.zero_apply, smul_zero]
  have h2 := hs.unique ((h.sub (((Equiv.subRight (N : ℤ)).hasSum_iff.2 h).const_smul
    (exp v))).congr_fun fun n ↦ ?_)
  · have hv1 : exp v ≠ 1 := fun h ↦ by
      have := norm_exp v
      rw [h, norm_one, eq_comm, Real.exp_eq_one_iff] at this
      exact hv.ne this
    rw [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.zero_apply, loopNumerator_eq_smul hv1]
    simp only [LinearMap.smul_apply, h2]
    module
  · have h := loopExp_mul_period hN n (-1) v
    simp only [mul_neg, mul_one, ← sub_eq_add_neg, zpow_neg, zpow_one] at h
    simp only [Function.comp_apply, Equiv.subRight_apply]
    rw [h, smul_smul, mul_left_comm, mul_inv_cancel₀ (exp_ne_zero v), mul_one, ← smul_sub,
      hV.gradingProj_eq_of_dvd hB (m := n - N) (n := n) (by simp), key]

end SharedLemmas.Trigonometric

end
