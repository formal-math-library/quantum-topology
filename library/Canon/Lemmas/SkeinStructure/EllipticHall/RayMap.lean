/-
Ray maps in the elliptic Hall algebra.
-/
import Canon.EllipticHall.MacdonaldRepresentation
import Canon.Lemmas.SkeinStructure.Interface.HallRepresentation
import Canon.Lemmas.SymmetricFunction.PowerSumPlethysm
import Canon.Lemmas.SymmetricFunction.PowerSumSpecialization
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Maps out of the symmetric functions given on the power sums

Over a field of characteristic `0` the power sums generate the symmetric functions freely, so an
algebra map is the same as a family of commuting values for them.  In particular every vector of
the half plane has exactly one ray map.

## Main results

* `SkeinStructure.existsUnique_algHom_powerSum`: maps given on the power sums.
* `SkeinStructure.existsUnique_isRayMap`: the ray map.
-/

noncomputable section

namespace SkeinStructure

open MvPolynomial SymmetricFunction
open scoped IsMulCommutative

variable {K : Type*} [Field K]

/-- Change of coefficients takes power sums to power sums. -/
theorem map_powerSum_ringHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (j : ℕ) :
    MvPolynomial.map f (powerSum R j) = powerSum S j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => simp [powerSum]
    | succ j =>
      have hc : ∀ a : ℤ, MvPolynomial.map f (complete R a) = complete S a :=
        fun a => by unfold complete; split_ifs <;> simp
      rw [powerSum, powerSum, map_sub, map_mul, map_natCast, hc, map_sum]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [map_mul, hc, ih _ (by omega)])

variable [CharZero K]

/-- The power sums generate the symmetric functions in characteristic `0`. -/
theorem adjoin_powerSum_eq_top :
    Algebra.adjoin K (Set.range fun k : ℕ => powerSum K (k + 1)) = ⊤ := by
  set S := Algebra.adjoin K (Set.range fun k : ℕ => powerSum K (k + 1)) with hS
  have hc : ∀ j : ℕ, complete K (j : ℤ) ∈ S := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j with
      | zero => rw [SymmetricFunction.complete_zero]; exact S.one_mem
      | succ j =>
        have h : ((j + 1 : ℕ) : MvPolynomial ℕ K) * complete K ((j + 1 : ℕ) : ℤ) ∈ S := by
          rw [succ_mul_complete]
          exact S.sum_mem fun i _ => S.mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (ih _ (by omega))
        have hj : ((j + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 j.succ_ne_zero
        rw [← map_natCast (algebraMap K (MvPolynomial ℕ K)), ← Algebra.smul_def] at h
        have h' := S.smul_mem h ((j + 1 : ℕ) : K)⁻¹
        rwa [inv_smul_smul₀ hj] at h'
  rw [eq_top_iff, ← MvPolynomial.adjoin_range_X]
  refine Algebra.adjoin_le (Set.range_subset_iff.2 fun m => ?_)
  have h := hc (m + 1)
  rwa [SymmetricFunction.complete_succ] at h

/-- Maps that agree on the power sums are equal. -/
theorem algHom_ext_powerSum {A : Type*} [Semiring A] [Algebra K A]
    {φ ψ : MvPolynomial ℕ K →ₐ[K] A}
    (h : ∀ k, 0 < k → φ (powerSum K k) = ψ (powerSum K k)) : φ = ψ :=
  AlgHom.ext_of_adjoin_eq_top adjoin_powerSum_eq_top
    (Set.forall_mem_range.2 fun k => h (k + 1) k.succ_pos)

/-- The symmetric functions map to a commutative algebra with any values of the power sums. -/
theorem exists_algHom_powerSum {A : Type*} [CommRing A] [Algebra K A] (p : ℕ → A) :
    ∃ φ : MvPolynomial ℕ K →ₐ[K] A, ∀ k, 0 < k → φ (powerSum K k) = p k := by
  let : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ K)
  have : IsScalarTower ℚ K A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨aeval fun m => completeOfPowerSum p (m + 1), fun k hk => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [← map_powerSum_ringHom (algebraMap ℚ K), aeval_map_algebraMap]
  exact specializePowerSum_apply_powerSum p k

/-- There is exactly one map with given commuting values of the power sums. -/
theorem existsUnique_algHom_powerSum {A : Type*} [Ring A] [Algebra K A] (p : ℕ → A)
    (hp : ∀ i j, 0 < i → 0 < j → Commute (p i) (p j)) :
    ∃! φ : MvPolynomial ℕ K →ₐ[K] A, ∀ k, 0 < k → φ (powerSum K k) = p k := by
  set T : Set A := p '' {k | 0 < k}
  have hT : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a := by
    rintro - ⟨i, hi, rfl⟩ - ⟨j, hj, rfl⟩
    exact hp i j hi hj
  have : IsMulCommutative (Algebra.adjoin K T) := Algebra.isMulCommutative_adjoin K hT
  obtain ⟨ψ, hψ⟩ := exists_algHom_powerSum (K := K) (A := Algebra.adjoin K T) fun k =>
    if hk : 0 < k then ⟨p k, Algebra.subset_adjoin ⟨k, hk, rfl⟩⟩ else 0
  have hφ : ∀ k, 0 < k → (Algebra.adjoin K T).val.comp ψ (powerSum K k) = p k := fun k hk => by
    rw [AlgHom.comp_apply, hψ k hk, dif_pos hk]
    rfl
  exact ⟨_, hφ, fun φ hφ' => algHom_ext_powerSum fun k hk => (hφ' k hk).trans (hφ k hk).symm⟩

open EllipticHall EllipticHall.HallAlgebra

variable {q t : K}

/-- For `q` no root of unity every vector of the half plane has exactly one ray map. -/
theorem existsUnique_isRayMap (hq : ∀ k : ℕ, 0 < k → q ^ k ≠ 1) (c : ℕ → K) (x : Index)
    (hx : 0 ≤ (x : ℤ × ℤ).1) :
    ∃! φ : MvPolynomial ℕ K →ₐ[K] nonnegative q t, IsRayMap c x φ := by
  let w : ℕ → nonnegative q t := fun k =>
    if hk : 0 < k then
      c k • nonnegativeU q t (scale x k hk) (mul_nonneg (Int.natCast_nonneg k) hx)
    else 0
  have hw : ∀ (k : ℕ) (hk : 0 < k), (w k : HallAlgebra q t) = c k • u q t (scale x k hk) :=
    fun k hk => by
      simp only [w, dif_pos hk, Subalgebra.coe_smul]
      exact congrArg (c k • ·) (coe_nonnegativeU hq _ _)
  have hcomm : ∀ i j, 0 < i → 0 < j → Commute (w i) (w j) := by
    intro i j hi hj
    have hd : det (scale x i hi : ℤ × ℤ) (scale x j hj) = 0 := by
      simp [det, scale]
      ring
    have h : Commute (u q t (scale x i hi)) (u q t (scale x j hj)) := by
      have h1 := RingQuot.mkAlgHom_rel K
        (IsHallRelation.collinear (T := hallTerm q t) (scale x i hi) (scale x j hj) hd)
      rw [map_mul, map_mul] at h1
      exact h1
    refine Subtype.ext ?_
    show (w i : HallAlgebra q t) * w j = w j * w i
    rw [hw i hi, hw j hj]
    exact ((h.smul_left (c i)).smul_right (c j)).eq
  obtain ⟨φ, hφ, huniq⟩ := existsUnique_algHom_powerSum (K := K) w hcomm
  exact ⟨φ, isRayMap_of fun k hk => by rw [hφ k hk, hw k hk],
    fun φ' h' => huniq φ' fun k hk => by
      rw [rayMap_powerSum hq h' hk (mul_nonneg (Int.natCast_nonneg k) hx)]
      exact Subtype.ext ((congrArg (c k • ·) (coe_nonnegativeU hq _ _)).trans (hw k hk).symm)⟩

end SkeinStructure

end
