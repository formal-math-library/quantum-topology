/-
First order deformations of representations with cyclic finite image.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# First order deformations of matrices of finite order

Let `S` be a commutative `ℂ`-algebra with a map `π` to `ℂ` whose kernel has square zero, as the
dual numbers are. A matrix of finite order over `S` is conjugate, by a matrix that is one at the
closed point, to its value there: the average of the products of its powers with the opposite
powers of the value does it. So a representation over `S` whose image consists of the powers of one
matrix of finite order is a trivial deformation of its value at the closed point.

## Main results

* `FarTopology.SkeinFloer.exists_semiconjBy_of_pow_eq_one`: the case of one matrix.
* `FarTopology.SkeinFloer.exists_conj_const_of_forall_mem_zpowers`: the case of a representation
  with cyclic image.
-/

open Matrix
open scoped MatrixGroups

namespace FarTopology.SkeinFloer

variable {S : Type*} [CommRing S] [Algebra ℂ S] (π : S →ₐ[ℂ] ℂ)
  (hπ : ∀ a b : S, π a = 0 → π b = 0 → a * b = 0)

include hπ in
/-- An element not killed at the closed point is a unit. -/
theorem isUnit_of_apply_ne_zero {s : S} (hs : π s ≠ 0) : IsUnit s := by
  have h : IsNilpotent (s - algebraMap ℂ S (π s)) :=
    ⟨2, by rw [pow_two]; exact hπ _ _ (by simp) (by simp)⟩
  simpa using h.isUnit_add_left_of_commute ((Ne.isUnit hs).map (algebraMap ℂ S)) (Commute.all _ _)

include hπ in
/-- An algebra with a map to `ℂ` whose kernel has square zero is local. -/
theorem isLocalRing_of_sq_zero : IsLocalRing S :=
  have : Nontrivial S := π.toRingHom.domain_nontrivial
  .of_isUnit_or_isUnit_one_sub_self fun s =>
    (eq_or_ne (π s) 0).symm.imp (isUnit_of_apply_ne_zero π hπ)
      fun h => isUnit_of_apply_ne_zero π hπ (by simp [h])

include hπ in
/-- **A matrix of finite order is conjugate to its value at the closed point**, by a matrix which
is one there. -/
theorem exists_semiconjBy_of_pow_eq_one {n : Type*} [Fintype n] [DecidableEq n] {A : GL n S}
    {N : ℕ} (hN : N ≠ 0) (hA : A ^ N = 1) :
    ∃ Q : GL n S, GeneralLinearGroup.map π.toRingHom Q = 1 ∧
      SemiconjBy Q (GeneralLinearGroup.map ((algebraMap ℂ S).comp π.toRingHom) A) A := by
  set C : GL n S := GeneralLinearGroup.map ((algebraMap ℂ S).comp π.toRingHom) A with hCdef
  have hC : C ^ N = 1 := by rw [hCdef, ← map_pow, hA, map_one]
  set f : ℕ → Matrix n n S := fun k => ((A ^ k * (C⁻¹) ^ k : GL n S) : Matrix n n S) with hf
  set T : Matrix n n S := ∑ k ∈ Finset.range N, f k with hT
  have hπC : GeneralLinearGroup.map π.toRingHom C = GeneralLinearGroup.map π.toRingHom A := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    simp [hCdef, GeneralLinearGroup.map_apply]
  have hπf : ∀ k, π.toRingHom.mapMatrix (f k) = 1 := fun k => by
    have h : GeneralLinearGroup.map π.toRingHom (A ^ k * (C⁻¹) ^ k) = 1 := by
      rw [map_mul, map_pow, map_pow, map_inv, hπC, inv_pow, mul_inv_cancel]
    exact congrArg Units.val h
  have hπT : π.toRingHom.mapMatrix T = (N : ℂ) • (1 : Matrix n n ℂ) := by
    rw [hT, map_sum, Finset.sum_congr rfl fun k _ => hπf k, Finset.sum_const, Finset.card_range,
      Nat.cast_smul_eq_nsmul]
  have hshift : ∀ k, (A : Matrix n n S) * f k = f (k + 1) * (C : Matrix n n S) := fun k => by
    simp only [hf, ← Units.val_mul]
    refine congrArg Units.val ?_
    rw [pow_succ' A, pow_succ C⁻¹]
    group
  have hperiod : f N = f 0 := by simp only [hf, inv_pow, hA, hC, pow_zero]
  have hAT : (A : Matrix n n S) * T = T * (C : Matrix n n S) := by
    rw [hT, Finset.mul_sum, Finset.sum_congr rfl fun k _ => hshift k, ← Finset.sum_mul]
    congr 1
    have h := (Finset.sum_range_succ' f N).symm.trans (Finset.sum_range_succ f N)
    rw [hperiod] at h
    exact add_right_cancel h
  set T' : Matrix n n S := algebraMap ℂ S ((N : ℂ)⁻¹) • T with hT'
  have hπT' : π.toRingHom.mapMatrix T' = 1 := by
    ext i j
    have h := congrFun (congrFun hπT i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
    simp [hT', h, hN]
  have hdet : IsUnit T'.det := isUnit_of_apply_ne_zero π hπ <| by
    have h : π.toRingHom T'.det = 1 := by rw [RingHom.map_det, hπT', det_one]
    simpa using h.trans_ne one_ne_zero
  refine ⟨nonsingInvUnit T' hdet, Units.ext ?_, Units.ext ?_⟩
  · exact hπT'
  · show T' * (C : Matrix n n S) = (A : Matrix n n S) * T'
    rw [hT', smul_mul_assoc, mul_smul_comm, hAT]

variable {Γ : Type*} [Group Γ]

include hπ in
/-- **A deformation with cyclic finite image is trivial**: a representation over `S` whose values
are powers of one of them, which has finite order, is conjugate to its value at the closed point
by a matrix that is one there. -/
theorem exists_conj_const_of_forall_mem_zpowers (σ : Γ →* SL(2, S)) {m : Γ} {N : ℕ} (hN : N ≠ 0)
    (hm : σ m ^ N = 1) (hgen : ∀ γ, σ γ ∈ Subgroup.zpowers (σ m)) :
    ∃ Q : GL (Fin 2) S, (Q : Matrix (Fin 2) (Fin 2) S).map π = 1 ∧
      ∀ γ, (σ γ : Matrix (Fin 2) (Fin 2) S) * (Q : Matrix (Fin 2) (Fin 2) S) =
        (Q : Matrix (Fin 2) (Fin 2) S) *
          (σ γ : Matrix (Fin 2) (Fin 2) S).map (fun s => algebraMap ℂ S (π s)) := by
  obtain ⟨Q, hQ1, hQ⟩ := exists_semiconjBy_of_pow_eq_one π hπ (A := SpecialLinearGroup.toGL (σ m))
    hN (by rw [← map_pow, hm, map_one])
  refine ⟨Q, congrArg Units.val hQ1, fun γ => ?_⟩
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (hgen γ)
  have h := hQ.zpow_right j
  rw [← map_zpow, ← map_zpow, hj] at h
  exact (congrArg Units.val h).symm

end FarTopology.SkeinFloer
