import Canon.Lemmas.MainEquivalence.Regular.TorusConjugates

/-!
# Points with unipotent matrices

A point of a reductive group whose matrix in a faithful representation is the identity, up to terms
that raise the level of the weights, is a product of root elements of positive roots: it moves a
regular vector of the torus as such a product does, and only points that keep the level fix this
vector.

## Main results

* `HopfAlgebra.WeightRep.mem_rootSubgroup_of_mat_sub_one_mem`
-/

noncomputable section

universe u

open Matrix

namespace Matrix

variable {ν R : Type*} [CommRing R] [Fintype ν] [DecidableEq ν] {g : ν → ℤ} {A B : Matrix ν ν R}

/-- The inverse of a matrix that is the identity up to terms that raise a grading does not lower the
grading. -/
theorem mem_raising_zero_of_mul_eq_one (hA : A - 1 ∈ raising R g 1) (h : A * B = 1) :
    B ∈ raising R g 0 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ i j, -(m : ℤ) ≤ g i - g j := by
    obtain ⟨m, hm⟩ := (Set.finite_range fun p : ν × ν ↦ (g p.2 - g p.1).toNat).bddAbove
    exact ⟨m, fun i j ↦ by have h : (g j - g i).toNat ≤ m := hm ⟨(i, j), rfl⟩; omega⟩
  have key (d : ℕ) : B ∈ raising R g (-(d : ℤ)) → B ∈ raising R g 0 := by
    induction d with
    | zero => exact fun h ↦ by simpa using h
    | succ d ih =>
      refine fun hB ↦ ih ?_
      have h₁ : B = 1 - (A - 1) * B := by rw [sub_mul, h, one_mul, sub_sub_cancel]
      rw [h₁]
      refine sub_mem (raising_anti (by omega) one_mem_raising) (raising_anti ?_
        (mul_mem_raising hA hB))
      push_cast
      omega
  exact key m fun i j _ ↦ hm i j

end Matrix

namespace HopfAlgebra.WeightRep

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] [Fintype ι] {D : CellDatum k H ι X Y} {R : Type u} [CommRing R]
  [Algebra k R] {n : ℕ} (V : WeightRep D.torus n) (b : D.P.Base)

/-- **Points with unipotent matrices** are products of root elements. -/
theorem mem_rootSubgroup_of_mat_sub_one_mem {u : Points k H R}
    (hu : V.mat u - 1 ∈ raising R (V.level b) 1) : u ∈ D.rootSubgroup {i | b.IsPos i} := by
  let s : X →+ R := (Int.castAddHom R).comp (D.level b)
  have hunit (m : ℤ) (hm : m ≠ 0) : IsUnit (m : R) := by
    have h := (isUnit_iff_ne_zero.2 (Int.cast_ne_zero (α := k).2 hm)).map (algebraMap k R)
    rwa [map_intCast] at h
  let t := torusTangent D.torus s
  have ht : V.tangentMat t = diagonal fun i ↦ (V.level b i : R) := V.tangentMat_torusTangent s
  have ht₀ : V.tangentMat t ∈ raising R (V.level b) 0 := fun i j h ↦ by
    rw [ht] at h
    obtain rfl : i = j := of_not_not fun h₀ ↦ h (diagonal_apply_ne _ h₀)
    rw [sub_self]
  -- a product of root elements that moves the vector in the same way
  have hv : V.tangentMat (tangentAdjoint u t + (-1 : R) • t) ∈ raising R (V.level b) 1 := by
    have h₁ : V.mat u * V.tangentMat t * V.mat u⁻¹ + -V.tangentMat t =
        ((V.mat u - 1) * V.tangentMat t - V.tangentMat t * (V.mat u - 1)) * V.mat u⁻¹ := by
      have h₂ : ((V.mat u - 1) * V.tangentMat t - V.tangentMat t * (V.mat u - 1)) * V.mat u⁻¹ =
          V.mat u * V.tangentMat t * V.mat u⁻¹ - V.tangentMat t * (V.mat u * V.mat u⁻¹) := by
        noncomm_ring
      rw [h₂, V.mat_mul_inv, mul_one, sub_eq_add_neg]
    rw [map_add, map_smul, tangentMat_tangentAdjoint, neg_one_smul, h₁]
    have h₃ := mul_mem_raising (sub_mem (mul_mem_raising hu ht₀)
      (raising_anti (by norm_num) (mul_mem_raising ht₀ hu)))
      (mem_raising_zero_of_mul_eq_one hu (V.mat_mul_inv u))
    simpa using h₃
  obtain ⟨q, hq, h⟩ := V.exists_tangentAdjoint_torusTangent_eq b (s := s) (fun p hp ↦ by
    have hp : 0 < b.height p := hp
    have h := hunit (2 * b.height p) (by omega)
    rwa [← D.level_root] at h) hv
  have h₁ : tangentAdjoint (q⁻¹ * u) t = t := by
    rw [tangentAdjoint_mul, LinearMap.comp_apply,
      show tangentAdjoint u t = tangentAdjoint q t from (h.trans (by module)).symm,
      ← LinearMap.comp_apply, ← tangentAdjoint_mul, inv_mul_cancel, tangentAdjoint_one,
      LinearMap.id_apply]
  -- so they differ by a point that fixes the vector
  have h₂ : V.mat (q⁻¹ * u) - 1 ∈ raising R (V.level b) 1 := by
    have h₃ : V.mat (q⁻¹ * u) - 1 = (V.mat q⁻¹ - 1) * V.mat u + (V.mat u - 1) := by
      rw [V.mat_mul]
      noncomm_ring
    have h₄ : V.mat u ∈ raising R (V.level b) 0 := by
      rw [← sub_add_cancel (V.mat u) 1]
      exact add_mem (raising_anti (by norm_num) hu) one_mem_raising
    rw [h₃]
    exact add_mem (raising_anti (by norm_num)
      (mul_mem_raising (V.mat_sub_one_mem b (inv_mem hq)) h₄)) hu
  have h₃ : V.mat (q⁻¹ * u) = V.mat 1 := by
    refine (sub_eq_zero.1 (Matrix.ext fun i j ↦ ?_)).trans V.mat_one.symm
    by_contra h₀
    have hlt := h₂ i j h₀
    have hij : i ≠ j := by
      rintro rfl
      omega
    have h₄ := congrFun (congrFun (V.tangentMat_tangentAdjoint_mul (q⁻¹ * u) t) i) j
    rw [h₁, ht, diagonal_mul, mul_diagonal, mul_comm, ← sub_eq_zero, ← mul_sub,
      ← Int.cast_sub] at h₄
    refine h₀ ?_
    rw [Matrix.sub_apply, one_apply_ne hij, sub_zero]
    exact (hunit _ (by omega)).mul_left_eq_zero.1 h₄
  exact inv_mul_eq_one.1 (V.ext_mat h₃) ▸ hq

end HopfAlgebra.WeightRep
