/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Monomial
import Canon.Lemmas.MainEquivalence.Nilpotency.TangentMatrix

/-!
# The matrix of a tangent vector and the roots

A tangent vector at the unit of a split reductive group acts on a representation by a matrix. In a
basis of weight vectors this matrix is the sum of a diagonal one, given by an additive map on the
characters, and of multiples of the matrices of the root vectors.

## Main definitions

* `HopfAlgebra.tangentCompose`: the composite of a tangent vector with a linear map.
* `HopfAlgebra.WeightRep.rootMat`: the matrices of the root vectors.

## Main results

* `HopfAlgebra.WeightRep.exists_tangentMat_eq`: the decomposition by the roots.
-/

noncomputable section

open Matrix TrivSqZeroExt

universe u

namespace HopfAlgebra

/-- The composite of a tangent vector with a linear map of algebras. -/
def tangentCompose {k H R S : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing R]
    [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₗ[k] S) (v : tangentSpace k H R) :
    tangentSpace k H S :=
  ⟨f ∘ₗ (v : H →ₗ[k] R), fun a b ↦ by
    rw [LinearMap.comp_apply, v.2 a b, mul_comm ((v : H →ₗ[k] R) a), ← Algebra.smul_def,
      ← Algebra.smul_def, map_add, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def,
      mul_comm (algebraMap k S (Coalgebra.counit b))]
    rfl⟩

namespace WeightRep

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {X : Type*} [AddCommGroup X]
  {T : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ} (V : WeightRep T n) {R : Type*} [CommRing R]
  [Algebra k R]

/-- The matrix of the composite of a tangent vector with a linear map. -/
theorem tangentMat_tangentCompose {S : Type*} [CommRing S] [Algebra k S] (f : R →ₗ[k] S)
    (v : tangentSpace k H R) : V.tangentMat (tangentCompose f v) = (V.tangentMat v).map f := rfl

/-- The matrix of the point of a tangent vector. -/
theorem mat_tangentPoint (v : tangentSpace k H R) :
    V.mat (tangentPoint v) = 1 + (V.tangentMat v).map inr := by
  ext i j
  · change ((tangentPoint v).toAlgHom (V.c i j)).fst = _
    rw [toAlgHom_tangentPoint, fst_tangentAlgHom, V.isComatrix.2]
    by_cases h : i = j <;> simp [h]
  · change ((tangentPoint v).toAlgHom (V.c i j)).snd = _
    rw [toAlgHom_tangentPoint, snd_tangentAlgHom]
    by_cases h : i = j <;> simp [h, tangentMat]

/-- The adjoint action is conjugation of matrices. -/
theorem tangentMat_tangentAdjoint_mul (g : Points k H R) (v : tangentSpace k H R) :
    V.tangentMat (tangentAdjoint g v) * V.mat g = V.mat g * V.tangentMat v := by
  rw [tangentMat_tangentAdjoint, mul_assoc, mat_inv_mul, mul_one]

end

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι X Y : Type*} [AddCommGroup X]
  [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n) {R : Type*}
  [CommRing R] [Algebra k R]

/-- The matrix of the root vector of a root homomorphism. -/
def rootMat (p : ι) : Matrix (Fin n) (Fin n) k :=
  of fun i j ↦ (D.root p (V.c i j)).coeff 1

/-- Root vectors raise the weight by the root. -/
theorem sub_eq_root_of_rootMat_ne_zero [NeZero (2 : k)] {p : ι} {i j : Fin n}
    (h : V.rootMat p i j ≠ 0) : V.χ i - V.χ j = D.P.root p := by
  obtain ⟨P, hP, hχ, -⟩ := V.exists_mat_x p i j
  have h1 : D.root p (V.c i j) = P :=
    (Polynomial.aeval_X_left_apply _).symm.trans ((hP (Polynomial k) Polynomial.X).trans
      (Polynomial.aeval_X_left_apply P))
  simpa using hχ 1 (by rwa [← h1])

/-- The matrix of a root point, up to terms of order two in the parameter. -/
theorem exists_mat_x_eq (p : ι) (r : R) : ∃ B : Matrix (Fin n) (Fin n) R,
    V.mat (D.x p r) = 1 + r • ((V.rootMat p).map (algebraMap k R) + r • B) := by
  refine ⟨of fun i j ↦ Polynomial.aeval r (D.root p (V.c i j)).divX.divX, ?_⟩
  ext i j
  have h0 : algebraMap k R ((D.root p (V.c i j)).coeff 0) = (1 : Matrix (Fin n) (Fin n) R) i j := by
    have h : Polynomial.aeval (0 : k) (D.root p (V.c i j)) = (1 : Matrix (Fin n) (Fin n) k) i j :=
      congrArg (fun A ↦ A i j) ((congrArg V.mat (D.x_zero (R := k) p)).trans V.mat_one)
    rw [Polynomial.coeff_zero_eq_aeval_zero, h, one_apply, one_apply]
    split_ifs <;> simp
  change Polynomial.aeval r (D.root p (V.c i j)) = _
  conv_lhs => rw [← Polynomial.divX_mul_X_add (D.root p (V.c i j)),
    ← Polynomial.divX_mul_X_add (D.root p (V.c i j)).divX]
  simp [h0, rootMat, Polynomial.coeff_divX]
  ring

/-- The matrix of a root vector. -/
theorem tangentMat_rootTangent (p : ι) : V.tangentMat ((D.isRootHom p).rootTangent R) =
    (V.rootMat p).map (algebraMap k R) := by
  have h := V.mat_tangentPoint ((D.isRootHom p).rootTangent R)
  obtain ⟨B, hB⟩ := V.exists_mat_x_eq p (DualNumber.eps : DualNumber R)
  rw [(D.isRootHom p).tangentPoint_rootTangent] at h
  have h1 := hB.symm.trans h
  ext i j
  have h' := congrArg (fun A ↦ (A i j).snd) h1
  by_cases hij : i = j <;> simpa [hij, algebraMap_eq_inl'] using h'.symm

/-- The matrix of a tangent vector of the torus. -/
theorem tangentMat_torusTangent (s : X →+ R) : V.tangentMat (torusTangent D.torus s) =
    diagonal fun i ↦ s (V.χ i) := by
  have h := V.mat_tangentPoint (torusTangent D.torus s)
  rw [tangentPoint_torusTangent] at h
  have h1 := (V.mat_tor (dualCharacter s)).symm.trans h
  ext i j
  have h' := congrArg (fun A ↦ (A i j).snd) h1
  by_cases hij : i = j
  · subst hij
    simpa using h'.symm
  · simpa [hij] using h'.symm

/-- The matrix of a sum of root vectors. -/
theorem tangentMat_bigCellTangent [Fintype ι] (s : X →+ R) (a : ι → R) :
    V.tangentMat (bigCellTangent D.isRootHom (s, a)) =
      diagonal (fun i ↦ s (V.χ i)) + ∑ p, a p • (V.rootMat p).map (algebraMap k R) := by
  rw [bigCellTangent_apply, map_add, map_sum, tangentMat_torusTangent]
  simp only [map_smul, tangentMat_rootTangent]

/-- **The decomposition by the roots**: the matrix of a tangent vector is the sum of a diagonal one,
given by an additive map on the characters, and of multiples of the matrices of the root vectors. -/
theorem exists_tangentMat_eq [Fintype ι] (v : tangentSpace k H R) : ∃ (s : X →+ R) (a : ι → R),
    V.tangentMat v = diagonal (fun i ↦ s (V.χ i)) +
      ∑ p, a p • (V.rootMat p).map (algebraMap k R) := by
  obtain ⟨⟨s, a⟩, rfl⟩ := (bigCellTangent_bijective D.isRootHom D.lneg_nodup D.lpos_nodup
    D.mem_lneg_iff D.cell).surjective v
  exact ⟨s, a, V.tangentMat_bigCellTangent s a⟩

end WeightRep

end HopfAlgebra
