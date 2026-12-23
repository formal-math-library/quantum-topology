/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MainEquivalence.Nilpotency.RootDecomposition
import Canon.Lemmas.MainEquivalence.Nilpotency.TraceForm
import Canon.Lemmas.MainEquivalence.Regular.BorelTangent

/-!
# The trace form in coordinates

The trace form of a generating representation of a reductive group pairs the coordinate at a root
with the one at the opposite root.

## Main result

* `HopfAlgebra.IsReductive.exists_trace_eq_sum`
-/

noncomputable section

open Matrix

universe u

namespace HopfAlgebra

variable {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι Y : Type*} [AddCommGroup Λ]
  [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {n : ℕ}

/-- The product of the matrices of two root vectors has no trace, if the roots are not opposite. -/
theorem WeightRep.trace_rootMat_mul_rootMat [NeZero (2 : k)] (V : WeightRep D.torus n) {p q : ι}
    (h : p ≠ D.P.reflectionPerm q q) : (V.rootMat p * V.rootMat q).trace = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [diag_apply, mul_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_contra h0
  have h1 := V.sub_eq_root_of_rootMat_ne_zero (left_ne_zero_of_mul h0)
  have h2 := V.sub_eq_root_of_rootMat_ne_zero (right_ne_zero_of_mul h0)
  refine h (D.P.root.injective ?_)
  rw [← h1, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, ← h2, neg_sub]

/-- The product of the matrix of a root vector and a diagonal matrix has no trace. -/
theorem WeightRep.trace_rootMat_mul_diagonal [NeZero (2 : k)] (V : WeightRep D.torus n) (p : ι)
    {R : Type*} [CommRing R] [Algebra k R] (d : Fin n → R) :
    ((V.rootMat p).map (algebraMap k R) * diagonal d).trace = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [diag_apply, mul_diagonal, map_apply]
  by_cases h : V.rootMat p i i = 0
  · rw [h, map_zero, zero_mul]
  · have h1 := V.sub_eq_root_of_rootMat_ne_zero h
    rw [sub_self] at h1
    exact (D.P.ne_zero p h1.symm).elim

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Fintype ι]

/-- **The trace form in coordinates**: it pairs the coordinates at opposite roots. -/
theorem IsReductive.exists_trace_eq_sum (hG : IsReductive k H) {V : WeightRep D.torus n}
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ V.c p.1 p.2) = ⊤) :
    ∃ κ : ι → k, (∀ i, κ i ≠ 0) ∧ ∀ {R : Type u} [CommRing R] [Algebra k R] (a a' : ι → R)
      (c : Λ →+ R), (V.tangentMat (bigCellTangent D.isRootHom (0, a)) *
        V.tangentMat (bigCellTangent D.isRootHom (c, a'))).trace =
          ∑ i, algebraMap k R (κ i) * a (D.P.reflectionPerm i i) * a' i := by
  classical
  have key {R : Type u} [CommRing R] [Algebra k R] (a a' : ι → R) (c : Λ →+ R) :
      (V.tangentMat (bigCellTangent D.isRootHom (0, a)) *
        V.tangentMat (bigCellTangent D.isRootHom (c, a'))).trace =
          ∑ i, algebraMap k R (V.rootMat (D.P.reflectionPerm i i) * V.rootMat i).trace *
            a (D.P.reflectionPerm i i) * a' i := by
    have h (p q : ι) : ((V.rootMat p).map (algebraMap k R) *
        (V.rootMat q).map (algebraMap k R)).trace =
          algebraMap k R (V.rootMat p * V.rootMat q).trace := by
      rw [← Matrix.map_mul]
      exact (AddMonoidHom.map_trace (algebraMap k R : k →+ R) _).symm
    have h0 : diagonal (fun i ↦ (0 : Λ →+ R) (V.χ i)) = 0 := diagonal_zero
    rw [V.tangentMat_bigCellTangent, V.tangentMat_bigCellTangent, h0, zero_add, Finset.sum_mul,
      trace_sum]
    simp only [Matrix.smul_mul, trace_smul, mul_add, trace_add, V.trace_rootMat_mul_diagonal,
      zero_add, Finset.mul_sum, trace_sum, Matrix.mul_smul, h, smul_eq_mul, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (D.P.reflectionPerm i i) (fun p _ hp ↦ by
      rw [V.trace_rootMat_mul_rootMat hp, map_zero, mul_zero, mul_zero]) (by simp)]
    ring
  refine ⟨fun i ↦ (V.rootMat (D.P.reflectionPerm i i) * V.rootMat i).trace, fun i hi ↦ ?_, key⟩
  change (V.rootMat (D.P.reflectionPerm i i) * V.rootMat i).trace = 0 at hi
  have hinj : ∀ j, D.P.reflectionPerm j j = D.P.reflectionPerm i i → j = i := fun j hj ↦ by
    have h := congrArg D.P.root hj
    simp only [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, neg_inj] at h
    exact D.P.root.injective h
  have h := hG.eq_zero_of_forall_trace hV (v := bigCellTangent D.isRootHom
    ((0 : Λ →+ k), Pi.single (D.P.reflectionPerm i i) 1)) fun w ↦ by
      obtain ⟨c, a, rfl⟩ := D.exists_bigCellTangent_eq w
      rw [key, Finset.sum_eq_zero fun j _ ↦ ?_]
      by_cases hj : D.P.reflectionPerm j j = D.P.reflectionPerm i i
      · rw [hinj j hj, hi, map_zero, zero_mul, zero_mul]
      · rw [Pi.single_eq_of_ne hj, mul_zero, zero_mul]
  have h1 := congrArg (fun p ↦ p.2 (D.P.reflectionPerm i i))
    (D.bigCellTangent_injective (h.trans (map_zero _).symm))
  simp at h1

end HopfAlgebra
