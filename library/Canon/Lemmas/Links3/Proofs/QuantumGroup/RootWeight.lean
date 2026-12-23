import Canon.Bridge.Proofs.QuantumGroup.Formal.Equiv
import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.RootWeight
import Canon.QuantumGroup.RootGrading.SanityParts

/-!
# Weights in the root lattice

An element of `U_√ℏ` has weight `γ` in the root lattice, by its brackets with the Cartan
generators, exactly when it is of degree `γ` for the official grading, which is defined by
products of generators.  The Cartan datum is of finite type, as in the source.

## Main results

* `Published3.Links.RootWeight.isRootWeight_iff`: the comparison.
-/

noncomputable section

namespace Published3.Links.RootWeight

open QuantumGroup Canon.FormalQuantumGroup Bridge.UhFormal

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {C : CartanDatum I}

/-- An element of `U_√ℏ` has weight `γ` if and only if it is of degree `γ` for the grading by the
root lattice. -/
theorem isRootWeight_iff (hC : C.IsFiniteType) (L : Type*) [Field L] (q : Lˣ) {γ : I →₀ ℤ}
    {x : UhB k C (UhSqrt.parameter k)} :
    IsRootWeight C.toOther (scaling k C) γ (single k C x) ↔
      x ∈ (rootGrading k C (UhSqrt.parameter k) L q).1 γ := by
  refine Iff.trans (forall_congr' fun i => ?_)
    (RootGradingParts.mem_gradedPart_iff_of_isFiniteType hC).symm
  have hH : rootLeg C.toOther.a (scaling k C) 0 (H C.toOther.a (scaling k C) i) =
      single k C (UhB.H k C (UhSqrt.parameter k) i) := (legHom_H 0 i).symm
  rw [hH, ← map_mul, ← map_mul, ← map_sub, CartanDatum.coroot_rootLattice_toOther,
    Int.cast_smul_eq_zsmul, ← map_zsmul, EmbeddingLike.apply_eq_iff_eq]
  rfl

end Published3.Links.RootWeight
