import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.RootSpaces

/-!
# The trace form on root vectors

Let `B` be the trace form of a representation `M` of a group with a root decomposition, and let `B`
be nondegenerate.  Root vectors are orthogonal to the torus and to all root vectors but the ones of
the opposite root, and the value at a pair of opposite root vectors is a positive rational number.

## Main results

* `HopfAlgebra.RootDecomposition.traceForm_rootVec_torusLie`,
  `HopfAlgebra.RootDecomposition.traceForm_rootVec_rootVec`: the orthogonality.
* `HopfAlgebra.RootDecomposition.exists_traceForm_rootVec_eq`: the value at opposite roots.
-/

noncomputable section

universe u

open RootPairing LieModule

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

namespace HopfAlgebra

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X}
  (M : FDComod k H)

/-- Weight vectors whose weights are not opposite are orthogonal. -/
theorem traceForm_eq_zero_of_add_ne_zero {α β : X} {ξ η : PointDerivation k H}
    (hξ : ∀ l : X →+ k, ⁅torusLie φ l, ξ⁆ = l α • ξ)
    (hη : ∀ l : X →+ k, ⁅torusLie φ l, η⁆ = l β • η) (h : α + β ≠ 0) :
    traceForm k (PointDerivation k H) M ξ η = 0 := by
  obtain ⟨l, hl⟩ := FDComod.exists_apply_ne (k := k) h
  have key := traceForm_apply_lie_apply k (PointDerivation k H) M ξ (torusLie φ l) η
  rw [hη, ← lie_skew, hξ, map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply, map_smul,
    smul_eq_mul, smul_eq_mul] at key
  rw [map_zero, map_add] at hl
  refine (mul_eq_zero.1 ?_).resolve_left hl
  linear_combination -key

namespace RootDecomposition

variable {ι Y : Type*} [AddCommGroup Y] {R : RootDatum ι X Y} (D : RootDecomposition φ R)

/-- Root vectors are orthogonal to the torus. -/
theorem traceForm_rootVec_torusLie (i : ι) (l : X →+ k) :
    traceForm k (PointDerivation k H) M (D.rootVec i) (torusLie φ l) = 0 :=
  traceForm_eq_zero_of_add_ne_zero M (φ := φ) (fun m => D.lie_torus m i) (β := 0)
    (fun m => by rw [lie_torusLie_torusLie, map_zero, zero_smul]) (by simpa using R.ne_zero i)

/-- Root vectors whose roots are not opposite are orthogonal. -/
theorem traceForm_rootVec_rootVec {i j : ι} (h : j ≠ R.reflectionPerm i i) :
    traceForm k (PointDerivation k H) M (D.rootVec i) (D.rootVec j) = 0 :=
  traceForm_eq_zero_of_add_ne_zero M (φ := φ) (fun m => D.lie_torus m i)
    (fun m => D.lie_torus m j) fun h0 => h (R.root.injective (by
      rw [root_reflectionPerm, reflection_apply_self, eq_neg_iff_add_eq_zero, add_comm, h0]))

variable {M} [Finite ι] (hM : (traceForm k (PointDerivation k H) M).Nondegenerate)

include hM in
/-- **The value of a nondegenerate trace form at opposite root vectors** is a positive rational
number. -/
theorem exists_traceForm_rootVec_eq (i : ι) : ∃ q : ℚ, 0 < q ∧
    traceForm k (PointDerivation k H) M (D.rootVec i) (D.rootVec (R.reflectionPerm i i)) = q := by
  classical
  have := Fintype.ofFinite ι
  set B := traceForm k (PointDerivation k H) M
  have hne : B (D.rootVec i) (D.rootVec (R.reflectionPerm i i)) ≠ 0 := fun h0 =>
    D.rootVec_ne_zero i (hM.1 _ fun η => by
      obtain ⟨l, c, rfl⟩ := D.exists_eq_add_sum η
      rw [map_add, D.traceForm_rootVec_torusLie M, zero_add, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul]
      by_cases hj : j = R.reflectionPerm i i
      · rw [hj, h0, smul_zero]
      · rw [D.traceForm_rootVec_rootVec M hj, smul_zero])
  have h2 : B (torusLie φ (corootMap k R i)) (torusLie φ (corootMap k R i)) =
      2 * B (D.rootVec i) (D.rootVec (R.reflectionPerm i i)) := by
    have h := traceForm_lie_torusLie (φ := φ) (M := M) (e := D.rootVec i) (α := R.root i)
      (f := D.rootVec (R.reflectionPerm i i)) (fun l => by
        rw [D.lie_torus, root_reflectionPerm, reflection_apply_self]) (corootMap k R i)
    rw [D.lie_neg, corootMap_apply, root_coroot'_eq_pairing, pairing_same] at h
    exact_mod_cast h
  rw [traceForm_torusLie_eq_sum] at h2
  set S := (FDComod.finite_setOf_weightSpace_ne_bot φ M).toFinset
  let n : ℤ := ∑ μ ∈ S, R.coroot' i μ * R.coroot' i μ *
    (Module.finrank k (FDComod.weightSpace φ M μ) : ℤ)
  have hn : (n : k) = 2 * B (D.rootVec i) (D.rootVec (R.reflectionPerm i i)) := by
    rw [← h2]
    push_cast [n]
    rfl
  have hn0 : 0 < n := lt_of_le_of_ne
    (Finset.sum_nonneg fun μ _ => mul_nonneg (mul_self_nonneg _) (Int.natCast_nonneg _))
    fun h0 => hne (by
      rw [← h0, Int.cast_zero] at hn
      exact (mul_eq_zero.1 hn.symm).resolve_left two_ne_zero)
  refine ⟨n / 2, by positivity, ?_⟩
  push_cast
  rw [hn, mul_div_cancel_left₀ _ two_ne_zero]

end RootDecomposition

end HopfAlgebra

end
