/-
The intertwining relations of the quasi-R-matrix, height by height.
-/
import Canon.Lemmas.QuantumGroup.QuasiRFamily.FiniteType

/-!
# The intertwining relations of the quasi-R-matrix, height by height

The relations `Δ(E_i) Θ = Θ Δ̄(E_i)` and `Δ(F_i) Θ = Θ Δ̄(F_i)` for the sums of the components of a
given height.

* `Uq.IsQuasiRMatrix.sum_level_E`, `Uq.IsQuasiRMatrix.sum_level_F`
-/

open scoped TensorProduct

namespace QuantumGroup.Uq

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}
  {Θ : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)}

omit [Fintype I] in
/-- The component in the degree of a multiset, lowered by a simple root. -/
theorem IsQuasiRMatrix.apply_sub_root (h : IsQuasiRMatrix k q C Θ) (i : I) (s : Multiset I) :
    Θ (multisetRoot C s - (RootDatum.rootLattice C).root i) =
      if i ∈ s then Θ (multisetRoot C (s.erase i)) else 0 := by
  split_ifs with hi
  · conv_lhs => rw [← Multiset.cons_erase hi, multisetRoot_cons]
    rw [add_sub_cancel_left]
  · refine h.eq_zero fun h0 => ?_
    have h1 := h0 i
    rw [Finsupp.sub_apply, multisetRoot_apply, Multiset.count_eq_zero_of_notMem hi,
      LatticeDatum.rootLattice_root, Finsupp.single_eq_same] at h1
    norm_num at h1

/-- `Δ(E_i) Θ = Θ Δ̄(E_i)`, by heights. -/
theorem IsQuasiRMatrix.sum_level_E (h : IsQuasiRMatrix k q C Θ) (i : I) (m : ℕ) :
    (E k q _ i ⊗ₜ[k] 1) * ∑ s ∈ Words.level I (m + 1), Θ (multisetRoot C s) +
        (K k q _ ((RootDatum.rootLattice C).root i) ⊗ₜ[k] E k q _ i) *
          ∑ s ∈ Words.level I m, Θ (multisetRoot C s) =
      (∑ s ∈ Words.level I (m + 1), Θ (multisetRoot C s)) * (E k q _ i ⊗ₜ[k] 1) +
        (∑ s ∈ Words.level I m, Θ (multisetRoot C s)) *
          (K k q _ (-(RootDatum.rootLattice C).root i) ⊗ₜ[k] E k q _ i) := by
  rw [← Words.sum_level_succ i m]
  simp only [← h.apply_sub_root, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => h.comul_E_mul _ i

/-- `Δ(F_i) Θ = Θ Δ̄(F_i)`, by heights. -/
theorem IsQuasiRMatrix.sum_level_F (h : IsQuasiRMatrix k q C Θ) (i : I) (m : ℕ) :
    (1 ⊗ₜ[k] F k q _ i) * ∑ s ∈ Words.level I (m + 1), Θ (multisetRoot C s) +
        (F k q _ i ⊗ₜ[k] K k q _ (-(RootDatum.rootLattice C).root i)) *
          ∑ s ∈ Words.level I m, Θ (multisetRoot C s) =
      (∑ s ∈ Words.level I (m + 1), Θ (multisetRoot C s)) * (1 ⊗ₜ[k] F k q _ i) +
        (∑ s ∈ Words.level I m, Θ (multisetRoot C s)) *
          (F k q _ i ⊗ₜ[k] K k q _ ((RootDatum.rootLattice C).root i)) := by
  rw [← Words.sum_level_succ i m]
  simp only [← h.apply_sub_root, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => h.comul_F_mul _ i

end QuantumGroup.Uq
