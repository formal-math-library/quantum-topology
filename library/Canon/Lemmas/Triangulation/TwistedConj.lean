/-
Twisted boundary matrices and torsions of a triangulated space for conjugate representations.
-/
import Canon.Triangulation.Torsion
import Canon.Lemmas.Triangulation.TwistedBoundary
import Canon.Lemmas.Torsion.MatrixComplex
import Canon.Lemmas.Torsion.EulerCount
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Conjugate representations have the same torsion

Let `ρ` and `ρ'` be representations of the fundamental group of a triangulated space in
`GL(k, F)` that are conjugate, `ρ' g = P * ρ g * P⁻¹`.  The twisted boundary matrices of `ρ'`
and of `ρ`, for the same lifts, are intertwined by the block diagonal matrices `1 ⊗ₖ P⁻¹`, with
the block `P⁻¹` at every simplex.  The determinant of such a matrix is a power of `det P⁻¹` with
the number of simplices as exponent, and for an acyclic complex the alternating sum of these
numbers vanishes, so the two torsions agree; when the complexes are not acyclic both torsions
are `0`.

## Main results

* `TriangulationB.one_kronecker_mul_twistedBoundary`: the intertwining relation.
* `TriangulationB.twistedTorsion_conj`: the torsions computed from a triangulation, lifts and an
  order of the basis agree for conjugate representations.
-/

open scoped Kronecker

namespace TriangulationB

universe u

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {x₀ : X} {F : Type u} [Field F]
  {k : ℕ} (P : Matrix.GeneralLinearGroup (Fin k) F)
  (ρ ρ' : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
  (γ : ∀ x, Path.Homotopic.Quotient x₀ x)

/-- The block diagonal matrices with the block `P⁻¹` at every simplex intertwine the twisted
boundary matrices of the representation `g ↦ P * ρ g * P⁻¹` with those of `ρ`. -/
theorem one_kronecker_mul_twistedBoundary (h : ∀ g, ρ' g = P * ρ g * P⁻¹) (n : ℕ) :
    ((1 : Matrix (T.Simplex n) (T.Simplex n) F) ⊗ₖ (↑P⁻¹ : Matrix (Fin k) (Fin k) F)) *
        T.twistedBoundary ρ' γ n =
      T.twistedBoundary ρ γ n *
        ((1 : Matrix (T.Simplex (n + 1)) (T.Simplex (n + 1)) F) ⊗ₖ
          (↑P⁻¹ : Matrix (Fin k) (Fin k) F)) := by
  classical
  ext ⟨p, i⟩ ⟨q, j⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p (fun p' _ hp' => Finset.sum_eq_zero fun a _ => by
      rw [Matrix.kronecker_apply, Matrix.one_apply_ne (Ne.symm hp'), zero_mul, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single q (fun q' _ hq' => Finset.sum_eq_zero fun b _ => by
      rw [Matrix.kronecker_apply, Matrix.one_apply_ne hq', zero_mul, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
  simp only [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul]
  by_cases hpq : ∃ v ∈ q.1, q.1.erase v = p.1
  · obtain ⟨v, hv, hvp⟩ := hpq
    have hmat := congrArg (fun g : Matrix.GeneralLinearGroup (Fin k) F =>
      ((P⁻¹ * g : Matrix.GeneralLinearGroup (Fin k) F) : Matrix (Fin k) (Fin k) F) i j)
      (h (T.edgeLoop γ (q.vertex 0) (p.vertex 0)))
    simp only [mul_assoc, inv_mul_cancel_left, Units.val_mul, Matrix.mul_apply] at hmat
    simp_rw [T.twistedBoundary_apply_of_erase_eq ρ' γ n (p, _) (q, j) hv hvp,
      T.twistedBoundary_apply_of_erase_eq ρ γ n (p, i) (q, _) hv hvp]
    simp only [mul_left_comm _ ((-1 : F) ^ _), mul_assoc, ← Finset.mul_sum]
    rw [hmat]
  · have h0 : ∀ v ∈ q.1, q.1.erase v ≠ p.1 := fun v hv he => hpq ⟨v, hv, he⟩
    simp_rw [T.twistedBoundary_apply_of_forall_ne ρ γ n (p, i) (q, _) h0,
      T.twistedBoundary_apply_of_forall_ne ρ' γ n (p, _) (q, j) h0]
    simp

/-- **Conjugate representations have the same torsion.**  For a triangulation, lifts and an
order of the basis, the torsion of the twisted chain complex of the representation
`g ↦ P * ρ g * P⁻¹` is the torsion of that of `ρ`. -/
theorem twistedTorsion_conj (h : ∀ g, ρ' g = P * ρ g * P⁻¹) {N : ℕ → ℕ}
    (e : ∀ n, T.Simplex n × Fin k ≃ Fin (N n)) :
    T.twistedTorsion ρ' γ e = T.twistedTorsion ρ γ e := by
  have hd : (↑P⁻¹ : Matrix (Fin k) (Fin k) F).det ≠ 0 :=
    (Matrix.GeneralLinearGroup.det P⁻¹).ne_zero
  have hdet : ∀ n, ((1 : Matrix (T.Simplex n) (T.Simplex n) F) ⊗ₖ
      (↑P⁻¹ : Matrix (Fin k) (Fin k) F)).det =
      (↑P⁻¹ : Matrix (Fin k) (Fin k) F).det ^ Fintype.card (T.Simplex n) := fun n => by
    rw [Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul]
  have hconj := Torsion.acyclicTorsion_matrixComplex_conj (fun n => T.twistedBoundary ρ γ n)
    (T.twistedBoundary_mul_twistedBoundary ρ γ) (fun n => T.twistedBoundary ρ' γ n)
    (T.twistedBoundary_mul_twistedBoundary ρ' γ)
    (fun n => (1 : Matrix (T.Simplex n) (T.Simplex n) F) ⊗ₖ (↑P⁻¹ : Matrix (Fin k) (Fin k) F))
    (fun n => by
      rw [hdet, isUnit_iff_ne_zero]
      exact pow_ne_zero _ hd)
    (fun n => T.one_kronecker_mul_twistedBoundary P ρ ρ' γ h n) e T.numVertices
    (T.eq_zero_of_numVertices_lt e)
  refine hconj.trans ?_
  by_cases hC : (T.twistedChainComplex ρ γ).Acyclic
  · have hprod : (∏ i ∈ Finset.range (T.numVertices + 1),
        ((1 : Matrix (T.Simplex i) (T.Simplex i) F) ⊗ₖ
          (↑P⁻¹ : Matrix (Fin k) (Fin k) F)).det ^ ((-1 : ℤ) ^ i)) = 1 := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        refine Finset.prod_eq_one fun i _ => ?_
        rw [hdet, Matrix.det_isEmpty, one_pow, one_zpow]
      · have hfin : ∀ i, Module.Finite F ((T.twistedChainComplex ρ γ).X i) := fun i => by
          change Module.Finite F (T.Simplex i × Fin k → F)
          infer_instance
        have hsub : ∀ i, T.numVertices < i →
            Subsingleton ((T.twistedChainComplex ρ γ).X i) := by
          intro i hi
          have : IsEmpty (T.Simplex i) := T.isEmpty_simplex_of_numVertices_le hi.le
          change Subsingleton (T.Simplex i × Fin k → F)
          infer_instance
        have hrank : ∀ i, Module.finrank F ((T.twistedChainComplex ρ γ).X i) =
            Fintype.card (T.Simplex i) * k := fun i => by
          change Module.finrank F (T.Simplex i × Fin k → F) = _
          rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin]
        have heuler := Torsion.sum_neg_one_pow_finrank_of_acyclic hC hfin T.numVertices hsub
        have hsum : ∑ i ∈ Finset.range (T.numVertices + 1),
            (Fintype.card (T.Simplex i) : ℤ) * (-1 : ℤ) ^ i = 0 := by
          have h2 : (∑ i ∈ Finset.range (T.numVertices + 1),
              (Fintype.card (T.Simplex i) : ℤ) * (-1 : ℤ) ^ i) * (k : ℤ) = 0 := by
            rw [← heuler, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hrank]
            push_cast
            ring
          rcases mul_eq_zero.1 h2 with h3 | h3
          · exact h3
          · exact absurd (Int.natCast_eq_zero.1 h3) hk.ne'
        have hzpow : ∀ (a : ℕ → ℤ) (m : ℕ),
            ∏ i ∈ Finset.range m, (↑P⁻¹ : Matrix (Fin k) (Fin k) F).det ^ a i =
              (↑P⁻¹ : Matrix (Fin k) (Fin k) F).det ^ ∑ i ∈ Finset.range m, a i := by
          intro a m
          induction m with
          | zero => rw [Finset.prod_range_zero, Finset.sum_range_zero, zpow_zero]
          | succ m ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, ih, zpow_add₀ hd]
        have hterm : ∀ i ∈ Finset.range (T.numVertices + 1),
            ((1 : Matrix (T.Simplex i) (T.Simplex i) F) ⊗ₖ
              (↑P⁻¹ : Matrix (Fin k) (Fin k) F)).det ^ ((-1 : ℤ) ^ i) =
              (↑P⁻¹ : Matrix (Fin k) (Fin k) F).det ^
                ((Fintype.card (T.Simplex i) : ℤ) * (-1 : ℤ) ^ i) := fun i _ => by
          rw [hdet, zpow_mul, zpow_natCast]
        rw [Finset.prod_congr rfl hterm, hzpow, hsum, zpow_zero]
    rw [hprod, one_mul]
    rfl
  · have h0 : Torsion.acyclicTorsion (Torsion.matrixComplex (fun n => T.twistedBoundary ρ γ n)
        (T.twistedBoundary_mul_twistedBoundary ρ γ))
        (Torsion.matrixBasis (fun n => T.twistedBoundary ρ γ n)
          (T.twistedBoundary_mul_twistedBoundary ρ γ) e) = 0 :=
      Torsion.acyclicTorsion_of_not_acyclic _ hC
    rw [h0, mul_zero]
    exact (Torsion.acyclicTorsion_of_not_acyclic (T.twistedBasis ρ γ e) hC).symm

end TriangulationB
