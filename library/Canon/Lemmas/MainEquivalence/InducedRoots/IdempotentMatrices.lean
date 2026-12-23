import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Idempotent matrices near a prime ideal

## Main results

* `Matrix.exists_mul_eq_smul_of_isIdempotentElem`: near a prime ideal the image of an idempotent
  matrix is free.
-/

namespace Matrix

open Function

/-- Vectors spanned by a finite family have a basis in it. -/
theorem exists_injective_basis {K : Type*} [Field K] {n : ℕ} {ι : Type*} {v : ι → Fin n → K}
    (hv : Submodule.span K (Set.range v) = ⊤) :
    ∃ c : Fin n → ι, IsUnit (Matrix.of fun i j => v (c j) i).det := by
  obtain ⟨κ, a, ha, hs, hl⟩ := exists_linearIndependent' K v
  let b : Module.Basis κ K (Fin n → K) := .mk hl (hs.trans hv).ge
  have := Module.Finite.finite_basis b
  have := Fintype.ofFinite κ
  let e : Fin n ≃ κ := (Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis b).symm.trans
    (Module.finrank_fin_fun K))).symm
  exact ⟨a ∘ e, (isUnit_iff_isUnit_det _).1
    (linearIndependent_cols_iff_isUnit.1 (hl.comp e e.injective))⟩

/-- **Near a prime ideal the image of an idempotent matrix is free.** -/
theorem exists_mul_eq_smul_of_isIdempotentElem {R : Type*} [CommRing R] {n : ℕ}
    {P : Matrix (Fin n) (Fin n) R} (hP : IsIdempotentElem P) (p : Ideal R) [p.IsPrime] :
    ∃ g ∉ p, ∃ (d : ℕ) (A : Matrix (Fin n) (Fin d) R) (B : Matrix (Fin d) (Fin n) R),
      A * B = g • P ∧ B * A = g • 1 := by
  classical
  let f := algebraMap R p.ResidueField
  let v : Fin n ⊕ Fin n → Fin n → R := Sum.elim P.col (1 - P).col
  obtain ⟨c, hc⟩ := exists_injective_basis (v := fun l i => f (v l i)) (by
    refine top_le_iff.1 ((Pi.basisFun p.ResidueField (Fin n)).span_eq.ge.trans
      (Submodule.span_le.2 ?_))
    rintro _ ⟨l, rfl⟩
    have h : Pi.basisFun p.ResidueField (Fin n) l =
        (fun i => f (v (.inl l) i)) + fun i => f (v (.inr l) i) := by
      ext i
      simp [v, f, one_apply, Pi.single_apply]
    exact h ▸ add_mem (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩))
  let M : Matrix (Fin n) (Fin n) R := .of fun i j => v (c j) i
  have hM : f M.det ≠ 0 := by
    rw [RingHom.map_det]
    exact hc.ne_zero
  let ι := {j // (c j).isLeft}
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨M.det, fun h => hM (Ideal.algebraMap_residueField_eq_zero.2 h), _,
    M.submatrix id fun j => (e j).1, M.adjugate.submatrix (fun j => (e j).1) id, ?_, ?_⟩
  · have h (i j) : (P * M) i j = if (c j).isLeft then M i j else 0 := by
      change ∑ l, P i l * v (c j) l = if (c j).isLeft then v (c j) i else 0
      rcases c j with m | m
      · exact congrFun (congrFun hP i) m
      · exact congrFun (congrFun hP.mul_one_sub_self i) m
    have h' : M.det • P = P * M * M.adjugate := by
      rw [mul_assoc, M.mul_adjugate, mul_smul_comm, mul_one]
    ext i k
    rw [h', mul_apply, mul_apply]
    simp only [h, ite_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.sum_subtype (p := fun j => (c j).isLeft) _ (by simp)]
    exact e.sum_comp fun j => M i j * M.adjugate j k
  · ext i j
    have h := congrFun (congrFun M.adjugate_mul (e i).1) (e j).1
    rw [mul_apply] at h ⊢
    simpa [one_apply, Subtype.ext_iff.symm] using h

end Matrix
