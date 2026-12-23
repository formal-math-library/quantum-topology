/-
The irreducible representations of `SL(2, ℂ)` send unipotent matrices to unipotent matrices.
-/
import Canon.Lemmas.Ptolemy.SymPowerUnipotent
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The representations `σₙ` on arbitrary unipotent matrices

A unipotent element of `SL(2, ℂ)` is conjugate into the group `N`, and `σₙ` sends `N` into `N`,
so the image of a unipotent element is unipotent in every dimension. The converse holds from
dimension two on.

## Main results

* `Ptolemy.exists_conj_mem_unipotentSubgroup`: an element of `SL(2, ℂ)` of trace `2` is conjugate
  into `N`.
* `Ptolemy.exists_conj_symPowerRep_mem_unipotentSubgroup`: so is its image under `σₙ`.
* `Ptolemy.isNilpotent_symPowerRep_sub_one`: `σₙ` preserves unipotence.
-/

open Matrix Polynomial

noncomputable section

namespace Ptolemy

/-- A unitriangular matrix is in `N`. -/
lemma mem_unipotentSubgroup_of_entries {n : ℕ} {a : SpecialLinearGroup (Fin n) ℂ}
    (ht : ∀ i j, j < i → a i j = 0) (hd : ∀ i, a i i = 1) : a ∈ unipotentSubgroup n :=
  ⟨⟨a, fun i j hij => ht i j hij⟩, funext hd, rfl⟩

/-- An element of `SL(2, ℂ)` of trace `2` is conjugate into `N`. -/
theorem exists_conj_mem_unipotentSubgroup {g : SpecialLinearGroup (Fin 2) ℂ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℂ).trace = 2) :
    ∃ P : SpecialLinearGroup (Fin 2) ℂ, P⁻¹ * g * P ∈ unipotentSubgroup 2 := by
  have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← det_fin_two]; exact g.2
  rw [trace_fin_two] at hg
  by_cases hc : g 1 0 = 0
  · refine ⟨1, mem_unipotentSubgroup_of_entries ?_ ?_⟩
    · simp [Fin.forall_fin_two, hc]
    · have h0 : g 0 0 = 1 := by
        have h2 : (g 0 0 - 1) ^ 2 = 0 := by
          rw [hc] at hd
          linear_combination g 0 0 * hg - hd
        exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
      simp only [inv_one, one_mul, mul_one, Fin.forall_fin_two, h0, true_and]
      linear_combination hg - h0
  · -- the first column `(g₀₀ - 1, g₁₀)` spans the fixed line
    let P : SpecialLinearGroup (Fin 2) ℂ :=
      ⟨!![g 0 0 - 1, -(1 / g 1 0); g 1 0, 0], by rw [det_fin_two_of]; field_simp; ring⟩
    let U : SpecialLinearGroup (Fin 2) ℂ :=
      ⟨!![1, -(1 / g 1 0); 0, 1], by simp [det_fin_two]⟩
    have h : g * P = P * U := by
      refine Subtype.ext (Matrix.ext fun i j => ?_)
      change ((g : Matrix (Fin 2) (Fin 2) ℂ) *
          !![g 0 0 - 1, -(1 / g 1 0); g 1 0, 0]) i j =
        ((!![g 0 0 - 1, -(1 / g 1 0); g 1 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) *
          !![1, -(1 / g 1 0); 0, 1]) i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination g 0 0 * hg - hd
      · field_simp; ring
      · linear_combination g 1 0 * hg
    refine ⟨P, ?_⟩
    rw [mul_assoc, h, inv_mul_cancel_left]
    exact mem_unipotentSubgroup_of_entries (by simp [Fin.forall_fin_two, U])
      (by simp [Fin.forall_fin_two, U])

/-- The image under `σₙ` of an element of trace `2` is conjugate into `N`. -/
theorem exists_conj_symPowerRep_mem_unipotentSubgroup {g : SpecialLinearGroup (Fin 2) ℂ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℂ).trace = 2) (n : ℕ) :
    ∃ P : SpecialLinearGroup (Fin n) ℂ, P⁻¹ * symPowerRep n g * P ∈ unipotentSubgroup n := by
  obtain ⟨P, hP⟩ := exists_conj_mem_unipotentSubgroup hg
  refine ⟨symPowerRep n P, ?_⟩
  rw [← map_inv, ← map_mul, ← map_mul]
  obtain ⟨b, hb, hbe⟩ := hP
  have h0 : (P⁻¹ * g * P : SpecialLinearGroup (Fin 2) ℂ).1 =
      !![1, (P⁻¹ * g * P).1 0 1; 0, 1] := by
    rw [← hbe]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact congrFun hb 0
    · rfl
    · exact b.2 (show (0 : Fin 2) < 1 from Fin.zero_lt_one)
    · exact congrFun hb 1
  have he : ∀ i j : Fin n, j ≤ i → (symPowerRep n (P⁻¹ * g * P)).1 i j =
      (1 : Matrix (Fin n) (Fin n) ℂ) i j := fun i j h => by
    rw [coe_symPowerRep, h0]
    exact symPowerExtension_shear_apply n _ h
  refine mem_unipotentSubgroup_of_entries (fun i j hij => ?_) fun i => ?_
  · exact (he i j hij.le).trans (one_apply_ne hij.ne')
  · exact (he i i le_rfl).trans (one_apply_eq i)

/-- An element conjugate into `N` is unipotent. -/
theorem isNilpotent_sub_one_of_conj_mem {n : ℕ} {a P : SpecialLinearGroup (Fin n) ℂ}
    (h : P⁻¹ * a * P ∈ unipotentSubgroup n) :
    IsNilpotent ((a : Matrix (Fin n) (Fin n) ℂ) - 1) := by
  obtain ⟨b, hb, hbe⟩ := h
  have hd : ∀ i, (b.1 : Matrix (Fin n) (Fin n) ℂ) i i = 1 := congrFun hb
  have hc : (b.1 : Matrix (Fin n) (Fin n) ℂ).charpoly = (X - C 1) ^ n := by
    rw [charpoly_of_isUpperTriangular _ fun i j hij => b.2 hij,
      Finset.prod_congr rfl fun i _ => by rw [hd i]]
    simp
  have hu : ((b.1 : Matrix (Fin n) (Fin n) ℂ) - 1) ^ n = 0 := by
    simpa [hc] using aeval_self_charpoly (b.1 : Matrix (Fin n) (Fin n) ℂ)
  refine ⟨n, ?_⟩
  have e : (a : Matrix (Fin n) (Fin n) ℂ) - 1 = P.1 * (b.1.1 - 1) * (P⁻¹).1 := by
    have : a = P * b.1 * P⁻¹ := by rw [show b.1 = P⁻¹ * a * P from hbe]; group
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, this, SpecialLinearGroup.coe_mul,
      SpecialLinearGroup.coe_mul, ← SpecialLinearGroup.coe_mul P P⁻¹, mul_inv_cancel,
      SpecialLinearGroup.coe_one]
  have hP : (P⁻¹).1 * P.1 = (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
  rw [e]
  have hk : ∀ k, (P.1 * (b.1.1 - 1) * (P⁻¹).1) ^ k * P.1 = P.1 * (b.1.1 - 1) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_assoc, mul_assoc _ (P⁻¹).1, hP, mul_one, ← mul_assoc, ih, mul_assoc,
        ← pow_succ]
  calc (P.1 * (b.1.1 - 1) * (P⁻¹).1) ^ n
      = (P.1 * (b.1.1 - 1) * (P⁻¹).1) ^ n * (P.1 * (P⁻¹).1) := by
        rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one, mul_one]
    _ = 0 := by rw [← mul_assoc, hk, hu, mul_zero, zero_mul]

/-- `σₙ` preserves unipotence. -/
theorem isNilpotent_symPowerRep_sub_one {g : SpecialLinearGroup (Fin 2) ℂ}
    (hg : IsNilpotent ((g : Matrix (Fin 2) (Fin 2) ℂ) - 1)) (n : ℕ) :
    IsNilpotent ((symPowerRep n g : Matrix (Fin n) (Fin n) ℂ) - 1) := by
  have ht : (g : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by
    have h := (Matrix.isNilpotent_trace_of_isNilpotent hg).eq_zero
    simpa [trace_sub, sub_eq_zero] using h
  obtain ⟨P, hP⟩ := exists_conj_symPowerRep_mem_unipotentSubgroup ht n
  exact isNilpotent_sub_one_of_conj_mem hP

end Ptolemy

end
