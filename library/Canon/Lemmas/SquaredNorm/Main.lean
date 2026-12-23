/-
The squares of the dimensions of a normalised frame are eigenvalues of integer Gram matrices.
-/
import Canon.Lemmas.SquaredNorm.Transpose
import Canon.Lemmas.SquaredNorm.Positivity

/-!
# The squares of the dimensions of a normalised frame

Let `X`, `Y`, `d` be a normalised frame (`SquaredNorm.IsNormalizedFrame`) over a field of
characteristic zero such that every object is a direct sum of copies of the `X i`
(`SquaredNorm.Decomp`). For each `i` the traces of the double mate on the multiplicity spaces of
`X i ⊗ X j` form an integer matrix `N` with `N d = d i • d` and `Nᵀ d = d i • d`
(`SquaredNorm.IsNormalizedFrame.exists_int_matrix`). Hence each `d i ^ 2` is an eigenvalue of
the Gram matrix `Nᵀ N`: a root of a monic integer polynomial whose complex roots are nonnegative
real numbers (`SquaredNorm.IsNormalizedFrame.exists_monic_aeval_sq`).
-/

open CategoryTheory MonoidalCategory

universe v u

namespace SquaredNorm

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable {I : Type*} [Fintype I] [DecidableEq I]

namespace IsNormalizedFrame

variable {X Y : I → C} [∀ i, ExactPairing (X i) (Y i)] [∀ i, ExactPairing (Y i) (X i)]
  {d : I → k} (h : IsNormalizedFrame X Y d)

include h

omit [DecidableEq I] in
/-- In a normalised frame with decomposition `D` of `X i ⊗ X j`, the product `d i * d j` is
the combination of the `d l` with the traces of the double mate as coefficients. -/
theorem mul_eq_sum_tau (i j : I) (D : Decomp X (X i ⊗ X j)) :
    d i * d j = ∑ l, tau (k := k) Y (Y j ⊗ Y i) D l * d l := by
  have h1 := rightTrace_id_eq_sum Y (Y j ⊗ Y i) D h.frame
  rw [h.rightTrace_id_tensor (X i) (Y i) j, h.rightTrace_id i, smul_smul] at h1
  simp_rw [h.rightTrace_id, smul_smul] at h1
  rw [← Finset.sum_smul] at h1
  rw [mul_comm]
  exact h.splitUnit.smul_id_injective h1

omit [DecidableEq I] in
/-- In a normalised frame with decomposition `D` of `Y i ⊗ X l`, the product `d i * d l` is
the combination of the `d j` with the traces of the double mate as coefficients. -/
theorem mul_eq_sum_tau_dual (i l : I) (D : Decomp X (Y i ⊗ X l)) :
    d i * d l = ∑ j, tau (k := k) Y (Y l ⊗ X i) D j * d j := by
  have h1 := rightTrace_id_eq_sum Y (Y l ⊗ X i) D h.frame
  rw [h.rightTrace_id_tensor (Y i) (X i) l, h.rightTrace_id_dual i, smul_smul] at h1
  simp_rw [h.rightTrace_id, smul_smul] at h1
  rw [← Finset.sum_smul] at h1
  rw [mul_comm]
  exact h.splitUnit.smul_id_injective h1

variable [CharZero k] (hD : ∀ V : C, Nonempty (Decomp X V))

include hD

/-- In a normalised frame in characteristic zero all of whose objects decompose, for each `i`
there is an integer matrix `N` with `N d = d i • d` and `Nᵀ d = d i • d`. -/
theorem exists_int_matrix (i : I) :
    ∃ N : Matrix I I ℤ, (∀ j, ∑ l, (N j l : k) * d l = d i * d j) ∧
      ∀ l, ∑ j, (N j l : k) * d j = d i * d l := by
  classical
  let DV : ∀ j, Decomp X (X i ⊗ X j) := fun j => (hD _).some
  let DW : ∀ l, Decomp X (Y i ⊗ X l) := fun l => (hD _).some
  have hz : ∀ j l, ∃ z : ℤ, tau (k := k) Y (Y j ⊗ Y i) (DV j) l = z := fun j l =>
    exists_int_tau Y (Y j ⊗ Y i) (DV j) h.frame (h.rightTrace_eq_leftTrace_tensor i j)
      h.isNormalized h.rightTrace_id_ne_zero l
  choose N hN using hz
  refine ⟨Matrix.of N, fun j => ?_, fun l => ?_⟩
  · rw [h.mul_eq_sum_tau i j (DV j)]
    exact Finset.sum_congr rfl fun l _ => by rw [hN j l]; rfl
  · rw [h.mul_eq_sum_tau_dual i l (DW l)]
    exact Finset.sum_congr rfl fun j _ => by
      rw [h.tau_dual_tensor_eq i j l (DV j) (DW l), hN j l]; rfl

/-- In a normalised frame over a field of characteristic zero all of whose objects decompose,
each `d i ^ 2` is a root of a monic integer polynomial whose complex roots are nonnegative real
numbers: the characteristic polynomial of a Gram matrix `Nᵀ N`. -/
theorem exists_monic_aeval_sq (i : I) :
    ∃ p : Polynomial ℤ, p.Monic ∧ Polynomial.aeval (d i ^ 2) p = 0 ∧
      ∀ z : ℂ, Polynomial.aeval z p = 0 → ∃ r : ℝ, 0 ≤ r ∧ z = r := by
  classical
  obtain ⟨N, h1, h2⟩ := h.exists_int_matrix hD i
  have hd : d ≠ 0 := fun h0 => h.ne_zero i (by rw [h0]; rfl)
  exact ⟨(N.transpose * N).charpoly, Matrix.charpoly_monic _,
    aeval_sq_charpoly_eq_zero N d hd (d i) h1 h2,
    fun z hz => exists_nonneg_of_aeval_charpoly_eq_zero N z hz⟩

end IsNormalizedFrame

end SquaredNorm
