import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Transvections generate up to a positive factor

Inverse scalings of two axes are products of six transvections, so over a field every matrix of
determinant one is a product of transvections, and every real matrix of positive determinant is a
positive multiple of one.

## Main results

* `TangleGeneral.mem_transvections_of_det_eq_one`: the special linear matrices.
* `TangleGeneral.exists_pos_smul_mem_transvections`: the matrices of positive determinant.
-/

open Matrix

noncomputable section

namespace TangleGeneral

variable {m R : Type*} [Fintype m] [DecidableEq m] [Field R]

variable (m R) in
/-- The products of transvections. -/
def transvections : Submonoid (Matrix m m R) :=
  Submonoid.closure (Set.range TransvectionStruct.toMatrix)

/-- A transvection adds a multiple of one coordinate to another. -/
theorem transvection_mulVec (a b : m) (c : R) (v : m → R) :
    transvection a b c *ᵥ v = Function.update v a (v a + c * v b) := by
  ext i
  rcases eq_or_ne i a with rfl | h
  · simp [transvection, add_mulVec, Matrix.single_mulVec]
  · simp [transvection, add_mulVec, Matrix.single_mulVec, h]

/-- Inverse scalings of two axes are products of transvections. -/
theorem diagonal_pair_mem_transvections {a b : m} (hab : a ≠ b) {t : R} (ht : t ≠ 0) :
    diagonal (Function.update (Function.update (1 : m → R) a t) b t⁻¹) ∈ transvections m R := by
  have hmem : ∀ {x y : m} (_ : x ≠ y) (c : R), transvection x y c ∈ transvections m R :=
    fun hxy c ↦ Submonoid.subset_closure ⟨⟨_, _, hxy, c⟩, rfl⟩
  have key : diagonal (Function.update (Function.update (1 : m → R) a t) b t⁻¹) =
      transvection a b t * transvection b a (-t⁻¹) * transvection a b t *
        (transvection a b (-1) * transvection b a 1 * transvection a b (-1)) := by
    refine Matrix.ext_of_mulVec_single fun j ↦ funext fun i ↦ ?_
    simp only [← mulVec_mulVec, transvection_mulVec, mulVec_diagonal]
    rcases eq_or_ne i b with rfl | hib
    · simp only [Function.update_self, Function.update_of_ne hab, Function.update_of_ne hab.symm]
      field_simp
      ring
    rcases eq_or_ne i a with rfl | hia
    · simp only [Function.update_self, Function.update_of_ne hab, Function.update_of_ne hab.symm]
      field_simp
      ring
    · simp [hia, hib]
  rw [key]
  exact mul_mem (mul_mem (mul_mem (hmem hab _) (hmem hab.symm _)) (hmem hab _))
    (mul_mem (mul_mem (hmem hab _) (hmem hab.symm _)) (hmem hab _))

/-- A diagonal of determinant one is a product of transvections. -/
theorem diagonal_mem_transvections {d : m → R} (h : ∏ i, d i = 1) :
    diagonal d ∈ transvections m R := by
  rcases isEmpty_or_nonempty m with hm | ⟨⟨b⟩⟩
  · rw [Subsingleton.elim (diagonal d) 1]
    exact one_mem _
  have hne : ∀ i, d i ≠ 0 := fun i hi ↦
    one_ne_zero (h.symm.trans (Finset.prod_eq_zero (Finset.mem_univ i) hi))
  let f : m → m → R := fun a ↦ Function.update (Function.update 1 a (d a)) b (d a)⁻¹
  have hprod : ∏ a ∈ Finset.univ.erase b, f a = d := funext fun i ↦ by
    rw [Finset.prod_apply]
    rcases eq_or_ne i b with rfl | hi
    · simp only [f, Function.update_self, Finset.prod_inv_distrib]
      rw [← Finset.mul_prod_erase _ d (Finset.mem_univ i)] at h
      exact (eq_inv_of_mul_eq_one_left h).symm
    · rw [Finset.prod_eq_single i]
      · simp [f, hi]
      · exact fun a _ ha ↦ by simp [f, hi, ha.symm]
      · simp [hi]
  rw [← hprod, show diagonal (∏ a ∈ Finset.univ.erase b, f a) =
    diagonalRingHom m R (∏ a ∈ Finset.univ.erase b, f a) from rfl]
  refine Finset.prod_induction f (fun x ↦ diagonalRingHom m R x ∈ transvections m R)
    (fun x y hx hy ↦ by rw [map_mul]; exact mul_mem hx hy) (by rw [map_one]; exact one_mem _)
    fun a ha ↦ diagonal_pair_mem_transvections (Finset.ne_of_mem_erase ha) (hne a)

/-- **Transvections generate the matrices of determinant one.** -/
theorem mem_transvections_of_det_eq_one {M : Matrix m m R} (hM : M.det = 1) :
    M ∈ transvections m R :=
  diagonal_transvection_induction (· ∈ transvections m R) M
    (fun D hD ↦ diagonal_mem_transvections (by rw [← det_diagonal, hD, hM]))
    (fun t ↦ Submonoid.subset_closure ⟨t, rfl⟩) fun _ _ ↦ mul_mem

/-- **A real matrix of positive determinant is a positive multiple of a product of
transvections.** -/
theorem exists_pos_smul_mem_transvections {g : Matrix m m ℝ} (hg : 0 < g.det) :
    ∃ c : ℝ, 0 < c ∧ ∃ M ∈ transvections m ℝ, g = c • M := by
  rcases isEmpty_or_nonempty m with hm | hm
  · exact ⟨1, one_pos, 1, one_mem _, Subsingleton.elim _ _⟩
  set c := g.det ^ ((Fintype.card m : ℝ)⁻¹)
  have hc : 0 < c := Real.rpow_pos_of_pos hg _
  refine ⟨c, hc, c⁻¹ • g, mem_transvections_of_det_eq_one ?_, by simp [smul_smul, hc.ne']⟩
  rw [det_smul, inv_pow, Real.rpow_inv_natCast_pow hg.le Fintype.card_ne_zero,
    inv_mul_cancel₀ hg.ne']

end TangleGeneral
