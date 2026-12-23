/-
The first column of a matrix of positive determinant can be moved.
-/
import Canon.Lemmas.Matrix.DetPosConnected
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.ContinuousMap.Basic

/-!
# The first column of a matrix of positive determinant

The map that sends a real square matrix of positive determinant to its first column, a nonzero
vector, has local transports: near a nonzero vector `b₀`, with `b₀ m ≠ 0`, a matrix `A` with
first column `v` is moved to a matrix with first column `v'` by adding to each row a multiple of
the `m`-th row.  So this map has the covering homotopy property
(`ContinuousMap.exists_lift_homotopy_of_forall_local`).

## Main definitions and results

* `Matrix.DetPos.firstCol`: the first column, as a continuous map.
* `Matrix.DetPos.exists_isOpen_transport`: the local transports.
-/

open Matrix

namespace Matrix

variable {n : ℕ}

/-- The first column of a matrix of positive determinant, a nonzero vector. -/
def DetPos.firstCol : C(↥(DetPos (Fin (n + 1))), {v : Fin (n + 1) → ℝ // v ≠ 0}) where
  toFun A := ⟨fun a => A.1 a 0, fun h => by
    have h1 : A.1.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 fun a => congrFun h a
    have h2 : 0 < A.1.det := A.2
    rw [h1] at h2
    exact lt_irrefl _ h2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    exact (continuous_apply 0).comp ((continuous_apply a).comp continuous_subtype_val)

/-- The entries of the first column. -/
theorem DetPos.firstCol_apply (A : ↥(DetPos (Fin (n + 1)))) (a : Fin (n + 1)) :
    (DetPos.firstCol A).1 a = A.1 a 0 := rfl

/-- The first column map has local transports: every nonzero vector `b₀` has an open
neighbourhood `U` and a map `T` such that, for a matrix `A` with first column in `U` and a
vector `v` in `U`, the matrix `T A v` has first column `v` and depends continuously on `(A, v)`,
and `T A v = A` when `v` is the first column of `A`. -/
theorem DetPos.exists_isOpen_transport (b₀ : {v : Fin (n + 1) → ℝ // v ≠ 0}) :
    ∃ U : Set {v : Fin (n + 1) → ℝ // v ≠ 0}, IsOpen U ∧ b₀ ∈ U ∧
      ∃ T : ↥(DetPos (Fin (n + 1))) → {v : Fin (n + 1) → ℝ // v ≠ 0} → ↥(DetPos (Fin (n + 1))),
        ContinuousOn (fun z : ↥(DetPos (Fin (n + 1))) × {v : Fin (n + 1) → ℝ // v ≠ 0} =>
          T z.1 z.2) {z | DetPos.firstCol z.1 ∈ U ∧ z.2 ∈ U} ∧
        (∀ A v, DetPos.firstCol A ∈ U → v ∈ U → DetPos.firstCol (T A v) = v) ∧
          ∀ A, DetPos.firstCol A ∈ U → T A (DetPos.firstCol A) = A := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, b₀.1 m ≠ 0 := by
    by_contra hcon
    exact b₀.2 (funext fun a => not_not.1 fun ha => hcon ⟨a, ha⟩)
  set U : Set {v : Fin (n + 1) → ℝ // v ≠ 0} := {v | 0 < v.1 m * b₀.1 m} with hUdef
  have hUo : IsOpen U :=
    isOpen_lt continuous_const (((continuous_apply m).comp continuous_subtype_val).mul
      continuous_const)
  -- the matrix that moves the first column
  let S : ↥(DetPos (Fin (n + 1))) → {v : Fin (n + 1) → ℝ // v ≠ 0} →
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun A v =>
    1 + replicateCol Unit (fun a => v.1 a - A.1 a 0) *
      replicateRow Unit (Pi.single m (A.1 m 0)⁻¹)
  have hSapp : ∀ A v a c, S A v a c =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) a c +
        (v.1 a - A.1 a 0) * (if c = m then (A.1 m 0)⁻¹ else 0) := by
    intro A v a c
    simp [S, Matrix.add_apply, Matrix.mul_apply, Pi.single_apply]
  have hdetS : ∀ A v, (S A v).det = 1 + (A.1 m 0)⁻¹ * (v.1 m - A.1 m 0) := by
    intro A v
    change (1 + replicateCol Unit (fun a => v.1 a - A.1 a 0) *
      replicateRow Unit (Pi.single m (A.1 m 0)⁻¹)).det = _
    rw [Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct, Pi.single_apply]
  have hpos : ∀ A v, DetPos.firstCol A ∈ U → v ∈ U → S A v * A.1 ∈ DetPos (Fin (n + 1)) := by
    intro A v hA hv
    change 0 < (S A v * A.1).det
    rw [Matrix.det_mul, hdetS]
    have hA' : 0 < A.1 m 0 * b₀.1 m := hA
    have hv' : 0 < v.1 m * b₀.1 m := hv
    have hAm : A.1 m 0 ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hA'
      exact lt_irrefl _ hA'
    have h1 : 1 + (A.1 m 0)⁻¹ * (v.1 m - A.1 m 0) = v.1 m / A.1 m 0 := by
      field_simp
      ring
    rw [h1]
    refine mul_pos ?_ A.2
    have h2 : 0 < (v.1 m * b₀.1 m) * (A.1 m 0 * b₀.1 m) := mul_pos hv' hA'
    have h3 : (v.1 m * b₀.1 m) * (A.1 m 0 * b₀.1 m) = (v.1 m * A.1 m 0) * (b₀.1 m) ^ 2 := by
      ring
    rw [h3] at h2
    have h4 : 0 < v.1 m * A.1 m 0 := pos_of_mul_pos_left h2 (sq_nonneg _)
    rw [div_eq_mul_inv]
    have h5 : 0 < (A.1 m 0) ^ 2 := by positivity
    have h6 : v.1 m * (A.1 m 0)⁻¹ = (v.1 m * A.1 m 0) / (A.1 m 0) ^ 2 := by
      field_simp
    rw [h6]
    exact div_pos h4 h5
  let T : ↥(DetPos (Fin (n + 1))) → {v : Fin (n + 1) → ℝ // v ≠ 0} →
      ↥(DetPos (Fin (n + 1))) := fun A v =>
    if h : DetPos.firstCol A ∈ U ∧ v ∈ U then ⟨S A v * A.1, hpos A v h.1 h.2⟩ else A
  have hT : ∀ A v (h1 : DetPos.firstCol A ∈ U) (h2 : v ∈ U),
      T A v = ⟨S A v * A.1, hpos A v h1 h2⟩ := fun A v h1 h2 => dif_pos ⟨h1, h2⟩
  refine ⟨U, hUo, ?_, T, ?_, fun A v hA hv => ?_, fun A hA => ?_⟩
  · change 0 < b₀.1 m * b₀.1 m
    exact mul_self_pos.2 hm
  · rw [continuousOn_iff_continuous_domRestrict]
    have hcont : Continuous fun z : {z : ↥(DetPos (Fin (n + 1))) ×
        {v : Fin (n + 1) → ℝ // v ≠ 0} | DetPos.firstCol z.1 ∈ U ∧ z.2 ∈ U} =>
        (⟨S z.1.1 z.1.2 * z.1.1.1, hpos z.1.1 z.1.2 z.2.1 z.2.2⟩ : ↥(DetPos (Fin (n + 1)))) := by
      refine Continuous.subtype_mk ?_ _
      have hA : Continuous fun z : {z : ↥(DetPos (Fin (n + 1))) ×
          {v : Fin (n + 1) → ℝ // v ≠ 0} | DetPos.firstCol z.1 ∈ U ∧ z.2 ∈ U} => z.1.1.1 :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
      have hv : Continuous fun z : {z : ↥(DetPos (Fin (n + 1))) ×
          {v : Fin (n + 1) → ℝ // v ≠ 0} | DetPos.firstCol z.1 ∈ U ∧ z.2 ∈ U} => z.1.2.1 :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
      have hAe : ∀ a c, Continuous fun z : {z : ↥(DetPos (Fin (n + 1))) ×
          {v : Fin (n + 1) → ℝ // v ≠ 0} | DetPos.firstCol z.1 ∈ U ∧ z.2 ∈ U} => z.1.1.1 a c :=
        fun a c => (continuous_apply c).comp ((continuous_apply a).comp hA)
      refine Continuous.matrix_mul ?_ hA
      refine continuous_pi fun a => continuous_pi fun c => ?_
      simp only [hSapp]
      refine continuous_const.add (Continuous.mul (((continuous_apply a).comp hv).sub (hAe a 0)) ?_)
      split_ifs
      · refine (hAe m 0).inv₀ fun z h0 => ?_
        have hz : 0 < z.1.1.1 m 0 * b₀.1 m := z.2.1
        rw [h0, zero_mul] at hz
        exact lt_irrefl _ hz
      · exact continuous_const
    refine hcont.congr fun z => ?_
    exact (hT z.1.1 z.1.2 z.2.1 z.2.2).symm
  · rw [hT A v hA hv]
    refine Subtype.ext (funext fun a => ?_)
    change (S A v * A.1) a 0 = v.1 a
    have hA' : 0 < A.1 m 0 * b₀.1 m := hA
    have hAm : A.1 m 0 ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hA'
      exact lt_irrefl _ hA'
    rw [Matrix.mul_apply]
    simp only [hSapp, add_mul, Finset.sum_add_distrib, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    field_simp
    ring
  · rw [hT A _ hA hA]
    refine Subtype.ext ?_
    change S A (DetPos.firstCol A) * A.1 = A.1
    have h1 : S A (DetPos.firstCol A) = 1 := by
      ext a c
      rw [hSapp]
      change _ + (A.1 a 0 - A.1 a 0) * _ = _
      rw [sub_self, zero_mul, add_zero]
    rw [h1, one_mul]

end Matrix
