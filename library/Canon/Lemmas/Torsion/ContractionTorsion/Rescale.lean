/-
The torsion of a based complex over a commutative ring under a rescaling of the basis vectors.
-/
import Canon.Lemmas.Torsion.ContractionTorsion.Unique

/-!
# The torsion of a based complex and rescalings of the basis

If the basis vectors of a based complex over a commutative ring `R` are multiplied by units
`v i` of `R`, the matrix `d` of the differential is conjugated by the diagonal matrix with
entries `v i`; a chain contraction is conjugated in the same way, and the determinant of
`d + s` from odd to even degrees is multiplied by the `v i` with `i` of odd degree and divided
by those with `i` of even degree.

## Main results

* `Matrix.IsContractionTorsion.conj_units`: the torsion of the rescaled complex.
* `Matrix.IsContractionTorsion.mk_eq_mk_of_conj_units`: two complexes differing by a rescaling
  with factors in a subgroup `H` containing `-1` have the same torsion modulo `H`.
-/

namespace Matrix

variable {ι : Type*} {R : Type*} [CommRing R]

section Rescale

variable [Fintype ι] [DecidableEq ι] {deg : ι → ℤ} {d d' : Matrix ι ι R}

omit [Fintype ι] [DecidableEq ι] in
/-- A matrix conjugated by a diagonal matrix of units shifts degrees as the matrix does. -/
theorem ShiftsDegree.conj_units {k : ℤ} (hd : ShiftsDegree deg k d) (v : ι → Rˣ)
    (hd' : ∀ i j, d' i j = ↑(v i)⁻¹ * d i j * ↑(v j)) : ShiftsDegree deg k d' := by
  intro i j h
  refine hd i j fun h0 => h ?_
  rw [hd', h0, mul_zero, zero_mul]

/-- The matrix with entries `(v i)⁻¹ * d i j * v j` is `d` conjugated by the diagonal matrix
with entries `v i`. -/
theorem eq_diagonal_mul_mul_diagonal (v : ι → Rˣ)
    (hd' : ∀ i j, d' i j = ↑(v i)⁻¹ * d i j * ↑(v j)) :
    d' = diagonal (fun i => ((v i)⁻¹ : Rˣ).val) * d * diagonal fun i => (v i : R) := by
  ext i j
  rw [mul_diagonal, diagonal_mul, hd']

/-- The diagonal matrices with entries `v i` and `(v i)⁻¹`, for units `v i`, are inverse to
each other. -/
theorem diagonal_units_mul_diagonal_inv (v : ι → Rˣ) :
    diagonal (fun i => (v i : R)) * diagonal (fun i => ((v i)⁻¹ : Rˣ).val) = 1 := by
  rw [diagonal_mul_diagonal]
  simp

/-- Conjugation by a diagonal matrix of units preserves the equation `d * d = 0`. -/
theorem mul_self_eq_zero_of_conj_units (hdd : d * d = 0) (v : ι → Rˣ)
    (hd' : ∀ i j, d' i j = ↑(v i)⁻¹ * d i j * ↑(v j)) : d' * d' = 0 := by
  rw [eq_diagonal_mul_mul_diagonal v hd']
  calc _ = diagonal (fun i => ((v i)⁻¹ : Rˣ).val) * (d * (diagonal (fun i => (v i : R)) *
        diagonal (fun i => ((v i)⁻¹ : Rˣ).val)) * d) * diagonal fun i => (v i : R) := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [diagonal_units_mul_diagonal_inv, Matrix.mul_one, hdd, Matrix.mul_zero,
      Matrix.zero_mul]

/-- **The torsion under a rescaling of the basis.**  If the basis vectors of a based complex
are multiplied by units `v i`, so that the matrix `d` of the differential becomes the matrix
with entries `(v i)⁻¹ * d i j * v j`, then a torsion is multiplied by the product of the `v i`
over the basis vectors of odd degree and divided by their product over the basis vectors of even
degree. -/
theorem IsContractionTorsion.conj_units {u : Rˣ} (h : IsContractionTorsion deg d u)
    (v : ι → Rˣ) (hd' : ∀ i j, d' i j = ↑(v i)⁻¹ * d i j * ↑(v j)) :
    IsContractionTorsion deg d' (u * (∏ i : {i // ¬ Even (deg i)}, v i) *
      (∏ i : {i // Even (deg i)}, v i)⁻¹) := by
  obtain ⟨s, e, hs, hc, hu⟩ := (isContractionTorsion_iff deg d u).1 h
  rw [isContractionTorsion_iff]
  have hV := diagonal_units_mul_diagonal_inv (R := R) v
  refine ⟨diagonal (fun i => ((v i)⁻¹ : Rˣ).val) * s * diagonal fun i => (v i : R), e, ?_, ?_, ?_⟩
  · refine ShiftsDegree.conj_units (d := s) hs v fun i j => ?_
    rw [mul_diagonal, diagonal_mul]
  · rw [eq_diagonal_mul_mul_diagonal v hd']
    calc _ = diagonal (fun i => ((v i)⁻¹ : Rˣ).val) * (d * (diagonal (fun i => (v i : R)) *
          diagonal (fun i => ((v i)⁻¹ : Rˣ).val)) * s + s * (diagonal (fun i => (v i : R)) *
          diagonal (fun i => ((v i)⁻¹ : Rˣ).val)) * d) * diagonal fun i => (v i : R) := by
          simp only [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]
      _ = 1 := by
          rw [hV, Matrix.mul_one, Matrix.mul_one, hc, Matrix.mul_one, diagonal_mul_diagonal]
          simp
  · have e1 : (d' + diagonal (fun i => ((v i)⁻¹ : Rˣ).val) * s *
        diagonal fun i => (v i : R)).submatrix Subtype.val (fun i => (e i).val) =
        of fun (i k : {i // Even (deg i)}) => ((v i)⁻¹ : Rˣ).val *
          (of fun (i k : {i // Even (deg i)}) => (v (e k) : R) *
            ((d + s).submatrix Subtype.val fun i => (e i).val) i k) i k := by
      ext i k
      rw [submatrix_apply, add_apply, mul_diagonal, diagonal_mul, hd', of_apply, of_apply,
        submatrix_apply, add_apply]
      ring
    rw [e1, det_mul_column, det_mul_row, ← hu, Equiv.prod_comp e fun j => (v j : R),
      ← Finset.prod_inv_distrib]
    simp only [Units.val_mul, Units.coe_prod]
    ring

/-- Two based complexes over a commutative ring that differ by a rescaling of the basis
vectors by units in a subgroup `H` containing `-1` have the same torsion modulo `H`. -/
theorem IsContractionTorsion.mk_eq_mk_of_conj_units {H : Subgroup Rˣ} (hH : -1 ∈ H)
    (hd : ShiftsDegree deg (-1) d) (hdd : d * d = 0) (v : ι → Rˣ) (hv : ∀ i, v i ∈ H)
    (hd' : ∀ i j, d' i j = ↑(v i)⁻¹ * d i j * ↑(v j)) {u u' : Rˣ}
    (h : IsContractionTorsion deg d u) (h' : IsContractionTorsion deg d' u') :
    (QuotientGroup.mk u : Rˣ ⧸ H) = QuotientGroup.mk u' := by
  have h1 := h.conj_units v hd'
  have hw : (∏ i : {i // ¬ Even (deg i)}, v i) * (∏ i : {i // Even (deg i)}, v i)⁻¹ ∈ H :=
    H.mul_mem (H.prod_mem fun i _ => hv i) (H.inv_mem (H.prod_mem fun i _ => hv i))
  rw [QuotientGroup.eq]
  rcases IsContractionTorsion.eq_or_eq_neg (hd.conj_units v hd')
    (mul_self_eq_zero_of_conj_units hdd v hd') h1 h' with h2 | h2
  · rw [h2, mul_assoc, inv_mul_cancel_left]
    exact hw
  · rw [h2, mul_assoc, mul_neg, inv_mul_cancel_left, ← neg_one_mul]
    exact H.mul_mem hH hw

end Rescale

end Matrix
