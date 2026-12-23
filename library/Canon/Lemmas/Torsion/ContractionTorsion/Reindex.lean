/-
The torsion of a based complex does not depend on the names of the basis vectors.
-/
import Canon.Lemmas.Torsion.ContractionTorsion.Unique

/-!
# The torsion of a based complex under a bijection of the basis vectors

Let `E : ι ≃ ι'` be a bijection between two finite sets of basis vectors that preserves their
degrees, and `d'` the matrix of the differential of a based complex over a commutative ring with
the basis vectors `ι'`.  The matrix `d'.submatrix E E` is the matrix of the same complex with the
basis vectors named by `ι`, and the two have the same torsions.

## Main results

* `Matrix.IsContractionTorsion.of_submatrix_equiv`: a torsion for `d'.submatrix E E` is a torsion
  for `d'`.
* `Matrix.isContractionTorsion_submatrix_equiv_iff`: the equivalence.
-/

namespace Matrix

variable {ι ι' : Type*} {R : Type*} [CommRing R]

/-- A bijection `E` of the basis vectors that preserves degrees carries the torsions of the
based complex with matrix `d'.submatrix E E` to torsions of the based complex with matrix
`d'`. -/
theorem IsContractionTorsion.of_submatrix_equiv [Finite ι] [Finite ι'] (E : ι ≃ ι')
    {deg : ι → ℤ} {deg' : ι' → ℤ} (hdeg : ∀ i, deg i = deg' (E i)) {d' : Matrix ι' ι' R} {u : Rˣ}
    (h : IsContractionTorsion deg (d'.submatrix E E) u) : IsContractionTorsion deg' d' u := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype ι' := Fintype.ofFinite ι'
  obtain ⟨s, e, hs, hc, hu⟩ := (isContractionTorsion_iff deg _ u).1 h
  rw [isContractionTorsion_iff]
  let Ee : {i // Even (deg i)} ≃ {i // Even (deg' i)} :=
    E.subtypeEquiv fun i => by rw [hdeg]
  let Eo : {i // ¬ Even (deg i)} ≃ {i // ¬ Even (deg' i)} :=
    E.subtypeEquiv fun i => by rw [hdeg]
  refine ⟨s.submatrix E.symm E.symm, (Ee.symm.trans e).trans Eo, ?_, ?_, ?_⟩
  · intro i j hij
    have := hs _ _ hij
    rwa [hdeg, hdeg, E.apply_symm_apply, E.apply_symm_apply] at this
  · have h1 : d' = (d'.submatrix E E).submatrix E.symm E.symm := by
      ext i j
      simp
    have h2 : (d'.submatrix E E * s + s * d'.submatrix E E).submatrix E.symm E.symm = 1 := by
      rw [hc, submatrix_one_equiv]
    rw [h1, submatrix_mul_equiv, submatrix_mul_equiv]
    exact h2
  · rw [hu, ← det_submatrix_equiv_self Ee.symm]
    congr 1
    ext i j
    simp [Ee, Eo]

/-- A based complex has the same torsions when its basis vectors are renamed by a bijection
`E` that preserves degrees. -/
theorem isContractionTorsion_submatrix_equiv_iff [Finite ι] [Finite ι'] (E : ι ≃ ι')
    {deg : ι → ℤ} {deg' : ι' → ℤ} (hdeg : ∀ i, deg i = deg' (E i)) (d' : Matrix ι' ι' R)
    (u : Rˣ) :
    IsContractionTorsion deg (d'.submatrix E E) u ↔ IsContractionTorsion deg' d' u := by
  refine ⟨fun h => h.of_submatrix_equiv E hdeg, fun h => ?_⟩
  refine IsContractionTorsion.of_submatrix_equiv E.symm
    (fun i => by rw [hdeg, E.apply_symm_apply]) ?_
  have h1 : ((d'.submatrix E E).submatrix E.symm E.symm) = d' := by
    ext i j
    simp
  rwa [h1]

end Matrix
