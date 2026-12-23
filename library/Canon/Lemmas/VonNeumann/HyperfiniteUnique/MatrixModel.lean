import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Defs
import Canon.Lemmas.Subfactor.StandardRep
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The matrix model of a system of matrix units

A system `g` of matrix units of operators with sum `1`, indexed by a finite type `ι`, gives a
unital star-homomorphism from the `ι × ι` complex matrices to the bounded operators,
`A ↦ ∑ a b, A a b • g a b`.

## Main definitions

* `VonNeumannAlgebra.IsMatrixUnitsOf.matrixHom`: the star-homomorphism.
* `VonNeumannAlgebra.IsMatrixUnitsOf.starSubalgebra`: its range, the star-subalgebra of operators
  underlying `unitsSpan g`.

## Main statements

* `VonNeumannAlgebra.IsMatrixUnitsOf.mem_unitsSpan_iff`: the range is `unitsSpan g`.
* `VonNeumannAlgebra.IsMatrixUnitsOf.matrixHom_injective`: the model is injective when the
  identity operator is not zero.
* `VonNeumannAlgebra.IsMatrixUnitsOf.vecSum_unit`, `vecSum_matrixHom`: for a trace vector of a von
  Neumann algebra containing the units, the functional is the normalised matrix trace.
-/

open scoped InnerProductSpace

namespace VonNeumannAlgebra

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ι → ι → H →L[ℂ] H}
variable {M : VonNeumannAlgebra H} {Ξ : lp (fun _ : ℕ => H) 2}

/-- A trace vector exists only on a non-zero Hilbert space: the identity operator is not zero. -/
theorem IsTraceSeq.one_ne_zero (hΞ : M.IsTraceSeq Ξ) : (1 : H →L[ℂ] H) ≠ 0 := by
  intro h
  have h1 := hΞ.vecSum_one
  rw [h, show (0 : H →L[ℂ] H) = (0 : ℂ) • (0 : H →L[ℂ] H) by simp, vecSum_smul] at h1
  simp at h1

omit [CompleteSpace H] in
/-- The vector-sum functional vanishes at zero. -/
theorem vecSum_zero (Ξ : lp (fun _ : ℕ => H) 2) : vecSum Ξ 0 = 0 := by
  simpa using vecSum_smul Ξ 0 0

omit [CompleteSpace H] in
/-- The vector-sum functional of a finite sum. -/
theorem vecSum_sum {κ : Type*} (Ξ : lp (fun _ : ℕ => H) 2) (s : Finset κ)
    (f : κ → H →L[ℂ] H) : vecSum Ξ (∑ c ∈ s, f c) = ∑ c ∈ s, vecSum Ξ (f c) :=
  map_sum (⟨⟨vecSum Ξ, vecSum_zero Ξ⟩, vecSum_add Ξ⟩ : (H →L[ℂ] H) →+ ℂ) f s

namespace IsMatrixUnitsOf

/-- Two units with matching inner indices multiply to a unit. -/
theorem mul_same {p : H →L[ℂ] H} (hg : IsMatrixUnitsOf g p) (a b c : ι) :
    g a b * g b c = g a c := by
  rw [hg.mul, if_pos rfl]

/-- Two units with different inner indices multiply to zero. -/
theorem mul_of_ne {p : H →L[ℂ] H} (hg : IsMatrixUnitsOf g p) (a : ι) {b c : ι} (h : b ≠ c)
    (d : ι) : g a b * g c d = 0 := by
  rw [hg.mul, if_neg h]

/-- The matrix model of a system of matrix units with sum `1`: the unital star-homomorphism
`A ↦ ∑ a b, A a b • g a b` from matrices to operators. -/
noncomputable def matrixHom (hg : IsMatrixUnitsOf g 1) : Matrix ι ι ℂ →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun A := ∑ a, ∑ b, A a b • g a b
  map_one' := by
    rw [← hg.sum_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [Matrix.one_apply_ne hb.symm]
    · intro h
      exact absurd (Finset.mem_univ a) h
  map_mul' A B := by
    have h1 : ∀ a c, (A a c • g a c) * (∑ c', ∑ b, B c' b • g c' b) =
        ∑ b, (A a c * B c b) • g a b := by
      intro a c
      rw [Finset.mul_sum, Finset.sum_eq_single c]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [smul_mul_smul_comm, hg.mul_same]
      · intro c' _ hc
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [smul_mul_smul_comm, hg.mul_of_ne a (Ne.symm hc) b, smul_zero]
      · intro h
        exact absurd (Finset.mem_univ c) h
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    simp only [h1, Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
  map_zero' := by simp
  map_add' A B := by simp [add_smul, Finset.sum_add_distrib]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← hg.sum_eq,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [Matrix.one_apply_ne hb.symm]
    · intro h
      exact absurd (Finset.mem_univ a) h
  map_star' A := by
    simp only [star_sum, star_smul, hg.star_eq, Matrix.star_apply]
    rw [Finset.sum_comm]

/-- The value of the matrix model. -/
theorem matrixHom_apply (hg : IsMatrixUnitsOf g 1) (A : Matrix ι ι ℂ) :
    hg.matrixHom A = ∑ a, ∑ b, A a b • g a b := rfl

/-- The matrix model sends an elementary matrix to the multiple of the unit. -/
theorem matrixHom_single (hg : IsMatrixUnitsOf g 1) (a b : ι) (c : ℂ) :
    hg.matrixHom (Matrix.single a b c) = c • g a b := by
  rw [matrixHom_apply, Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro b' _ hb
    simp [Matrix.single_apply_of_col_ne a a hb.symm]
  · intro h
    exact absurd (Finset.mem_univ b) h
  · intro a' _ ha
    simp [Matrix.single_apply_of_row_ne ha.symm]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- An operator lies in the span of the units exactly when it is a value of the matrix model. -/
theorem mem_unitsSpan_iff (hg : IsMatrixUnitsOf g 1) {x : H →L[ℂ] H} :
    x ∈ unitsSpan g ↔ ∃ A : Matrix ι ι ℂ, hg.matrixHom A = x := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hx
      exact ⟨Matrix.single a b 1, by rw [matrixHom_single, one_smul]⟩
    | zero => exact ⟨0, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨A, rfl⟩ := hx
      obtain ⟨B, rfl⟩ := hy
      exact ⟨A + B, map_add _ _ _⟩
    | smul c x _ hx =>
      obtain ⟨A, rfl⟩ := hx
      exact ⟨c • A, map_smul _ _ _⟩
  · rintro ⟨A, rfl⟩
    rw [matrixHom_apply]
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, b), rfl⟩)

/-- The values of the matrix model lie in the span of the units. -/
theorem matrixHom_mem_unitsSpan (hg : IsMatrixUnitsOf g 1) (A : Matrix ι ι ℂ) :
    hg.matrixHom A ∈ unitsSpan g :=
  hg.mem_unitsSpan_iff.mpr ⟨A, rfl⟩

/-- Cutting a value of the matrix model by two diagonal units gives an entry times a unit. -/
theorem unit_mul_matrixHom_mul_unit (hg : IsMatrixUnitsOf g 1) (A : Matrix ι ι ℂ) (a b : ι) :
    g a a * hg.matrixHom A * g b b = A a b • g a b := by
  rw [matrixHom_apply, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single a]
  · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single b]
    · rw [mul_smul_comm, smul_mul_assoc, hg.mul_same, hg.mul_same]
    · intro b' _ hb
      rw [mul_smul_comm, smul_mul_assoc, mul_assoc, hg.mul_of_ne a hb b, mul_zero, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ b) h
  · intro a' _ ha
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun b' _ => ?_
    rw [mul_smul_comm, hg.mul_of_ne a (Ne.symm ha) b', smul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- If the identity operator is not zero, no unit of a system with sum `1` is zero. -/
theorem unit_ne_zero (hg : IsMatrixUnitsOf g 1) (hne : (1 : H →L[ℂ] H) ≠ 0) (a b : ι) :
    g a b ≠ 0 := by
  intro h
  apply hne
  rw [← hg.sum_eq]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [← hg.mul_same c a c, ← hg.mul_same a b c, h, zero_mul, mul_zero]

/-- The matrix model is injective when the identity operator is not zero. -/
theorem matrixHom_injective (hg : IsMatrixUnitsOf g 1) (hne : (1 : H →L[ℂ] H) ≠ 0) :
    Function.Injective hg.matrixHom := by
  rw [injective_iff_map_eq_zero]
  intro A hA
  ext a b
  have h := hg.unit_mul_matrixHom_mul_unit A a b
  rw [hA, mul_zero, zero_mul] at h
  rcases smul_eq_zero.mp h.symm with h0 | h0
  · exact h0
  · exact absurd h0 (hg.unit_ne_zero hne a b)

/-- The star-subalgebra of operators spanned by a system of matrix units with sum `1`. -/
noncomputable def starSubalgebra (hg : IsMatrixUnitsOf g 1) : StarSubalgebra ℂ (H →L[ℂ] H) :=
  hg.matrixHom.range

/-- The star-subalgebra of a system of units has the span of the units as its carrier. -/
theorem mem_starSubalgebra (hg : IsMatrixUnitsOf g 1) {x : H →L[ℂ] H} :
    x ∈ hg.starSubalgebra ↔ x ∈ unitsSpan g := by
  rw [hg.mem_unitsSpan_iff]
  exact Iff.rfl

/-- The star-subalgebra of a system of units is finite-dimensional. -/
instance finiteDimensional_starSubalgebra (hg : IsMatrixUnitsOf g 1) :
    FiniteDimensional ℂ hg.starSubalgebra :=
  inferInstanceAs (FiniteDimensional ℂ (LinearMap.range hg.matrixHom.toAlgHom.toLinearMap))

section Trace

/-- The trace of a unit of a system with sum `1`: `(card ι)⁻¹` on the diagonal, `0` off it. -/
theorem vecSum_unit (hg : IsMatrixUnitsOf g 1) (hΞ : M.IsTraceSeq Ξ) (hmem : ∀ a b, g a b ∈ M)
    (a b : ι) : vecSum Ξ (g a b) = if a = b then (Fintype.card ι : ℂ)⁻¹ else 0 := by
  have hdiag : ∀ c d : ι, vecSum Ξ (g c c) = vecSum Ξ (g d d) := by
    intro c d
    rw [← hg.mul_same c d c, hΞ.mul_comm _ (hmem c d) _ (hmem d c), hg.mul_same]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    have h1 : ∑ c : ι, vecSum Ξ (g c c) = 1 := by
      rw [← vecSum_sum, hg.sum_eq, hΞ.vecSum_one]
    rw [Finset.sum_congr rfl fun c _ => hdiag c a, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at h1
    exact eq_inv_of_mul_eq_one_right h1
  · rw [if_neg hab, ← hg.mul_same a a b, hΞ.mul_comm _ (hmem a a) _ (hmem a b),
      hg.mul_of_ne a (Ne.symm hab) a, vecSum_zero]

/-- The trace of a value of the matrix model is the normalised matrix trace. -/
theorem vecSum_matrixHom (hg : IsMatrixUnitsOf g 1) (hΞ : M.IsTraceSeq Ξ)
    (hmem : ∀ a b, g a b ∈ M) (A : Matrix ι ι ℂ) :
    vecSum Ξ (hg.matrixHom A) = (Fintype.card ι : ℂ)⁻¹ * A.trace := by
  rw [matrixHom_apply, vecSum_sum, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [vecSum_sum, Finset.sum_eq_single a]
  · rw [vecSum_smul, hg.vecSum_unit hΞ hmem, if_pos rfl, Matrix.diag_apply, mul_comm]
  · intro b _ hb
    rw [vecSum_smul, hg.vecSum_unit hΞ hmem, if_neg (Ne.symm hb), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ a) h

end Trace

end IsMatrixUnitsOf

end VonNeumannAlgebra
