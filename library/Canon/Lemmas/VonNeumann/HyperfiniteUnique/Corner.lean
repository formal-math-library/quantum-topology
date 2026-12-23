import Canon.Lemmas.VonNeumann.HyperfiniteUnique.MatrixModel
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Matrix units of a corner of a matrix algebra

A projection `f` in the span `Q` of a system of matrix units, of trace `r / n` for the `n × n`
units, cuts out a corner `f Q f` which is a copy of the `r × r` matrices.

## Main statements

* `VonNeumannAlgebra.exists_matrix_corner_units`: a Hermitian idempotent complex matrix of trace
  `card κ` is the sum of the diagonal of a system of matrix units indexed by `κ` which spans its
  corner (spectral theorem for Hermitian matrices).
* `VonNeumannAlgebra.IsMatrixUnitsOf.exists_corner_units`: the same for a projection in the span
  of a system of matrix units of operators, with the trace measured by a trace vector.
-/

open scoped InnerProductSpace

namespace VonNeumannAlgebra

universe u

/-- A Hermitian idempotent complex matrix whose trace is the cardinality of a finite type `κ`
is the sum of the diagonal of a system of matrix units indexed by `κ`, and these units span the
corner `F * A * F` of the matrix algebra. -/
theorem exists_matrix_corner_units {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]
    [DecidableEq κ] {F : Matrix n n ℂ} (hF : F.IsHermitian) (hF2 : F * F = F)
    (htr : F.trace = Fintype.card κ) :
    ∃ E : κ → κ → Matrix n n ℂ,
      (∀ c d c' d', E c d * E c' d' = if d = c' then E c d' else 0) ∧
      (∀ c d, star (E c d) = E d c) ∧ ∑ c, E c c = F ∧
      ∀ A : Matrix n n ℂ, ∃ B : Matrix κ κ ℂ, F * A * F = ∑ c, ∑ d, B c d • E c d := by
  classical
  set U : Matrix n n ℂ := (hF.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  set lam : n → ℝ := hF.eigenvalues with hlamdef
  set D : Matrix n n ℂ := Matrix.diagonal (fun i => (lam i : ℂ)) with hD
  have hFD : F = U * D * star U := by
    have h := hF.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hDF : D = star U * F * U := by
    rw [hFD]
    calc D = (star U * U) * D * (star U * U) := by rw [hUU, one_mul, mul_one]
      _ = star U * (U * D * star U) * U := by simp only [mul_assoc]
  have hD2 : D * D = D := by
    rw [hDF]
    calc star U * F * U * (star U * F * U) = star U * (F * (U * star U) * F) * U := by
          simp only [mul_assoc]
      _ = star U * F * U := by rw [hUU', mul_one, hF2]
  have hlam : ∀ i, lam i = 0 ∨ lam i = 1 := by
    intro i
    have h := congrFun (congrFun hD2 i) i
    rw [hD, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at h
    have h' : lam i * lam i = lam i := by exact_mod_cast h
    rcases eq_or_ne (lam i) 0 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (mul_right_cancel₀ h0 (by rw [h', one_mul]))
  have hind : ∀ i, (lam i : ℂ) = if lam i = 1 then 1 else 0 := by
    intro i
    rcases hlam i with h | h
    · rw [h]; simp
    · rw [h]; simp
  have hcard : Fintype.card {i // lam i = 1} = Fintype.card κ := by
    have h1 : F.trace = ∑ i, (lam i : ℂ) := by
      rw [hFD, Matrix.trace_mul_cycle, hUU, one_mul, hD, Matrix.trace_diagonal]
    have h2 : ∑ i, (lam i : ℂ) = (Fintype.card {i // lam i = 1} : ℂ) := by
      rw [Finset.sum_congr rfl fun i _ => hind i, Finset.sum_boole, Fintype.card_subtype]
    rw [h1, h2] at htr
    exact_mod_cast htr
  let σ : κ ≃ {i // lam i = 1} := (Fintype.equivOfCardEq hcard).symm
  have hσ : ∀ c d : κ, (σ c).1 = (σ d).1 ↔ c = d := fun c d =>
    ⟨fun h => σ.injective (Subtype.ext h), fun h => by rw [h]⟩
  have hsumD : ∑ c, Matrix.single (σ c).1 (σ c).1 (1 : ℂ) = D := by
    rw [σ.sum_comp (fun s => Matrix.single s.1 s.1 (1 : ℂ)),
      ← Finset.sum_subtype (Finset.univ.filter fun i => lam i = 1) (by simp)
        (fun i => Matrix.single i i (1 : ℂ)), Finset.sum_filter]
    ext i i'
    rw [Matrix.sum_apply, hD]
    by_cases hii : i = i'
    · subst hii
      rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single i]
      · rw [hind i]
        split_ifs <;> simp
      · intro k _ hk
        split_ifs
        · exact Matrix.single_apply_of_row_ne hk _ _ _
        · rfl
      · intro h
        exact absurd (Finset.mem_univ i) h
    · rw [Matrix.diagonal_apply_ne _ hii]
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs
      · by_cases hk : k = i
        · subst hk
          exact Matrix.single_apply_of_col_ne _ _ hii _
        · exact Matrix.single_apply_of_row_ne hk _ _ _
      · rfl
  refine ⟨fun c d => U * Matrix.single (σ c).1 (σ d).1 1 * star U, ?_, ?_, ?_, ?_⟩
  · intro c d c' d'
    have h1 : U * Matrix.single (σ c).1 (σ d).1 1 * star U *
        (U * Matrix.single (σ c').1 (σ d').1 1 * star U) =
        U * (Matrix.single (σ c).1 (σ d).1 1 * Matrix.single (σ c').1 (σ d').1 1) * star U := by
      calc U * Matrix.single (σ c).1 (σ d).1 1 * star U *
            (U * Matrix.single (σ c').1 (σ d').1 1 * star U)
          = U * (Matrix.single (σ c).1 (σ d).1 1 * (star U * U) *
              Matrix.single (σ c').1 (σ d').1 1) * star U := by simp only [mul_assoc]
        _ = _ := by rw [hUU, mul_one]
    rw [h1]
    by_cases hdc : d = c'
    · subst hdc
      rw [if_pos rfl, Matrix.single_mul_single_same, mul_one]
    · have hne : (σ d).1 ≠ (σ c').1 := fun h => hdc ((hσ d c').mp h)
      rw [if_neg hdc, Matrix.single_mul_single_of_ne (h := hne), mul_zero, zero_mul]
  · intro c d
    change star (U * Matrix.single (σ c).1 (σ d).1 1 * star U) =
      U * Matrix.single (σ d).1 (σ c).1 1 * star U
    rw [star_mul, star_mul, star_star, Matrix.star_eq_conjTranspose (Matrix.single _ _ _),
      Matrix.conjTranspose_single, star_one, mul_assoc]
  · rw [← Finset.sum_mul, ← Finset.mul_sum, hsumD, ← hFD]
  · intro A
    refine ⟨fun c d => (star U * A * U) (σ c).1 (σ d).1, ?_⟩
    have h1 : ∀ c d, (star U * A * U) (σ c).1 (σ d).1 •
        (U * Matrix.single (σ c).1 (σ d).1 (1 : ℂ) * star U) =
        U * (Matrix.single (σ c).1 (σ c).1 (1 : ℂ) * (star U * A * U) *
          Matrix.single (σ d).1 (σ d).1 (1 : ℂ)) * star U := by
      intro c d
      have h2 : Matrix.single (σ c).1 (σ d).1 ((star U * A * U) (σ c).1 (σ d).1) =
          (star U * A * U) (σ c).1 (σ d).1 • Matrix.single (σ c).1 (σ d).1 (1 : ℂ) := by
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
      rw [Matrix.single_mul_mul_single, one_mul, mul_one, h2, Matrix.mul_smul, Matrix.smul_mul]
    simp only [h1]
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hsumD]
    conv_lhs => rw [hFD]
    simp only [mul_assoc]

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ι → ι → H →L[ℂ] H}
variable {M : VonNeumannAlgebra H} {Ξ : lp (fun _ : ℕ => H) 2}

/-- **Units of a corner.** Let `g` be a system of matrix units of `M` with sum `1`, indexed by
`ι`, and `f` a projection in their span whose trace is `card κ / card ι`. Then the corner of the
span cut by `f` has a system of matrix units indexed by `κ` with sum `f`: the units lie in the
span of `g`, and `f * y * f` lies in their span for every `y` in the span of `g`. -/
theorem IsMatrixUnitsOf.exists_corner_units (hg : IsMatrixUnitsOf g 1) (hΞ : M.IsTraceSeq Ξ)
    (hmem : ∀ a b, g a b ∈ M) {f : H →L[ℂ] H} (hf : f ∈ unitsSpan g) (hff : IsStarProjection f)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hcard : (Fintype.card ι : ℂ) * vecSum Ξ f = Fintype.card κ) :
    ∃ h : κ → κ → H →L[ℂ] H, IsMatrixUnitsOf h f ∧ (∀ c d, h c d ∈ unitsSpan g) ∧
      ∀ y ∈ unitsSpan g, f * y * f ∈ unitsSpan h := by
  have hne := hΞ.one_ne_zero
  obtain ⟨F, rfl⟩ := hg.mem_unitsSpan_iff.mp hf
  have hinj := hg.matrixHom_injective hne
  have hF : F.IsHermitian := by
    apply hinj
    rw [← Matrix.star_eq_conjTranspose, map_star]
    exact hff.isSelfAdjoint
  have hF2 : F * F = F := hinj (by rw [map_mul]; exact hff.isIdempotentElem)
  have htr : F.trace = Fintype.card κ := by
    have hc : (Fintype.card ι : ℂ) ≠ 0 := by
      intro h0
      have h1 : Fintype.card ι = 0 := by exact_mod_cast h0
      have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h1
      exact hne (by rw [← hg.sum_eq]; simp)
    rw [hg.vecSum_matrixHom hΞ hmem, ← mul_assoc, mul_inv_cancel₀ hc, one_mul] at hcard
    exact hcard
  obtain ⟨E, hmul, hstar, hsum, hcorner⟩ := exists_matrix_corner_units hF hF2 htr
  refine ⟨fun c d => hg.matrixHom (E c d), ⟨?_, ?_, ?_⟩,
    fun c d => hg.matrixHom_mem_unitsSpan _, ?_⟩
  · intro c d c' d'
    rw [← map_mul, hmul]
    split_ifs
    · rfl
    · exact map_zero _
  · intro c d
    rw [← map_star, hstar]
  · rw [← map_sum, hsum]
  · intro y hy
    obtain ⟨A, rfl⟩ := hg.mem_unitsSpan_iff.mp hy
    obtain ⟨B, hB⟩ := hcorner A
    rw [← map_mul, ← map_mul, hB, map_sum]
    refine Submodule.sum_mem _ fun c _ => ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun d _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(c, d), rfl⟩)

end VonNeumannAlgebra
