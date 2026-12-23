import Canon.NumberTheory.ModularForms.ModularCurve.Homology
import Canon.NumberTheory.ModularForms.ModularCurve.Homology.Sanity

open Matrix CongruenceSubgroup ModularCurve ExtendedUpperHalfPlane OnePoint
open scoped MatrixGroups UpperHalfPlane

noncomputable section

namespace NT.Witnesses.NumberTheory.ModularForms.ModularCurve.Homology

/-- `α = (n 0; 0 1)` fixes the cusp `∞`. -/
lemma degeneracyMatrixRat_smul_infty (n : ℕ) [NeZero n] :
    degeneracyMatrixRat n • (∞ : OnePoint ℚ) = ∞ := by
  rw [smul_infty_eq_self_iff]
  simp [degeneracyMatrixRat]

/-- `α = (n 0; 0 1)` sends the cusp `q ∈ ℚ` to `nq`. -/
lemma degeneracyMatrixRat_smul_coe (n : ℕ) [NeZero n] (q : ℚ) :
    degeneracyMatrixRat n • (q : OnePoint ℚ) = ((n * q : ℚ) : OnePoint ℚ) := by
  rw [smul_some_eq_ite]
  simp [degeneracyMatrixRat]

/-- `τ ↦ nτ` is continuous on `ℍ`. -/
lemma continuous_degeneracyMatrix_smul (n : ℕ) [NeZero n] :
    Continuous (degeneracyMatrix n • · : ℍ → ℍ) := by
  refine UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr ?_
  have h : ((↑) ∘ (degeneracyMatrix n • · : ℍ → ℍ)) = fun τ : ℍ => (n : ℂ) * τ := by
    funext τ
    exact ModularForms.HomologySanity.degeneracyMatrix_smul_coe n τ
  rw [h]
  exact continuous_const.mul UpperHalfPlane.continuous_coe

/-- The preimage of a horoball at `β` under `τ ↦ nτ` is the horoball at `β / n` of height `t / n`.
-/
lemma preimage_horoball (n : ℕ) [NeZero n] (β : OnePoint ℚ) (t : ℝ) :
    (degeneracyMatrix n • · : ℍ → ℍ) ⁻¹' UpperHalfPlane.horoball β t =
      UpperHalfPlane.horoball ((degeneracyMatrixRat n)⁻¹ • β) (t / n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  cases β with
  | infty =>
    rw [show (degeneracyMatrixRat n)⁻¹ • (∞ : OnePoint ℚ) = ∞ by
      rw [inv_smul_eq_iff, degeneracyMatrixRat_smul_infty]]
    ext τ
    simp only [Set.mem_preimage, UpperHalfPlane.horoball, Set.mem_ofPred_eq]
    rw [UpperHalfPlane.im, ModularForms.HomologySanity.degeneracyMatrix_smul_coe,
      div_lt_iff₀ hn]
    simp [mul_comm]
  | coe q =>
    rw [show (degeneracyMatrixRat n)⁻¹ • (q : OnePoint ℚ) = ((q / n : ℚ) : OnePoint ℚ) by
      rw [inv_smul_eq_iff, degeneracyMatrixRat_smul_coe]
      congr 1
      have hq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      field_simp]
    ext τ
    simp only [Set.mem_preimage, UpperHalfPlane.horoball, Set.mem_ofPred_eq]
    rw [ModularForms.HomologySanity.degeneracyMatrix_smul_coe, Complex.dist_eq, Complex.dist_eq,
      lt_div_iff₀ hn]
    have : (n : ℂ) * τ - ((q : ℂ) + t * Complex.I) =
        n * ((τ : ℂ) - (((q / n : ℚ) : ℂ) + (t / n : ℝ) * Complex.I)) := by
      have hc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      push_cast
      field_simp
    rw [this, norm_mul, Complex.norm_natCast, mul_comm]

/-- `Sum.map (τ ↦ nτ) (α ↦ nα)` is continuous on `ℍ*` for the Satake topology: it pulls the
generating opens back to generating opens. -/
theorem continuous_degeneracyLift (n : ℕ) [NeZero n] :
    @Continuous ExtendedUpperHalfPlane ExtendedUpperHalfPlane _ _
      (Sum.map (degeneracyMatrix n • ·) (degeneracyMatrixRat n • ·)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  refine continuous_generateFrom_iff.mpr ?_
  rintro s (⟨U, hU, rfl⟩ | ⟨β, t, ht, rfl⟩)
  · refine TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl
      ⟨(degeneracyMatrix n • · : ℍ → ℍ) ⁻¹' U, hU.preimage (continuous_degeneracyMatrix_smul n),
        ?_⟩)
    ext (x | x)
    · change (Sum.inl (degeneracyMatrix n • x) : ℍ ⊕ OnePoint ℚ) ∈ Sum.inl '' U ↔
        (Sum.inl x : ℍ ⊕ OnePoint ℚ) ∈ Sum.inl '' ((degeneracyMatrix n • · : ℍ → ℍ) ⁻¹' U)
      simp
    · change (Sum.inr (degeneracyMatrixRat n • x) : ℍ ⊕ OnePoint ℚ) ∈ Sum.inl '' U ↔
        (Sum.inr x : ℍ ⊕ OnePoint ℚ) ∈ Sum.inl '' ((degeneracyMatrix n • · : ℍ → ℍ) ⁻¹' U)
      simp
  · refine TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr
      ⟨(degeneracyMatrixRat n)⁻¹ • β, t / n, div_pos ht hn, ?_⟩)
    rw [← preimage_horoball]
    ext (x | x)
    · change (Sum.inl (degeneracyMatrix n • x) : ℍ ⊕ OnePoint ℚ) ∈
          insert (Sum.inr β) (Sum.inl '' UpperHalfPlane.horoball β t) ↔
        (Sum.inl x : ℍ ⊕ OnePoint ℚ) ∈ insert (Sum.inr ((degeneracyMatrixRat n)⁻¹ • β))
          (Sum.inl '' ((degeneracyMatrix n • · : ℍ → ℍ) ⁻¹' UpperHalfPlane.horoball β t))
      simp
    · change (Sum.inr (degeneracyMatrixRat n • x) : ℍ ⊕ OnePoint ℚ) ∈
          insert (Sum.inr β) (Sum.inl '' UpperHalfPlane.horoball β t) ↔
        (Sum.inr x : ℍ ⊕ OnePoint ℚ) ∈ insert (Sum.inr ((degeneracyMatrixRat n)⁻¹ • β))
          (Sum.inl '' ((degeneracyMatrix n • · : ℍ → ℍ) ⁻¹' UpperHalfPlane.horoball β t))
      simp [eq_inv_smul_iff]

/-- `π₂ : X₀(nN) → X₀(N)` is continuous: the `continuous_degeneracy₂` field of
`HeckeHomologyData N n`, for every `n` and `N`. -/
theorem continuous_X0_degeneracy₂ (n N : ℕ) [NeZero n] : Continuous (X0.degeneracy₂ n N) :=
  Continuous.quotient_map' (continuous_degeneracyLift n) _

end NT.Witnesses.NumberTheory.ModularForms.ModularCurve.Homology
