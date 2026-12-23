import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Detecting errors: from matrix elements to the projection identity

For a code subspace `C` with orthogonal projection `P`, the identity `P O P = c P` holds as soon
as the matrix elements of `O` between vectors of `C` are `c` times their inner products, and it is
enough to check this on a family of vectors that spans `C`. In particular scalar operators satisfy
it, and so does every operator when `C` has dimension one. It fails when `O` has eigenvectors in
`C` with two different eigenvalues.
-/

namespace Quantum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- If `⟪φ, O ψ⟫ = c ⟪φ, ψ⟫` for all vectors `φ`, `ψ` of the subspace `C`, then `P O P = c P` for
the orthogonal projection `P` onto `C`. -/
theorem starProjection_mul_mul_eq_smul (C : Submodule ℂ E) [C.HasOrthogonalProjection]
    (O : E →L[ℂ] E) (c : ℂ)
    (h : ∀ φ ∈ C, ∀ ψ ∈ C, inner ℂ φ (O ψ) = c * inner ℂ φ ψ) :
    C.starProjection * O * C.starProjection = c • C.starProjection := by
  ext ψ
  simp only [mul_apply_eq_comp, smul_apply]
  set χ := C.starProjection ψ with hχ
  have hχC : χ ∈ C := Submodule.starProjection_apply_mem C ψ
  set w := C.starProjection (O χ) - c • χ with hw
  have hwC : w ∈ C := C.sub_mem (Submodule.starProjection_apply_mem C _) (C.smul_mem c hχC)
  have hww : inner ℂ w w = 0 := by
    have h1 : inner ℂ w (C.starProjection (O χ)) = inner ℂ w (O χ) := by
      rw [← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr hwC]
    conv_lhs => rw [hw]
    rw [inner_sub_right, h1, h w hwC χ hχC, inner_smul_right, sub_self]
  have hw0 : w = 0 := inner_self_eq_zero.mp hww
  exact sub_eq_zero.mp hw0

/-- If `C` is spanned by a family `v` and `⟪v q', O (v q)⟫ = c ⟪v q', v q⟫` for all members of
the family, then `P O P = c P` for the orthogonal projection `P` onto `C`. -/
theorem starProjection_mul_mul_eq_smul_of_span {Q : Type*} (v : Q → E) (C : Submodule ℂ E)
    [C.HasOrthogonalProjection] (hC : C = Submodule.span ℂ (Set.range v)) (O : E →L[ℂ] E) (c : ℂ)
    (h : ∀ q q', inner ℂ (v q') (O (v q)) = c * inner ℂ (v q') (v q)) :
    C.starProjection * O * C.starProjection = c • C.starProjection := by
  refine starProjection_mul_mul_eq_smul C O c fun φ hφ ψ hψ => ?_
  rw [hC] at hφ hψ
  induction hψ using Submodule.span_induction with
  | mem ψ hψ =>
    obtain ⟨q, rfl⟩ := hψ
    induction hφ using Submodule.span_induction with
    | mem φ hφ =>
      obtain ⟨q', rfl⟩ := hφ
      exact h q q'
    | zero => simp
    | add φ₁ φ₂ _ _ h₁ h₂ => rw [inner_add_left, inner_add_left, h₁, h₂, mul_add]
    | smul a φ _ ih => rw [inner_smul_left, inner_smul_left, ih]; ring
  | zero => simp
  | add ψ₁ ψ₂ _ _ h₁ h₂ => rw [map_add, inner_add_right, inner_add_right, h₁, h₂, mul_add]
  | smul a ψ _ ih => rw [map_smul, inner_smul_right, inner_smul_right, ih]; ring

/-- A scalar multiple of the identity acts as that scalar after projecting to a subspace. -/
theorem starProjection_mul_smul_one_mul (C : Submodule ℂ E) [C.HasOrthogonalProjection] (c : ℂ) :
    C.starProjection * (c • (1 : E →L[ℂ] E)) * C.starProjection = c • C.starProjection := by
  ext ψ
  simp only [mul_apply_eq_comp, smul_apply, one_apply_eq_self, map_smul]
  rw [Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem C ψ)]

/-- If two non-zero vectors of the subspace `C` are eigenvectors of `O` with different
eigenvalues, then `P O P` is not a scalar multiple of the orthogonal projection `P` onto `C`. -/
theorem not_exists_starProjection_mul_mul_eq_smul (C : Submodule ℂ E) [C.HasOrthogonalProjection]
    (O : E →L[ℂ] E) {v w : E} (hv : v ∈ C) (hw : w ∈ C) (hv0 : v ≠ 0) (hw0 : w ≠ 0) {a b : ℂ}
    (hva : O v = a • v) (hwb : O w = b • w) (hab : a ≠ b) :
    ¬∃ c : ℂ, C.starProjection * O * C.starProjection = c • C.starProjection := by
  rintro ⟨c, hc⟩
  have key : ∀ (u : E) (r : ℂ), u ∈ C → u ≠ 0 → O u = r • u → r = c := fun u r hu hu0 hur => by
    have h1 := congrArg (fun T : E →L[ℂ] E => T u) hc
    simp only [mul_apply_eq_comp, smul_apply, Submodule.starProjection_eq_self_iff.mpr hu, hur,
      map_smul] at h1
    exact smul_left_injective ℂ hu0 h1
  exact hab ((key v a hv hv0 hva).trans (key w b hw hw0 hwb).symm)

/-- Every operator acts as a scalar on a one-dimensional subspace, after projecting back. -/
theorem exists_starProjection_span_singleton_mul_mul_eq_smul (ψ : E)
    [(Submodule.span ℂ {ψ}).HasOrthogonalProjection] (O : E →L[ℂ] E) :
    ∃ c : ℂ, (Submodule.span ℂ {ψ}).starProjection * O * (Submodule.span ℂ {ψ}).starProjection =
      c • (Submodule.span ℂ {ψ}).starProjection := by
  refine ⟨inner ℂ ψ (O ψ) / inner ℂ ψ ψ, starProjection_mul_mul_eq_smul_of_span (fun _ : Unit => ψ)
    _ (by rw [Set.range_const]) O _ fun _ _ => ?_⟩
  by_cases hψ : ψ = 0
  · simp [hψ]
  · rw [div_mul_cancel₀ _ (inner_self_ne_zero.mpr hψ)]

end Quantum
