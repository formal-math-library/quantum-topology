import Canon.Lemmas.MicrolocalSheaf.Geometry.HamiltonianFragmentation

/-!
# Change of coordinates and of parameters in a profile

A profile read through a linear isometry of the space and a smooth change of the parameter is a
small profile, and its fragment is the fragment read in the same way.

## Main statements

* `MicrolocalSheaf.IsSmallProfile.change`, `MicrolocalSheaf.IsSmallProfile.fragment_change`.
-/

open scoped ContDiff RealInnerProductSpace NNReal

noncomputable section

namespace MicrolocalSheaf

variable {P P' E E' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P'] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E']

/-- A profile read through an isometry of the space and a change of the parameter. -/
def changeProfile (φ : P' → P) (L : E' ≃ₗᵢ[ℝ] E) (χ : P × E × E → ℝ) (q : P' × E' × E') : ℝ :=
  χ (φ q.1, L q.2.1, L q.2.2)

variable {φ : P' → P} {χ : P × E × E → ℝ} (hφ : ContDiff ℝ ∞ φ) (L : E' ≃ₗᵢ[ℝ] E)
include hφ

/-- The gradients of a profile after a change of coordinates. -/
theorem grad_changeProfile (hχ : Differentiable ℝ χ) (q : P' × E' × E') :
    gradBase (changeProfile φ L χ) q = L.symm (gradBase χ (φ q.1, L q.2.1, L q.2.2)) ∧
      gradFib (changeProfile φ L χ) q = L.symm (gradFib χ (φ q.1, L q.2.1, L q.2.2)) := by
  have hG : HasFDerivAt (fun z : P' × E' × E' ↦ (φ z.1, L z.2.1, L z.2.2))
      (((fderiv ℝ φ q.1).comp (.fst ℝ P' (E' × E'))).prod
        (((L : E' →L[ℝ] E).comp ((ContinuousLinearMap.fst ℝ E' E').comp
          (.snd ℝ P' (E' × E')))).prod
          ((L : E' →L[ℝ] E).comp ((ContinuousLinearMap.snd ℝ E' E').comp
            (.snd ℝ P' (E' × E')))))) q :=
    (((hφ.differentiable (by simp)) q.1).hasFDerivAt.comp q hasFDerivAt_fst).prodMk
      (((L : E' →L[ℝ] E).hasFDerivAt.comp q (hasFDerivAt_fst.comp q hasFDerivAt_snd)).prodMk
        ((L : E' →L[ℝ] E).hasFDerivAt.comp q (hasFDerivAt_snd.comp q hasFDerivAt_snd)))
  have hd := (hχ (φ q.1, L q.2.1, L q.2.2)).hasFDerivAt.comp q hG
  constructor <;> refine ext_inner_right ℝ fun b ↦ ?_
  · rw [inner_gradBase, show fderiv ℝ (changeProfile φ L χ) q = _ from hd.fderiv,
      ← L.inner_map_map (L.symm _) b, LinearIsometryEquiv.apply_symm_apply, inner_gradBase]
    simp
  · rw [inner_gradFib, show fderiv ℝ (changeProfile φ L χ) q = _ from hd.fderiv,
      ← L.inner_map_map (L.symm _) b, LinearIsometryEquiv.apply_symm_apply, inner_gradFib]
    simp

/-- A small profile stays small. -/
theorem IsSmallProfile.change (h : IsSmallProfile χ) :
    IsSmallProfile (changeProfile φ L χ) := by
  have hL : LipschitzWith 1 fun v : E' × E' ↦ (L v.1, L v.2) := by
    refine LipschitzWith.of_dist_le_mul fun v w ↦ ?_
    simp [Prod.dist_eq]
  refine ⟨h.smooth.comp ((hφ.comp contDiff_fst).prodMk
    ((L.contDiff.comp (contDiff_fst.comp contDiff_snd)).prodMk
      (L.contDiff.comp (contDiff_snd.comp contDiff_snd)))), fun q ↦ h.abs_le _, fun p ↦ ?_,
    fun p ↦ ?_, fun p ↦ ?_⟩
  · simpa [changeProfile, Function.comp_def] using (h.lipschitz (φ p)).comp hL
  · simpa [(grad_changeProfile hφ L h.differentiable _).1, Function.comp_def] using
      L.symm.lipschitz.comp ((h.lipschitz_gradBase (φ p)).comp hL)
  · simpa [(grad_changeProfile hφ L h.differentiable _).2, Function.comp_def] using
      L.symm.lipschitz.comp ((h.lipschitz_gradFib (φ p)).comp hL)

/-- The fragment of the changed profile is the fragment read through the change. -/
theorem IsSmallProfile.fragment_change [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (h : IsSmallProfile χ) {p : P'} {x ξ : E'} (hξ : ξ ≠ 0) :
    fragment (changeProfile φ L χ) (p, x, ξ) =
      Prod.map L.symm L.symm (fragment χ (φ p, L x, L ξ)) := by
  have hξ' : L ξ ≠ 0 := fun e ↦ hξ (L.injective (e.trans (map_zero L).symm))
  have hT := h.transforms_forward (p := φ p) (x := L x) hξ'
  have hf : forward (changeProfile φ L χ) (p, x, ξ) =
      Prod.map L.symm L.symm (forward χ (φ p, L x, L ξ)) := by
    refine (((h.change hφ L).transforms_iff_forward hξ).1 ?_).symm
    obtain ⟨c, hc, h1, h2, h3⟩ := hT
    have hw : L (L.symm (forward χ (φ p, L x, L ξ)).1 - x) =
        (forward χ (φ p, L x, L ξ)).1 - L x := by simp
    refine ⟨c, hc, ?_, ?_, ?_⟩
    · rw [Prod.map_fst, changeProfile, hw, ← h1, ← hw, L.norm_map]
    · dsimp only
      rw [(grad_changeProfile hφ L h.differentiable _).1,
        (grad_changeProfile hφ L h.differentiable _).2]
      apply L.injective
      simp only [map_smul, map_add, map_sub, LinearIsometryEquiv.apply_symm_apply, Prod.map_fst]
      exact h2
    · dsimp only
      rw [(grad_changeProfile hφ L h.differentiable _).2]
      apply L.injective
      simp only [map_smul, map_sub, LinearIsometryEquiv.apply_symm_apply, Prod.map_fst,
        Prod.map_snd]
      exact h3
  have hdir : direction (L.symm (forward χ (φ p, L x, L ξ)).2) =
      L.symm (direction (forward χ (φ p, L x, L ξ)).2) := by
    simp [direction, map_smul]
  simp only [fragment, hf, Prod.map_fst, Prod.map_snd, hdir, ← map_sub]
  rfl

end MicrolocalSheaf
