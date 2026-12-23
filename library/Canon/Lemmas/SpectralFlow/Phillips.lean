/-
Phillips' spectral flow of a path of bounded self-adjoint operators and the spectral flow of a
family of partially defined operators.
-/
import Canon.Analysis.InnerProductSpace.PhillipsFlow
import Canon.Analysis.SpectralFlow
import Canon.Lemmas.SpectralFlow.Flow
import Canon.Lemmas.SpectralFlow.SelfAdjoint

/-!
# The two spectral flows agree

`ContinuousLinearMap.IsSpectralFlow` is the spectral flow of a norm-continuous path of bounded
self-adjoint operators on a Hilbert space over `𝕜 = ℝ` or `ℂ`, counted on a subdivision with
windows as Phillips does.  `SpectralFlow.IsSpectralFlow` is the spectral flow of a family of
partially defined operators in a vector space over `𝕜`, counted on a partition with gap levels.
Both count eigenvalues with their multiplicity over `𝕜`.  The levels of a subdivision with
windows are gap levels, so a spectral flow of a path in the first sense is the spectral flow of
the family of its operators in the second sense.

## Main results

* `ContinuousLinearMap.IsSpectralFlow.IsWindow.eigenCount_Icc`: the two counts at a level with
  a window.
* `ContinuousLinearMap.IsSpectralFlow.isSpectralFlow_projIcc`: the two spectral flows agree.
-/

namespace ContinuousLinearMap

open Set Module

variable {𝕜 𝓗 : Type*} [RCLike 𝕜] [NormedAddCommGroup 𝓗] [InnerProductSpace 𝕜 𝓗]
  [CompleteSpace 𝓗]

omit [CompleteSpace 𝓗] in
/-- For a level `a` with a window for `T`, the number of eigenvalues of `T` in `[0, a]` in the
sense of `SpectralFlow.eigenCount` is the count of `T` in `[0, a)`. -/
theorem IsSpectralFlow.IsWindow.eigenCount_Icc {T : 𝓗 →L[𝕜] 𝓗} {a : ℝ}
    (h : IsSpectralFlow.IsWindow T a) :
    SpectralFlow.eigenCount ((T : 𝓗 →ₗ[𝕜] 𝓗).toPMap ⊤) (Icc 0 a) =
      IsSpectralFlow.count T a := by
  have hbot : Module.End.eigenspace (T : Module.End 𝕜 𝓗) ((a : ℝ) : 𝕜) = ⊥ := by
    by_contra hne
    exact h.1 (mem_spectrum_of_eigenspace_ne_bot hne)
  have hsup : (⨆ μ ∈ Icc 0 a, Module.End.eigenspace (T : Module.End 𝕜 𝓗) ((μ : ℝ) : 𝕜)) =
      ⨆ μ ∈ Ico 0 a, Module.End.eigenspace (T : Module.End 𝕜 𝓗) ((μ : ℝ) : 𝕜) := by
    refine le_antisymm (iSup₂_le fun μ hμ => ?_) (biSup_mono Ico_subset_Icc_self)
    rcases hμ.2.eq_or_lt with rfl | hlt
    · rw [hbot]
      exact bot_le
    · exact le_biSup (fun μ : ℝ => Module.End.eigenspace (T : Module.End 𝕜 𝓗) ((μ : ℝ) : 𝕜))
        ⟨hμ.1, hlt⟩
  rw [SpectralFlow.eigenCount_toPMap_eq_finrank, hsup]
  rfl

/-- The level of a piece of a subdivision with windows is a gap level of the path over the
piece. -/
theorem IsSpectralFlow.isGapLevel_projIcc {B : unitInterval → 𝓗 →L[𝕜] 𝓗} (hB : Continuous B)
    (hsa : ∀ t, IsSelfAdjoint (B t)) {u v : unitInterval} {a : ℝ} (ha : 0 < a)
    (hw : ∀ s ∈ Icc u v, IsSpectralFlow.IsWindow (B s) a) :
    SpectralFlow.IsGapLevel (fun s : ℝ =>
      (B (projIcc 0 1 zero_le_one s) : 𝓗 →ₗ[𝕜] 𝓗).toPMap ⊤) u v a := by
  have hmem : ∀ s ∈ Icc (u : ℝ) v, projIcc 0 1 zero_le_one s ∈ Icc u v := by
    intro s hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨u.2.1.trans hs.1, hs.2.trans v.2.2⟩
    rw [projIcc_of_mem _ hs01]
    exact ⟨hs.1, hs.2⟩
  exact SpectralFlow.isGapLevel_of_isSelfAdjoint
    (B := fun s : ℝ => B (projIcc 0 1 zero_le_one s)) ha
    ((hB.comp continuous_projIcc).continuousOn) (fun s _ => hsa _)
    (fun s hs => (hw _ (hmem s hs)).1) (fun s hs => (hw _ (hmem s hs)).2.1)
    (fun s hs => (hw _ (hmem s hs)).2.2.1) (fun s hs => (hw _ (hmem s hs)).2.2.2)

/-- The sum of a subdivision with windows is the spectral flow of the path, in the sense of
`SpectralFlow.IsSpectralFlow`, over the interval that the subdivision covers. -/
theorem isSpectralFlow_projIcc_of_subdivision {B : unitInterval → 𝓗 →L[𝕜] 𝓗}
    (hB : Continuous B) (hsa : ∀ t, IsSelfAdjoint (B t)) :
    ∀ (k : ℕ) (t : Fin (k + 1) → unitInterval) (a : Fin k → ℝ), Monotone t →
      (∀ i, 0 < a i ∧
        ∀ s ∈ Icc (t i.castSucc) (t i.succ), IsSpectralFlow.IsWindow (B s) (a i)) →
      SpectralFlow.IsSpectralFlow (fun s : ℝ =>
          (B (projIcc 0 1 zero_le_one s) : 𝓗 →ₗ[𝕜] 𝓗).toPMap ⊤)
        (t 0) (t (Fin.last k))
        (∑ i, ((IsSpectralFlow.count (B (t i.succ)) (a i) : ℤ) -
          IsSpectralFlow.count (B (t i.castSucc)) (a i))) := by
  intro k
  induction k with
  | zero =>
    intro t a _ _
    simpa using SpectralFlow.IsSpectralFlow.refl _ (t 0 : ℝ)
  | succ k ih =>
    intro t a hmono hwin
    have h1 := ih (fun j => t j.castSucc) (fun i => a i.castSucc)
      (hmono.comp Fin.strictMono_castSucc.monotone)
      (fun i => by simpa only [Fin.succ_castSucc] using hwin i.castSucc)
    have hlast := hwin (Fin.last k)
    have hle := hmono (Fin.castSucc_le_succ (Fin.last k))
    have h2 := h1.snoc hle (IsSpectralFlow.isGapLevel_projIcc hB hsa hlast.1 hlast.2)
    have e1 := (hlast.2 _ (right_mem_Icc.2 hle)).eigenCount_Icc
    have e0 := (hlast.2 _ (left_mem_Icc.2 hle)).eigenCount_Icc
    simp only [projIcc_val] at h2
    rw [e1, e0, Fin.castSucc_zero] at h2
    rw [Fin.sum_univ_castSucc, ← Fin.succ_last]
    simp only [Fin.succ_castSucc]
    exact h2

/-- **The two spectral flows agree.**  If `n` is the spectral flow of a path `B` of bounded
self-adjoint operators on a Hilbert space over `𝕜`, then `n` is the spectral flow over `[0, 1]`
of the family of the `B t` in the sense of `SpectralFlow.IsSpectralFlow`. -/
theorem IsSpectralFlow.isSpectralFlow_projIcc {B : unitInterval → 𝓗 →L[𝕜] 𝓗} {n : ℤ}
    (h : IsSpectralFlow B n) :
    SpectralFlow.IsSpectralFlow (fun s : ℝ =>
      (B (projIcc 0 1 zero_le_one s) : 𝓗 →ₗ[𝕜] 𝓗).toPMap ⊤) 0 1 n := by
  obtain ⟨hB, hsa, k, t, a, ht0, ht1, hmono, hwin, rfl⟩ := h
  have := isSpectralFlow_projIcc_of_subdivision hB hsa k t a hmono hwin
  rwa [ht0, ht1] at this

end ContinuousLinearMap
