/-
Symplectic submanifolds of a Hermitian vector space as symplectic manifolds.
-/
import Canon.Lemmas.Manifold.SubmersionDescent
import Canon.Lemmas.Symplectic.EmbeddedIsotopy
import Canon.Published3.Complex.KahlerSquare

/-!
# Symplectic submanifolds as symplectic manifolds

A submanifold of a Hermitian vector space, given as an embedded manifold `M`, is symplectic exactly
when the form of the space restricts to a symplectic form of `M`.

## Main result

* `EmbeddedKahler.isSymplecticSubmanifold_range_iff`
-/

open Function Manifold Set
open scoped ContDiff

namespace EmbeddedKahler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {I : ModelWithCorners ℝ E₀ H₀} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H₀ M] [IsManifold I ∞ M] {ι : M → E}

/-- **Symplectic submanifolds.**  A submanifold of a Hermitian space that is the image of a manifold
`M` under an embedding is symplectic exactly when the form of the space restricts to a symplectic
form of `M`. -/
theorem isSymplecticSubmanifold_range_iff (hι : IsSmoothEmbedding I 𝓘(ℝ, E) ∞ ι) {d : ℕ}
    (hd : HigherBord.IsSubmanifold d (range ι)) :
    IsSymplecticSubmanifold (range ι) ↔ ∃ σ : SymplecticForm I M, ∀ x v w, σ.toFun x ![v, w] =
      @symplecticForm E _ _ (mfderiv I 𝓘(ℝ, E) ι x v) (mfderiv I 𝓘(ℝ, E) ι x w) := by
  have hinj : ∀ x, Injective (mfderiv I 𝓘(ℝ, E) ι x) := fun x => by
    obtain ⟨_, _, r, _, _, hr⟩ := exists_leftInverse_mfderiv hι x
    exact LeftInverse.injective hr
  refine ⟨fun h => ?_, fun ⟨σ, hσ⟩ => ⟨inferInstance, ⟨d, hd⟩, ?_⟩⟩
  · let β : E → E [⋀^Fin 2]→L[ℝ] ℝ := fun _ => Published3.kahlerForm E
    have hs : ∀ x, ContDiffWithinAt ℝ ∞ (formInChartB 𝓘(ℝ, E) (ι x) β) (range 𝓘(ℝ, E))
        (extChartAt 𝓘(ℝ, E) (ι x) (ι x)) := fun x =>
      contDiffWithinAt_const.congr_of_eventuallyEq
        (Filter.Eventually.of_forall (congrFun (formInChart_modelSpace 𝓘(ℝ, E) (ι x) β)))
        (congrFun (formInChart_modelSpace 𝓘(ℝ, E) (ι x) β) _)
    have h0 : _root_.extDeriv β = 0 := funext fun y => by
      rw [_root_.extDeriv, fderiv_fun_const]
      exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ)
    have hc : Manifold.extDeriv I (pullback I 𝓘(ℝ, E) ι β) = 0 := by
      funext x
      rw [extDeriv_pullback_apply (Filter.Eventually.of_forall fun y => hι.contMDiff y)
        ((hs x).differentiableWithinAt (by simp)), extDeriv_self, h0]
      rfl
    obtain ⟨σ, hσ⟩ := exists_symplecticForm (isSmoothForm_of_forall_contDiffWithinAt fun x =>
      contDiffWithinAt_formInChart_pullback (Filter.Eventually.of_forall fun y => hι.contMDiff y)
        (hs x)) hc fun x v hv => by
      refine hinj x ((h.nondegenerate _ (mem_range_self x) _
        ((mem_tangent_range_iff_mfderiv hι).2 ⟨v, rfl⟩) fun w hw => ?_).trans (map_zero _).symm)
      obtain ⟨w, rfl⟩ := (mem_tangent_range_iff_mfderiv hι).1 hw
      exact hv w
    exact ⟨σ, fun x v w => by rw [hσ]; rfl⟩
  · rintro _ ⟨x, rfl⟩ v hv h
    obtain ⟨v, rfl⟩ := (mem_tangent_range_iff_mfderiv hι).1 hv
    rw [σ.nondegenerate x v fun w => (hσ x v w).trans
      (h _ ((mem_tangent_range_iff_mfderiv hι).2 ⟨w, rfl⟩))]
    exact map_zero _

end EmbeddedKahler
