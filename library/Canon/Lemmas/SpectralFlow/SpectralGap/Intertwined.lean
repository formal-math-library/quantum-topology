/-
Gaps of operators intertwined by isometric changes of coordinates.
-/
import Canon.Lemmas.SpectralFlow.SpectralGap.Basic

/-!
# Intertwined operators in a gap

A change of coordinates which keeps the inner product of the targets and carries one operator
and inclusion into another carries its gap.

## Main results

* `SpectralFlow.GapResolvent.of_intertwined`: the gap.
-/

open Set Module
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow.GapResolvent

variable {X X' 𝓗 𝓗' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
  [NormedAddCommGroup 𝓗'] [InnerProductSpace ℝ 𝓗'] {j T : X →L[ℝ] 𝓗} {j' T' : X' →L[ℝ] 𝓗'}
  {g : ℝ}

/-- **An intertwined operator has the same gap.** -/
theorem of_intertwined (h : GapResolvent j T g) (U : 𝓗 ≃ₗᵢ[ℝ] 𝓗') (V : X ≃ₗ[ℝ] X')
    (hj : ∀ a, j' (V a) = U (j a)) (hT : ∀ a, T' (V a) = U (T a)) : GapResolvent j' T' g := by
  have hc : ∀ (c : ℝ) a, (T' - c • j') (V a) = U ((T - c • j) a) := fun c a => by
    simp [hj, hT]
  have hinj : ∀ c : ℝ, Function.Injective (T' - c • j') ↔ Function.Injective (T - c • j) :=
    fun c => ⟨fun hi a b hab => V.injective (hi (by rw [hc, hc, hab])), fun hi a' b' hab => by
      obtain ⟨a, rfl⟩ := V.surjective a'
      obtain ⟨b, rfl⟩ := V.surjective b'
      rw [hc, hc] at hab
      rw [hi (U.injective hab)]⟩
  refine ⟨fun a' b' hab => ?_, fun a' b' => ?_, fun c hg hi => ?_, fun c hg => ?_, fun b hb => ?_⟩
  · obtain ⟨a, rfl⟩ := V.surjective a'
    obtain ⟨b, rfl⟩ := V.surjective b'
    rw [hj, hj] at hab
    rw [h.injective (U.injective hab)]
  · obtain ⟨a, rfl⟩ := V.surjective a'
    obtain ⟨b, rfl⟩ := V.surjective b'
    rw [hj, hT, hj, hT, U.inner_map_map, U.inner_map_map, h.symm]
  · have hb := h.bijective_of_injective c hg ((hinj c).1 hi)
    refine ⟨hi, fun y => ?_⟩
    obtain ⟨a, ha⟩ := hb.2 (U.symm y)
    exact ⟨V a, by rw [hc, ha, U.apply_symm_apply]⟩
  · have := h.finite_kernel c hg
    refine Module.Finite.of_surjective
      ((V : X →ₗ[ℝ] X').restrict
        (p := LinearMap.ker ((T : X →ₗ[ℝ] 𝓗) - c • (j : X →ₗ[ℝ] 𝓗)))
        (q := LinearMap.ker ((T' : X' →ₗ[ℝ] 𝓗') - c • (j' : X' →ₗ[ℝ] 𝓗'))) fun a ha => ?_)
      fun a' => ?_
    · rw [LinearMap.mem_ker] at ha ⊢
      exact (hc c a).trans (by rw [show (T - c • j) a = 0 from ha, map_zero])
    · obtain ⟨a, ha⟩ := V.surjective a'
      refine ⟨⟨a, LinearMap.mem_ker.2 (U.injective ?_)⟩, Subtype.ext ha⟩
      rw [map_zero]
      exact (hc c a).symm.trans (by rw [ha]; exact a'.2)
  · refine (h.finite_eigenvalues b hb).subset fun μ hμ => ⟨hμ.1, fun hi => hμ.2 ((hinj μ).2 hi)⟩

end SpectralFlow.GapResolvent

end
