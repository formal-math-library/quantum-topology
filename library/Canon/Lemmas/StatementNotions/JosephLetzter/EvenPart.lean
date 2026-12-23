/-
The ad-locally finite elements of even parity lie in the image of Rosso's map.
-/
import Canon.Lemmas.StatementNotions.JosephLetzter.Localisation

/-!
# Even elements that are locally finite for the adjoint action

An element of even parity that lies in a finite-dimensional subspace stable under the adjoint action
lies in the image of Rosso's map (`StatementNotions.mem_rossoImage_of_parityProj`).
-/

universe u

open Hopf Hopf.RibbonCompletion QuantumGroup
open QuantumGroup.LatticeDatum (weightLattice)

namespace StatementNotions

variable {I : Type} {C : CartanDatum I} {k : Type u} [Field k] {t : kˣ}
  {χ : (I → ℤ) → (I → ℤ) → kˣ} {𝓡 : RibbonCompletion k (Uq k t (weightLattice C))} [𝓡.LOperators]
  (h𝓡 : HasExtremeValues χ 𝓡) [Fintype I] [DecidableEq I]
  (hχ : Uq.IsTorusForm t (weightLattice C) χ) (hC : C.IsFiniteType)
  (hq : ∀ n : ℕ, n ≠ 0 → t ^ n ≠ 1)
include h𝓡 hχ hC hq

/-- **The even part.** An element of even parity in a finite-dimensional subspace stable under the
adjoint action lies in the image of Rosso's map. -/
theorem mem_rossoImage_of_parityProj {N : Submodule k (Uq k t (weightLattice C))}
    [Module.Finite k N] (hN : ∀ a, ∀ z ∈ N, Hopf.adjoint k a z ∈ N) {y : Uq k t (weightLattice C)}
    (hy : y ∈ N) (h0 : parityProj C k t 0 y = y) : y ∈ rossoImage 𝓡 := by
  classical
  let Y := N ⊓ LinearMap.eqLocus (parityProj C k t 0) LinearMap.id
  have hY : Y.FG := (Submodule.fg_iff_finiteDimensional _).mpr
    (Submodule.finiteDimensional_of_le inf_le_left)
  obtain ⟨s, hs⟩ := hY
  choose x hx using exists_parityProj_mul_dominantK_mem h𝓡 hχ hC hq
  refine mem_rossoImage_of_mul_K_mem h𝓡 hχ hC hq (Y := Y) (fun a z hz => ⟨hN a z hz.1, ?_⟩)
    (∑ z ∈ s, x z) (fun z hz => ?_) y ⟨hy, h0⟩
  · exact (parityProj_adjoint 0 a z).trans (congrArg _ hz.2)
  · change z ∈ (Subalgebra.toSubmodule (rossoImage 𝓡)).comap
      (LinearMap.mulRight k (dominantK C k t (∑ z ∈ s, x z)))
    refine (hs.symm ▸ Submodule.span_le.mpr fun z hz => ?_ : Y ≤ _) hz
    rw [← Finset.add_sum_erase s x hz]
    have h := hx z
    rw [show parityProj C k t 0 z = z from (hs ▸ Submodule.subset_span hz : z ∈ Y).2] at h
    exact mul_dominantK_add_mem h𝓡 hχ hC hq h _

end StatementNotions
