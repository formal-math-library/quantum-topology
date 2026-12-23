/-
The coefficients of the orbit series from the orbit pieces.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Orbit.Pieces

/-!
# Coefficients of the orbit series

The orbit pieces turn a coefficient of the series of a conjugation invariant function into a
combination, with Euler characteristics as weights, of its values at finitely many pairs, all with
the residual polynomial as characteristic polynomial.  So the series are linear in the function.

## Main results

* `SkeinStructure.PlaneCurve.exists_coeff_orbitSeries_eq_sum`
-/

open Set Module Polynomial
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- **A coefficient of an orbit series is a combination of values at fixed pairs.** -/
theorem exists_coeff_orbitSeries_eq_sum (f : Polynomial (PowerSeries ℂ)) (hf : f.Monic) (l : ℕ) :
    ∃ (N : ℕ) (m : Fin N → ℤ) (a : Fin N → End ℂ (Fin f.natDegree → ℂ))
      (η : Fin N → Dual ℂ (Fin f.natDegree → ℂ)),
      (∀ k, LinearMap.charpoly (a k) = f.map PowerSeries.constantCoeff) ∧
      ∀ {A : Type} [CommRing A] (φ : ∀ d : ℕ, End ℂ (Fin d → ℂ) → Dual ℂ (Fin d → ℂ) → A),
        (∀ d (e : (Fin d → ℂ) ≃ₗ[ℂ] Fin d → ℂ) a η,
          φ d (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap) (η ∘ₗ e.symm.toLinearMap) = φ d a η) →
        PowerSeries.coeff l (orbitSeries φ f) = ∑ k, m k • φ f.natDegree (a k) (η k) := by
  classical
  obtain ⟨N, P, a, η, g, ψ, hU, hd, hc, -, -, hframe⟩ := exists_orbitPieces f hf l
  let e := (Fintype.equivFin {k // (P k).Nonempty}).symm
  have hmem : ∀ {k W}, W ∈ P k → W ∈ idealSubspaces f l := fun hW =>
    hU ▸ mem_iUnion.2 ⟨_, hW⟩
  refine ⟨_, fun i => subspaceChi (P (e i).1), fun i => a (e i).1, fun i => η (e i).1,
    fun i => ?_, fun {A} _ φ hφ => ?_⟩
  · obtain ⟨W, hW⟩ := (e i).2
    have hv := (hframe _ W hW).idealValue_eq hf (hmem hW)
      (ψ := fun _ b _ => LinearMap.charpoly b) fun _ e b _ => by
        rw [← LinearMap.comp_assoc, ← LinearEquiv.conj_apply, LinearEquiv.charpoly_conj]
    rw [idealValue, dif_pos ⟨(hmem hW).2.1, shifted_le_ker_topCoeff W⟩,
      dif_pos (shifted_le_comap_mulY hf (hmem hW).2.1)] at hv
    rw [← hv]
    dsimp only
    rw [← LinearMap.comp_assoc, ← LinearEquiv.conj_apply, LinearEquiv.charpoly_conj,
      charpoly_mapQ_mulY hf (hmem hW)]
  · rw [orbitSeries, PowerSeries.coeff_mk, subspaceSum_eq_sum (fun i => P (e i).1)
      (fun i => φ f.natDegree (a (e i).1) (η (e i).1)) (fun i => hc _)
      (fun i j h => hd fun h' => h (e.injective (Subtype.ext h'))) ?_
      fun i W hW => (hframe _ W hW).idealValue_eq hf (hmem hW) hφ]
    rw [hU]
    ext W
    simp only [mem_iUnion]
    exact ⟨fun ⟨k, hk⟩ => ⟨e.symm ⟨k, W, hk⟩, by rwa [Equiv.apply_symm_apply]⟩,
      fun ⟨i, hi⟩ => ⟨_, hi⟩⟩

end SkeinStructure.PlaneCurve

end
