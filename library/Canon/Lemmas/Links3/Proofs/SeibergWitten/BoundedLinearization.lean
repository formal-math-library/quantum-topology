import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Operator

/-!
# The linearised Seiberg-Witten operator as a bounded operator

`SeibergWitten.linearizationL` is defined for configurations of class `L⁴` and takes values in
square integrable triples; the official `SeibergWitten.linearization` is defined for all
configurations and takes values in classes of functions. The first is the only operator that gives
the second when a square integrable triple is taken as a class of functions.

## Main result

* `Published3.Links.Linearization.eq_linearizationL_iff`
-/

open Set MeasureTheory Module Quaternion Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.Linearization

open SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **The bounded linearised operator.**  For a configuration `c` of class `L⁴` an operator from
`L²_1` to square integrable triples is `SeibergWitten.linearizationL` exactly when its values, as
classes of functions, are those of the official linearised operator. -/
theorem eq_linearizationL_iff (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 4 (frameVolume e))
    (T : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)) :
    T = linearizationL hE he hu c ↔ ∀ J, tripleGerm (frameVolume e) (T J) =
      linearization he u (fun x ↦ (c x).1) (fun x ↦ (c x).2) J := by
  have h := tripleGerm_linearizationL hE he hu c (.of_forall fun _ ↦ rfl)
  refine ⟨fun hT J ↦ by rw [hT]; exact h J, fun hT ↦ ContinuousLinearMap.ext fun J ↦ ?_⟩
  exact injective_tripleGerm _ ((hT J).trans (h J).symm)

end Published3.Links.Linearization
