/-
The Seiberg-Witten moduli spaces of a closed four-manifold are compact.
-/
import Canon.Lemmas.Manifold.SpincFour.Operator.ConnectionExistence
import Canon.Lemmas.SeibergWitten.Four.Compactness.Representatives
import Canon.Lemmas.SeibergWitten.Four.Slice.Readings

/-!
# Compactness of the moduli spaces

The monopoles on the slice with bounded harmonic part meet every gauge class and form a
sequentially compact set of configurations in the smooth topology, so the moduli space, their
image, is compact.

## Main results

* `Manifold.SpincStructureFour.compactSpace_moduliSpace`: compactness.
-/

open Module Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.SpincStructureFour

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  [CompactSpace M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} (S : SpincStructureFour g o)

/-- **The moduli space of every smooth self-dual perturbation is compact.** -/
theorem compactSpace_moduliSpace {η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡 4) η) (hsd : IsSelfDual g o η) : CompactSpace (S.moduliSpace η) := by
  refine S.nonempty_determinantConnection.elim fun A => ?_
  refine A.exists_slice_representative.elim fun R hR => ?_
  refine S.compactSpace_moduliSpace_of_subseq
    {c | ∃ (a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) (ha : IsSmoothForm (𝓡 4) a)
      (φ : S.plusSections), c.1 = ⟨A.addForm a ha, φ⟩ ∧ codifferentialOne g o a = 0 ∧
        ∀ h ∈ harmonicForms g o 1,
          |formInner g o a h| ≤ R * Real.sqrt (formInner g o h h)}
    (fun c => ?_) fun c hc => ?_
  · obtain ⟨a, ha, φ, hg, hco, hb⟩ := hR.2 c.1
    exact ⟨⟨_, hg.isMonopole c.2⟩, ⟨a, ha, φ, rfl, hco, hb⟩, Quot.sound hg.symm⟩
  · choose hmon a ha φ he hco hb using hc
    refine (A.exists_subseq_tendsto_slicePoint_of_isMonopole ha hR.1 hco hb
      (η := fun _ => η) (fun _ => hη) (fun _ => hsd) hη hsd
      (@tendsto_const_nhds _ (smoothFormTopology (𝓡 4) M ℝ 2) _ η atTop)
      fun n => have e : c n = _ := he n; e ▸ hmon n).elim fun ψ h => ?_
    obtain ⟨a₀, ha₀, φ₀, hψ, hm, hc₀, hb₀, ht⟩ := h
    exact ⟨ψ, _, hm, hψ, ⟨a₀, ha₀, φ₀, rfl, hc₀, hb₀⟩,
      (A.tendsto_addForm_of_embed (fun n => ha (ψ n)) ha₀ ht).congr fun n => (show c (ψ n) = _ from he (ψ n)).symm⟩

end Manifold.SpincStructureFour
