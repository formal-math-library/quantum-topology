import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Exchange
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph

/-!
# Cut systems as large as a maximal one are maximal

Twists carry any cut system onto any other with equally many curves, so one with as many curves as
a maximal one is maximal.

## Main results

* `IsCutSystem.not_isPreconnected_of_cutVertex`, `CutVertex.ofCutSystem`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {n : ℕ} {x : Fin n → SimpleClosedCurve (𝓡 2) F}

/-- A cut system with as many curves as a maximal one leaves room for no further curve. -/
theorem IsCutSystem.not_isPreconnected_of_cutVertex (o : ManifoldOrientation (𝓡 2) F)
    (v : CutVertex n F) (hx : IsCutSystem x) (γ : SimpleClosedCurve (𝓡 2) F)
    (hγ : ∀ i, Disjoint (x i).range γ.range) : ¬IsPreconnected ((⋃ i, (x i).range)ᶜ \ γ.range) := by
  intro hpre
  obtain ⟨T, hT, hTx⟩ := exists_isTwistGenerated_image_eq o v.isCutSystem hx
  obtain ⟨γ', hγ', -⟩ := γ.exists_map hT
  have hr : γ'.range = T '' γ.range := by
    rw [SimpleClosedCurve.range, SimpleClosedCurve.range, hγ', range_comp]
  refine v.maximal γ' (fun i => ?_) ?_
  · rw [hr, ← hTx i]
    exact (disjoint_image_iff hT.bijective.1).2 (hγ i)
  · rw [hr, ← iUnion_congr hTx, ← image_iUnion, ← image_compl_eq hT.bijective,
      ← image_sdiff hT.bijective.1]
    exact hpre.image T hT.contMDiff.continuous.continuousOn

/-- A cut system with as many curves as a maximal one, as a maximal one. -/
def CutVertex.ofCutSystem (o : ManifoldOrientation (𝓡 2) F) (v : CutVertex n F)
    (hx : IsCutSystem x) : CutVertex n F :=
  ⟨x, hx, hx.not_isPreconnected_of_cutVertex o v⟩

end Canon
