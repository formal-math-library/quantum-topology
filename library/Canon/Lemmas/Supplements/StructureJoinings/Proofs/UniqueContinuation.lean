/-
There is exactly one continuation map of Floer groups between two generic paths.
-/
import Canon.Lemmas.FloerTheory.Naturality.Proofs.ContinuationEdge
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.SurfaceUniqueness

/-!
# Uniqueness of continuation maps

A continuation map of Floer groups is given by some regular family over the strip.  The chain maps
of two regular families between generic paths are homotopic, so the continuation map depends neither
on the family nor on the set of structures in which the family lies.

## Main results

* `Supplements.StructureJoinings.exists_isContinuationMap_iff_eq`: there is exactly one
  continuation map.
-/

open scoped Manifold ContDiff ENNReal Polynomial
open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality

namespace Supplements.StructureJoinings

/-- **The continuation map** between two generic paths exists, is bijective and is unique: it
depends neither on the regular family over the strip nor on the set of structures in which the
family lies. -/
theorem exists_isContinuationMap_iff_eq {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
    {n : FloerVertex X f s} {J : n.diagram.StructurePath} (hJ : J ∈ GenericPaths n.diagram) :
    ∃ m : n.diagram.homology n.path f (n.diagram.spinGenerators s) →ₗ[(ZMod 2)[X]]
        n.diagram.homology J f (n.diagram.spinGenerators s),
      Function.Bijective m ∧
        ∀ m', (∃ U, IsContinuationMap n.diagram U f s n.path J m') ↔ m' = m := by
  obtain ⟨m, hc, hb⟩ := FloerTheory.ContinuationEdge.exists_bijective_of_mem_genericPaths
    n.isAdmissible n.mem_generic hJ
  refine ⟨m, hb, fun m' => ⟨fun ⟨U, T, K, hK, hreg, hm⟩ => ?_, fun h => h ▸ ⟨univ, hc⟩⟩⟩
  obtain ⟨T', K', hK', hreg', hm'⟩ := hc
  rcases Nat.eq_zero_or_pos (n.diagram.genus + 1 - 1) with hd | hd
  · have : Subsingleton (Fin (n.diagram.genus + 1 - 1) → ℂ) :=
      ⟨fun a b => funext fun k => (Fin.cast hd k).elim0⟩
    have e : K = K' := funext fun r => funext fun t => funext fun x => ContinuousLinearMap.ext
      fun v => Subsingleton.elim (α := Fin (n.diagram.genus + 1 - 1) → ℂ) _ _
    exact hm.unique (e ▸ hm')
  · have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    obtain ⟨χ, hχ⟩ := exists_isChernFunction_inclusion n.diagram s
    have hQ := isSidedClass_spinTuples hd hχ
    have hR := hasReferences_spinTuples hd hχ
    exact hm.eq_of_areEquivariantlyHomotopic hm' ((isIdentification_of_isStripFamily (hJ := hJ)
      hQ hR hχ hK hreg (IsEquivariantChainMap.homotopic ⟨hm.2.1, hm.1⟩)
      (isOver_self hd)).areHomotopic (isIdentification_of_isStripFamily (hJ := hJ) hQ hR hχ hK'
        hreg' (IsEquivariantChainMap.homotopic ⟨hm'.2.1, hm'.1⟩) (isOver_self hd)))

end Supplements.StructureJoinings
