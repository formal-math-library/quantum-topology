/-
All regular families over the strip give one isomorphism of Floer groups.
-/
import Canon.Lemmas.Supplements.StructureJoinings.Proofs.ContinuationMaps
import Canon.Lemmas.Supplements.StructureJoinings.Proofs.UniqueContinuation

/-!
# The maps of regular families over the strip

The map of complexes that counts the holomorphic strips of a regular family between two generic
paths is a chain map and induces an isomorphism of Floer groups, the same one for all families.

## Main results

* `Supplements.StructureJoinings.exists_bijective_forall_inducesOnHomology`: the isomorphism.
-/

open scoped Manifold ContDiff ENNReal Polynomial
open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality

namespace Supplements.StructureJoinings

/-- **The map of every regular family** over the strip between two generic paths is a chain map
that induces an isomorphism of Floer groups, and this isomorphism is the same for all regular
families. -/
theorem exists_bijective_forall_inducesOnHomology {X : BasedThreeManifold} {f : Flavour}
    {s : X.SpinClass} {n : FloerVertex X f s} {J : n.diagram.StructurePath}
    (hJ : J ∈ GenericPaths n.diagram) :
    ∃ m : n.diagram.homology n.path f (n.diagram.spinGenerators s) →ₗ[(ZMod 2)[X]]
        n.diagram.homology J f (n.diagram.spinGenerators s),
      Function.Bijective m ∧ ∀ U T K,
        IsStripFamily (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) n.diagram.marked
            n.diagram.nearDiagonal n.diagram.metric U n.path J T K →
          IsRegularStripFamily (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) K →
            InducesOnHomology (continuationChainMap n.diagram f s K) m := by
  obtain ⟨m, hb, hm⟩ := exists_isContinuationMap_iff_eq hJ
  refine ⟨m, hb, fun U T K hK hreg => ?_⟩
  rcases Nat.eq_zero_or_pos (n.diagram.genus + 1 - 1) with hd | hd
  · have : Subsingleton (Fin (n.diagram.genus + 1 - 1) → ℂ) :=
      ⟨fun a b => funext fun k => (Fin.cast hd k).elim0⟩
    obtain ⟨_, _, K', -, -, h⟩ := (hm m).2 rfl
    have e : K' = K := funext fun r => funext fun t => funext fun x => ContinuousLinearMap.ext
      fun v => Subsingleton.elim (α := Fin (n.diagram.genus + 1 - 1) → ℂ) _ _
    exact e ▸ h
  · have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    obtain ⟨g, hg, -, -⟩ := exists_bijective_of_isStripFamily
      (A := AnalyticBridge.data n.diagram hd) rfl
      (0 : Fin 1) (by norm_num) ENNReal.ofNat_ne_top (isClassClosed_spinGenerators' hd s) f
      (FloerTheory.GenericPaths.hasDomainAntichain_of_isAdmissibleFor' hd n.isAdmissible)
      (hasStrongDomainAntichain_of_isAdmissibleFor n.diagram hd n.isAdmissible)
      (isLowRegular_vertex n hd _)
      (isLowRegular_vertex { n with path := J, mem_generic := hJ } hd _) hK
      fun x _ y _ φ u hu => hreg.1 x.1 x.2 y.1 y.2 φ u hu
    exact (hm g).1 ⟨U, T, K, hK, hreg, hg⟩ ▸ hg

end Supplements.StructureJoinings
