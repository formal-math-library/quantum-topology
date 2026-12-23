/-
The continuation maps of Floer complexes form one homotopy class.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.EquivariantHomotopy
import Canon.Lemmas.Supplements.StructureJoinings.Proofs.RegularFamilyMap

/-!
# Uniqueness of continuation maps of complexes

The maps of complexes that count the holomorphic strips of two regular families between the same
generic paths are homotopic.  So the continuation maps of complexes form one homotopy class.

## Main results

* `Supplements.StructureJoinings.isContinuationChainMap_iff_areHomotopic`: the homotopy class.
-/

open scoped Manifold ContDiff ENNReal Polynomial
open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality

namespace Supplements.StructureJoinings

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {n : FloerVertex X f s}
  {J : n.diagram.StructurePath}

/-- The maps of complexes of two regular families between the same generic paths are homotopic. -/
theorem areHomotopic_continuationChainMap (hJ : J ∈ GenericPaths n.diagram) {U U' T T' K K'}
    (hK : IsStripFamily (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) n.diagram.marked
      n.diagram.nearDiagonal n.diagram.metric U n.path J T K)
    (hreg : IsRegularStripFamily (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) K)
    (hK' : IsStripFamily (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) n.diagram.marked
      n.diagram.nearDiagonal n.diagram.metric U' n.path J T' K')
    (hreg' : IsRegularStripFamily (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) K') :
    FloerVertex.AreHomotopic n ⟨n.diagram, J, n.inclusion_basepoint, n.isAdmissible, hJ⟩
      (continuationChainMap n.diagram f s K) (continuationChainMap n.diagram f s K') := by
  obtain ⟨m, -, hm⟩ := exists_bijective_forall_inducesOnHomology hJ
  have h := hm U T K hK hreg
  have h' := hm U' T' K' hK' hreg'
  rcases Nat.eq_zero_or_pos (n.diagram.genus + 1 - 1) with hd | hd
  · have : Subsingleton (Fin (n.diagram.genus + 1 - 1) → ℂ) :=
      ⟨fun a b => funext fun k => (Fin.cast hd k).elim0⟩
    obtain rfl : K = K' := funext fun r => funext fun t => funext fun x => ContinuousLinearMap.ext
      fun v => Subsingleton.elim (α := Fin (n.diagram.genus + 1 - 1) → ℂ) _ _
    exact IsEquivariantChainMap.homotopic ⟨h.2.1, h.1⟩
  · have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    obtain ⟨χ, hχ⟩ := exists_isChernFunction_inclusion n.diagram s
    have hQ := isSidedClass_spinTuples hd hχ
    have hR := hasReferences_spinTuples hd hχ
    exact (isIdentification_of_isStripFamily (hJ := hJ)
      hQ hR hχ hK hreg (IsEquivariantChainMap.homotopic ⟨h.2.1, h.1⟩)
      (isOver_self hd)).areHomotopic (isIdentification_of_isStripFamily (hJ := hJ) hQ hR hχ hK'
        hreg' (IsEquivariantChainMap.homotopic ⟨h'.2.1, h'.1⟩) (isOver_self hd))

/-- **The continuation maps of complexes form one homotopy class.**  They are the maps that are
equivariantly homotopic to any given one. -/
theorem isContinuationChainMap_iff_areHomotopic {hJ : J ∈ GenericPaths n.diagram}
    {φ ψ : n.Chains →ₗ[ZMod 2] FloerVertex.Chains
      (⟨n.diagram, J, n.inclusion_basepoint, n.isAdmissible, hJ⟩ : FloerVertex X f s)}
    (h : IsContinuationChainMap n J hJ φ) :
    IsContinuationChainMap n J hJ ψ ↔ FloerVertex.AreHomotopic n
      ⟨n.diagram, J, n.inclusion_basepoint, n.isAdmissible, hJ⟩ ψ φ := by
  obtain ⟨U, hU, T, K, hK, hreg, e⟩ := h
  refine ⟨fun ⟨U', _, T', K', hK', hreg', e'⟩ => ?_,
    fun e' => ⟨U, hU, T, K, hK, hreg, e'.trans e⟩⟩
  exact (e'.trans (areHomotopic_continuationChainMap hJ hK' hreg' hK hreg)).trans e.symm

end Supplements.StructureJoinings
