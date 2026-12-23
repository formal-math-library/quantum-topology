/-
The maps of all regular families over the strip are composites of continuation maps.
-/
import Canon.Lemmas.Supplements.StructureJoinings.Proofs.ContinuationMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.SurfaceUniqueness

/-!
# Families over the strip outside a neighbourhood

A continuation map belongs to a regular family with values in one neighbourhood of the complex
structure.  The map of any other regular family between two generic paths is a composite of such
maps, as naturality maps on one surface are unique up to homotopy.

## Main results

* `Supplements.StructureJoinings.isSurfaceMap_of_isStripFamily`: maps of regular families.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality

namespace Supplements.StructureJoinings

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {n : FloerVertex X f s}
  {J : n.diagram.StructurePath}

/-- **The map of a regular family** between two generic paths is a composite of continuation
maps, up to homotopy. -/
theorem isSurfaceMap_of_isStripFamily {hJ : J ∈ GenericPaths n.diagram} {T : ℝ}
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) n.diagram.SymProduct)}
    {K : StripFamily 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) n.diagram.SymProduct}
    (hK : IsStripFamily (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) n.diagram.marked
      n.diagram.nearDiagonal n.diagram.metric U n.path J T K)
    (hreg : IsRegularStripFamily (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) K) {φ}
    (hφ : n.AreHomotopic { n with path := J, mem_generic := hJ } φ
      (continuationChainMap n.diagram f s K)) :
    IsSurfaceMap n { n with path := J, mem_generic := hJ } φ := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  rcases Nat.eq_zero_or_pos (n.diagram.genus + 1 - 1) with hd | hd
  · have : Subsingleton (Fin (n.diagram.genus + 1 - 1) → ℂ) :=
      ⟨fun a b => funext fun k => (Fin.cast hd k).elim0⟩
    obtain ⟨U', hU', hn⟩ := n.mem_generic.2.1
    refine .continuation φ ⟨U', hU', T, K, ⟨hK.1, fun r hr t => ⟨⟨(hK.2 r hr t).1.1, ?_⟩,
      (hK.2 r hr t).2⟩⟩, hreg, hφ⟩
    have e : K r t = n.path r := funext fun x => ContinuousLinearMap.ext fun v =>
      Subsingleton.elim (α := Fin (n.diagram.genus + 1 - 1) → ℂ) _ _
    exact e ▸ hn r hr
  · obtain ⟨J₁, hJ₁, φ₁, ψ, ⟨hφ₁, hc, hb⟩, hψ, -⟩ := exists_two_isContinuationChainMap (by omega) hJ
    obtain ⟨χ, hχ⟩ := exists_isChernFunction_inclusion n.diagram s
    have hQ := isSidedClass_spinTuples hd hχ
    have hR := hasReferences_spinTuples hd hχ
    have h := (isIdentification_of_isStripFamily hQ hR hχ hK hreg hφ (isOver_self hd)).areHomotopic
      (((IsSurfaceMap.continuation φ₁ hφ₁).trans (.continuation ψ hψ)).isIdentification hQ hR hχ
        (isOver_self hd))
    let e := LinearEquiv.ofBijective φ₁ hb
    have h₁ : φ ∘ₗ e.symm.toLinearMap ∘ₗ φ₁ = φ :=
      LinearMap.ext fun v => congrArg φ (e.symm_apply_apply v)
    have h₂ : (ψ ∘ₗ φ₁) ∘ₗ e.symm.toLinearMap = ψ :=
      LinearMap.ext fun v => congrArg ψ (e.apply_symm_apply v)
    obtain ⟨U₂, hU₂, T₂, K₂, hK₂, hreg₂, hom⟩ := hψ
    have h₃ := (h.comp_right (hc.symm hb)).trans (h₂ ▸ hom)
    rw [← h₁, ← LinearMap.comp_assoc]
    exact (IsSurfaceMap.continuation φ₁ hφ₁).trans
      (.continuation _ ⟨U₂, hU₂, T₂, K₂, hK₂, hreg₂, h₃⟩)

end Supplements.StructureJoinings
