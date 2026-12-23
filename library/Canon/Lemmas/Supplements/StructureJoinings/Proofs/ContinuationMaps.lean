/-
Continuation maps between generic paths through a third one.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.StretchedMap
import Canon.Lemmas.Supplements.StripFamilies
import Canon.Lemmas.Supplements.StructureJoinings.Proofs.RegularInside
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerTheory.GenericPaths.VertexComplex
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.HeegaardFloer.Invariance.SpinGeneratorsClosed

/-!
# Continuation maps between any two generic paths

Two generic paths in one neighbourhood of the complex structure have a continuation map that is an
isomorphism of complexes.  Any two generic paths of a diagram are joined by two such maps, through a
third path in a neighbourhood with each of them.

## Main results

* `Supplements.StructureJoinings.exists_isContinuationChainMap_mem`: one neighbourhood.
* `Supplements.StructureJoinings.exists_two_isContinuationChainMap`: any two generic paths.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality

namespace Supplements.StructureJoinings

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {n : FloerVertex X f s}
  {J : n.diagram.StructurePath}

/-- **Continuation maps in one neighbourhood**: two generic paths in a neighbourhood of the complex
structure have a continuation map that is an isomorphism of complexes. -/
theorem exists_isContinuationChainMap_mem (hg : 0 < n.diagram.genus)
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) n.diagram.SymProduct)}
    (hU : GenericPaths.IsNeighbourhoodFor n.diagram U)
    (hn : ∀ r ∈ Icc (0 : ℝ) 1, n.path r ∈ U) (hJ : J ∈ GenericPaths n.diagram)
    (hJU : ∀ r ∈ Icc (0 : ℝ) 1, J r ∈ U) :
    ∃ φ, IsContinuationChainMap n J hJ φ ∧
      IsEquivariantChainMap n.chainU n.chainDifferential
        (FloerVertex.chainU { n with path := J, mem_generic := hJ })
        (FloerVertex.chainDifferential { n with path := J, mem_generic := hJ }) φ ∧
      Function.Bijective φ := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hd : 0 < n.diagram.genus + 1 - 1 := by simpa using hg
  obtain ⟨T, K, hK, hreg⟩ := exists_isRegularStripFamily_mem hU n.mem_generic hn hJ hJU
  obtain ⟨c, hc, hb, -⟩ := exists_bijective_of_isStripFamily
    (A := AnalyticBridge.data n.diagram hd) rfl
    (0 : Fin 1) (by norm_num) ENNReal.ofNat_ne_top (isClassClosed_spinGenerators' hd s) f
    (FloerTheory.GenericPaths.hasDomainAntichain_of_isAdmissibleFor' hd n.isAdmissible)
    (hasStrongDomainAntichain_of_isAdmissibleFor n.diagram hd n.isAdmissible)
    (isLowRegular_vertex n hd _)
    (isLowRegular_vertex { n with path := J, mem_generic := hJ } hd _) hK
    fun x _ y _ φ u hu => hreg.1 x.1 x.2 y.1 y.2 φ u hu
  have hom : IsEquivariantChainMap n.chainU n.chainDifferential
      (FloerVertex.chainU { n with path := J, mem_generic := hJ })
      (FloerVertex.chainDifferential { n with path := J, mem_generic := hJ })
      (continuationChainMap n.diagram f s K) := ⟨hc.2.1, hc.1⟩
  exact ⟨_, ⟨U, hU, T, K, hK, hreg, hom.homotopic⟩, hom, hb⟩

/-- **Any two generic paths are joined by two continuation maps** that are isomorphisms of
complexes, through a third path. -/
theorem exists_two_isContinuationChainMap (hg : 0 < n.diagram.genus)
    (hJ : J ∈ GenericPaths n.diagram) :
    ∃ (J₁ : n.diagram.StructurePath) (hJ₁ : J₁ ∈ GenericPaths n.diagram) (φ ψ : _),
      (IsContinuationChainMap n J₁ hJ₁ φ ∧
        IsEquivariantChainMap n.chainU n.chainDifferential
          (FloerVertex.chainU { n with path := J₁, mem_generic := hJ₁ })
          (FloerVertex.chainDifferential { n with path := J₁, mem_generic := hJ₁ }) φ ∧
        Function.Bijective φ) ∧
      IsContinuationChainMap { n with path := J₁, mem_generic := hJ₁ } J hJ ψ ∧
        IsEquivariantChainMap (FloerVertex.chainU { n with path := J₁, mem_generic := hJ₁ })
          (FloerVertex.chainDifferential { n with path := J₁, mem_generic := hJ₁ })
          (FloerVertex.chainU { n with path := J, mem_generic := hJ })
          (FloerVertex.chainDifferential { n with path := J, mem_generic := hJ }) ψ ∧
        Function.Bijective ψ := by
  obtain ⟨U, hU, hnU⟩ := n.mem_generic.2.1
  obtain ⟨U', hU', hJU'⟩ := hJ.2.1
  obtain ⟨J₁, hJ₁, h₁⟩ := exists_mem_genericPaths_inter hU hU'
  obtain ⟨φ, hφ⟩ := exists_isContinuationChainMap_mem hg hU hnU hJ₁ fun r hr => (h₁ r hr).1
  obtain ⟨ψ, hψ⟩ := exists_isContinuationChainMap_mem
    (n := { n with path := J₁, mem_generic := hJ₁ }) hg hU' (fun r hr => (h₁ r hr).2) hJ hJU'
  exact ⟨J₁, hJ₁, φ, ψ, hφ, hψ⟩

end Supplements.StructureJoinings
