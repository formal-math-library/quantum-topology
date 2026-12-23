/-
Continuation maps of Floer groups are the maps induced by continuation maps of complexes.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.EquivariantHomotopy
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology

/-!
# Continuation maps of complexes and of Floer groups

A regular family over the strip gives a map of Floer complexes.
`FloerAnalysis.IsContinuationChainMap` is this map up to equivariant chain homotopy, and
`FloerAnalysis.IsContinuationMap` is what it gives on the Floer groups.  The second notion is the
first one read on homology.

## Main results

* `SharedLemmasB.ContinuationMaps.isContinuationMap_iff`: the continuation maps of Floer groups are
  the maps induced by the continuation maps of complexes.
* `SharedLemmasB.ContinuationMaps.existsUnique_isContinuationMap`: each continuation map of complexes
  induces exactly one continuation map.
-/

open HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Polynomial

namespace SharedLemmasB.ContinuationMaps

/-- A chain map homotopic to one that induces `m` induces `m`. -/
theorem inducesOnHomology_congr {R : Type*} [CommRing R] {G G' : Type*} {L : Set ℤ}
    {a : G → G → ℤ → R} {b : G' → G' → ℤ → R} {φ ψ : (G × L →₀ R) →ₗ[R] (G' × L →₀ R)}
    {m : levelHomology a L →ₗ[R[X]] levelHomology b L} (hm : InducesOnHomology φ m)
    (h : AreEquivariantlyHomotopic (lowerLevel R G L) (levelDifferential a L) (lowerLevel R G' L)
      (levelDifferential b L) φ ψ) : InducesOnHomology ψ m := by
  obtain ⟨-, hψ, H, -, e⟩ := h
  obtain ⟨m', hm'⟩ := exists_inducesOnHomology hψ.2 hψ.1
  refine ⟨hψ.2, hψ.1, fun v hv => ?_⟩
  obtain ⟨_, h₁⟩ := hm.2.2 v hv
  obtain ⟨h₂, -⟩ := hm'.2.2 v hv
  have h0 : levelDifferential a L v = 0 := by simpa using hv 1
  have e' : levelDifferential b L (H v) = φ v - ψ v := by
    simpa [h0] using (LinearMap.congr_fun e v).symm
  exact ⟨h₂, h₁.trans ((Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨_, ⟨H v, e'⟩, rfl⟩))⟩

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {n : FloerVertex X f s} {J : n.diagram.StructurePath} {hJ : J ∈ GenericPaths n.diagram}
  {φ : n.Chains →ₗ[ZMod 2]
    FloerVertex.Chains ({ n with path := J, mem_generic := hJ } : FloerVertex X f s)}
  {m : n.diagram.homology n.path f (n.diagram.spinGenerators s) →ₗ[(ZMod 2)[X]]
    n.diagram.homology J f (n.diagram.spinGenerators s)}

/-- **The continuation maps of Floer groups** in a neighbourhood of the complex structure are the
maps induced by the continuation maps of complexes. -/
theorem isContinuationMap_iff :
    (∃ U, GenericPaths.IsNeighbourhoodFor n.diagram U ∧
      IsContinuationMap n.diagram U f s n.path J m) ↔
      ∃ φ, IsContinuationChainMap n J hJ φ ∧ InducesOnHomology φ m :=
  ⟨fun ⟨U, hU, T, K, hK, hr, hm⟩ =>
    ⟨_, ⟨U, hU, T, K, hK, hr, IsEquivariantChainMap.homotopic ⟨hm.2.1, hm.1⟩⟩, hm⟩,
    fun ⟨_, ⟨U, hU, T, K, hK, hr, h⟩, hm⟩ =>
      ⟨U, hU, T, K, hK, hr, inducesOnHomology_congr hm h⟩⟩

/-- A continuation map of complexes induces exactly one map of Floer groups, and this is a
continuation map. -/
theorem existsUnique_isContinuationMap (h : IsContinuationChainMap n J hJ φ) :
    ∃! m : n.diagram.homology n.path f (n.diagram.spinGenerators s) →ₗ[(ZMod 2)[X]]
        n.diagram.homology J f (n.diagram.spinGenerators s),
      InducesOnHomology φ m ∧ ∃ U, GenericPaths.IsNeighbourhoodFor n.diagram U ∧
        IsContinuationMap n.diagram U f s n.path J m := by
  obtain ⟨_, _, _, _, -, -, hφ, -⟩ := id h
  obtain ⟨m, hm⟩ := exists_inducesOnHomology hφ.2 hφ.1
  exact ⟨m, ⟨hm, isContinuationMap_iff.2 ⟨φ, h, hm⟩⟩,
    fun _ h' => h'.1.unique hm⟩

end SharedLemmasB.ContinuationMaps
