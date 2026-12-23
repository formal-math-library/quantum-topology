/-
Integral relative homology of a compact manifold and its pairing with real cohomology.
-/
import Canon.Lemmas.Duality.RelativeRationalClasses
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.Manifold.DeRhamPeriods.Dirichlet
import Canon.Lemmas.RelativeCohomology.PerfectPairing
import Canon.Lemmas.SingularCohomology.CompactRetractFinite
import Canon.Lemmas.SingularHomology.CycleGenerators

/-!
# Integral relative homology and periods

The relative cycles of a pair `(X, S)` modulo boundaries and chains in `S` form the integral
relative homology.  For a compact manifold `M` with boundary and a union `j(s)` of boundary
components the group is finitely generated, and closed forms with Dirichlet conditions on `s`
realise every homomorphism of it to `ℝ` as their periods.

## Main results

* `Manifold.DeRhamPeriods.IsBoundaryEmbedding.finite_relativeCycles_quotient`: finite generation.
* `Manifold.DeRhamPeriods.IsBoundaryEmbedding.existsUnique_periods_eq`: the periods of forms.
-/

open Set Function SingularSubdivision
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace AlgebraicTopology

/-- If `X` and `S` have homology of finite type, so has the pair. -/
theorem finite_relativeCycles_quotient {X : Type} [TopologicalSpace X] {S : Set X} {N N' : ℕ}
    (hX : IsHomologyFinite X N) (hS : IsHomologyFinite S N') (q : ℕ) :
    Module.Finite ℤ (relativeCycles X S q ⧸
      (relativeTrivialCycles X S q).comap (relativeCycles X S q).subtype) := by
  obtain ⟨G, hfg, hG, hgen⟩ : ∃ G : Submodule ℤ (singularChain X q), G.FG ∧
      G ≤ relativeCycles X S q ∧ relativeCycles X S q ≤ G ⊔ relativeTrivialCycles X S q := by
    cases q with
    | zero =>
      obtain ⟨G, hfg, hG, hgen⟩ := hX.exists_fg_cycles 0
      refine ⟨G, hfg, fun x _ => mem_relativeCycles.2 (Submodule.zero_mem _), fun x _ => ?_⟩
      exact sup_le_sup le_rfl (show LinearMap.range (singularChainBoundary X 1) ≤ _ from
        le_sup_right) (hgen (LinearMap.mem_ker.2 rfl))
    | succ m =>
      obtain ⟨G, hfg, hG, hgen⟩ := exists_fg_relativeCycles (m := m) hX hS
      exact ⟨G, hfg, hG, hgen.trans (sup_assoc G _ _).le⟩
  have : Module.Finite ℤ G := Module.Finite.iff_fg.2 hfg
  refine Module.Finite.of_surjective
    ((Submodule.mkQ _).comp (Submodule.inclusion hG)) fun y => ?_
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨g, hg, t, ht, rfl⟩ := Submodule.mem_sup.1 (hgen hz)
  refine ⟨⟨g, hg⟩, ((Submodule.Quotient.eq _).2 ?_).symm⟩
  show g + t - g ∈ relativeTrivialCycles X S q
  rwa [add_sub_cancel_left]

end AlgebraicTopology

namespace Manifold.DeRhamPeriods.IsBoundaryEmbedding

open AlgebraicTopology

variable {k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
  [CompactSpace M] [T2Space M] [CompactSpace N] {j : N → M} {s : Set N} {q : ℕ}
  (hj : IsBoundaryEmbedding k j)
include hj

/-- **The relative homology of a compact manifold is finitely generated.** -/
theorem finite_relativeCycles_quotient (hs : IsClopen s) (q : ℕ) :
    Module.Finite ℤ (relativeCycles M (j '' s) q ⧸
      (relativeTrivialCycles M (j '' s) q).comap (relativeCycles M (j '' s) q).subtype) := by
  have hemb : Topology.IsClosedEmbedding j :=
    hj.contMDiff.continuous.isClosedEmbedding hj.injective
  have : T2Space N := hemb.isEmbedding.t2Space
  let U : TopologicalSpace.Opens N := ⟨s, hs.isOpen⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 hs.isClosed.isCompact
  obtain ⟨nM, hM⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ (k + 1)) M
  obtain ⟨nU, hU⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 k) U
  let e : U ≃ₜ ↥(j '' s) := hemb.isEmbedding.homeomorphImage s
  exact AlgebraicTopology.finite_relativeCycles_quotient hM
    (hU.of_retract (e.symm : C(↥(j '' s), U)) (e : C(U, ↥(j '' s)))
      (ContinuousMap.ext fun y => e.apply_symm_apply y)) q

/-- **The pairing of relative de Rham cohomology with relative homology is perfect**: every
homomorphism on relative cycles which vanishes on the trivial ones is given by the periods of
exactly one class of closed forms. -/
theorem existsUnique_periods_eq [IsManifold (𝓡∂ (k + 1)) ∞ M] (hs : IsClopen s)
    (l : relativeCycles M (j '' s) q →ₗ[ℤ] ℝ)
    (hl : ∀ z : relativeCycles M (j '' s) q,
      (z : singularChain M q) ∈ relativeTrivialCycles M (j '' s) q → l z = 0) :
    ∃! c : relativeDeRhamCohomology (𝓡∂ (k + 1)) M (𝓡 k) hj.contMDiff.toContMDiffMap
        ⟨s, hs.isOpen⟩ q,
      ∀ z : relativeCycles M (j '' s) q,
        relativeCohomology.evalChain ℝ ℝ z.1 z.2 (hj.deRhamEquiv hs q c) = l z := by
  obtain ⟨ξ, hξ, huniq⟩ := relativeCohomology.existsUnique_evalChain_eq l hl
  exact ⟨(hj.deRhamEquiv hs q).symm ξ, by simpa using hξ, fun c hc => by
    rw [← huniq _ hc, LinearEquiv.symm_apply_apply]⟩

end Manifold.DeRhamPeriods.IsBoundaryEmbedding
