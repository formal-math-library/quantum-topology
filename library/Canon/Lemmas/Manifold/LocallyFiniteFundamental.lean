/-
The locally finite fundamental chains of oriented manifolds, with multiplicities.
-/
import Canon.Lemmas.AlgebraicTopology.LocallyFiniteWeight
import Canon.Lemmas.Manifold.FundamentalCycleClosed

/-!
# Locally finite fundamental chains

An oriented manifold, compact or not, has a fundamental class in the homology of locally finite
chains.  It is given by the chains whose boundary lies in the boundary of the manifold, and which
represent the orientation at every interior point.  With a locally constant integral function `m`
on the manifold they become chains of multiplicity `m`.  In a manifold without boundary two such
chains differ by the boundary of a locally finite chain.

## Main definitions

* `Manifold.IsFundamentalChain o m c`: fundamental chains with multiplicities.

## Main results

* `Manifold.exists_isFundamentalChain`, `Manifold.IsFundamentalChain.exists_boundary_eq_sub`:
  existence and uniqueness for manifolds without boundary.
* `Manifold.IsFundamentalChain.weight`: multiplicities are factors.
* `Manifold.IsFundamentalCycle.isFundamentalChain`: the fundamental cycles of compact manifolds.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology Set
open scoped Manifold

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {k : ℕ}

/-- The locally finite chain `c` of the manifold `M`, compact or not and perhaps with boundary, is a
**fundamental chain with multiplicities `m`** for the orientation `o`: its boundary lies in the
boundary of `M`, and at every interior point `x` it represents `m x` times the orientation. -/
def IsFundamentalChain (o : Orientation I M) (m : M → ℤ) (c : locallyFiniteChains M (k + 1)) :
    Prop :=
  locallyFiniteBoundary k c ∈ locallyFiniteChainsIn (I.boundary M) k ∧
    ∀ x, I.IsInteriorPoint x → ∃ z : singularChain M (k + 1),
      IsLocalCycleAt o z x ∧ HomologousAt c (m x • z) x

/-- The product of a fundamental chain with a locally constant function `m` has multiplicities
`m`. -/
theorem IsFundamentalChain.weight {o : Orientation I M} {c : locallyFiniteChains M (k + 1)}
    (hc : IsFundamentalChain o 1 c) (m : LocallyConstant M ℤ) :
    IsFundamentalChain o m (locallyFiniteWeight m (k + 1) c) := by
  refine ⟨?_, fun x hx => ?_⟩
  · rw [locallyFiniteBoundary_weight]
    exact locallyFiniteWeight_mem m k hc.1
  · obtain ⟨z, hz, h⟩ := hc.2 x hx
    rw [Pi.one_apply, one_smul] at h
    exact ⟨z, hz, h.weight m⟩

/-- A fundamental cycle of a compact manifold is a fundamental chain. -/
theorem IsFundamentalCycle.isFundamentalChain {o : Orientation I M} {z : singularChain M (k + 1)}
    (hz : IsFundamentalCycle o z) : IsFundamentalChain o 1 (locallyFiniteOfChain (k + 1) z) := by
  refine ⟨?_, fun x hx => ⟨z, hz.2.2 x hx, z, fun _ _ => rfl, ?_⟩⟩
  · rw [locallyFiniteBoundary, extendChainMap_ofChain]
    exact fun s hs => (mem_singularChainsIn_iff _).1 hz.2.1 s (Finsupp.mem_support_iff.2 hs)
  · rw [Pi.one_apply, one_smul]
    exact HomologousRel.refl _ _

/-- The difference of two fundamental chains is trivial at every interior point. -/
theorem IsFundamentalChain.homologousAt_sub [T2Space M] [FiniteDimensional ℝ E]
    (hk : finrank ℝ E = k + 1) {o : Orientation I M} {m : M → ℤ}
    {c c' : locallyFiniteChains M (k + 1)} (hc : IsFundamentalChain o m c)
    (hc' : IsFundamentalChain o m c') {x : M} (hx : I.IsInteriorPoint x) :
    HomologousAt (c' - c) 0 x := by
  obtain ⟨z, hz, w, hw, hwz⟩ := hc.2 x hx
  obtain ⟨z', hz', w', hw', hwz'⟩ := hc'.2 x hx
  refine ⟨w' - w, fun s hs => congrArg₂ (· - ·) (hw' s hs) (hw s hs), ?_⟩
  have h := hwz'.add (hwz.trans ((hz.homologousRel hk hx hz').zsmul (m x))).neg
  rwa [← sub_eq_add_neg, ← sub_eq_add_neg, sub_self] at h

variable [T2Space M] [FiniteDimensional ℝ E] [BoundarylessManifold I M]

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- In a manifold without boundary a fundamental chain is a cycle. -/
theorem IsFundamentalChain.boundary_eq_zero {o : Orientation I M} {m : M → ℤ}
    {c : locallyFiniteChains M (k + 1)} (hc : IsFundamentalChain o m c) :
    locallyFiniteBoundary k c = 0 := by
  refine Subtype.ext (funext fun s => ?_)
  by_contra h
  exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 BoundarylessManifold.isInteriorPoint
    (hc.1 s h (stdSimplex.vertex 0))

/-- **The locally finite fundamental cycle is unique** up to the boundary of a locally finite chain,
on a manifold without boundary. -/
theorem IsFundamentalChain.exists_boundary_eq_sub [SigmaCompactSpace M]
    (hk : finrank ℝ E = k + 1) {o : Orientation I M} {m : M → ℤ}
    {c c' : locallyFiniteChains M (k + 1)} (hc : IsFundamentalChain o m c)
    (hc' : IsFundamentalChain o m c') :
    ∃ D : locallyFiniteChains M (k + 2), locallyFiniteBoundary (k + 1) D = c' - c := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  refine exists_locallyFiniteBoundary_eq (fun K hK => isLocallyDetected_of_isInteriorPoint (I := I)
    hk hK fun x _ => BoundarylessManifold.isInteriorPoint) ?_
    fun x => hc.homologousAt_sub hk hc' BoundarylessManifold.isInteriorPoint
  rw [map_sub, hc.boundary_eq_zero, hc'.boundary_eq_zero, sub_zero]

/-- **An oriented manifold without boundary has a locally finite fundamental cycle.** -/
theorem exists_isFundamentalChain [SigmaCompactSpace M] (hk : finrank ℝ E = k + 1)
    (o : Orientation I M) : ∃ c : locallyFiniteChains M (k + 1), IsFundamentalChain o 1 c := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let K : CompactExhaustion M := CompactExhaustion.choice M
  choose z hz hzl using fun N => exists_forall_isLocalCycleAt o hk (K.isCompact N)
    fun x _ => BoundarylessManifold.isInteriorPoint
  have hzb (N : ℕ) : succBoundary M k (z N) ∈ singularChainsIn M (K N)ᶜ k := hz N
  have hzz (N : ℕ) : z (N + 1) - z N ∈
      LinearMap.range (succBoundary M (k + 1)) ⊔ singularChainsIn M (K N)ᶜ (k + 1) := by
    have hb : singularChainBoundary M (k + 1) (z (N + 1) - z N) ∈ singularChainsIn M (K N)ᶜ k := by
      rw [map_sub]
      exact Submodule.sub_mem _ (singularChainsIn_mono
        (compl_subset_compl.2 (K.subset_succ N)) _ (hzb (N + 1))) (hzb N)
    obtain ⟨e, v, hv, he⟩ := (isLocallyDetected_of_isInteriorPoint (I := I) hk (K.isCompact N)
      fun x _ => BoundarylessManifold.isInteriorPoint).2 _ hb fun x hx => by
        have h := (hzl N x hx).homologousRel hk BoundarylessManifold.isInteriorPoint
          (hzl (N + 1) x (K.subset_succ N hx))
        have h' := h.symm.add (HomologousRel.refl {x}ᶜ (-z N))
        rwa [← sub_eq_add_neg, ← sub_eq_add_neg, sub_self] at h'
    have h : succBoundary M (k + 1) e = 0 - (z (N + 1) - z N) - v := he
    refine Submodule.mem_sup.2 ⟨_, ⟨-e, rfl⟩, -v, Submodule.neg_mem _ hv, ?_⟩
    rw [map_neg, h]
    abel
  obtain ⟨c, hc⟩ := exists_locallyFinite_limit K _ z hzz
  refine ⟨c, fun t ht => ?_, fun x _ => ?_⟩
  · refine absurd ?_ ht
    obtain ⟨N, hN⟩ := K.exists_mem (SingularSimplex.toMap t (stdSimplex.vertex 0))
    obtain ⟨_, ⟨e, rfl⟩, hr⟩ := hc N
    have h1 : succBoundary M k (succBoundary M (k + 1) e) = 0 :=
      singularChainBoundary_singularChainBoundary k e
    rw [locallyFiniteBoundary_apply_eq hr ⟨_, hN⟩, map_add, h1, add_zero]
    exact apply_eq_zero_of_mem_compl (hzb N) ⟨_, hN⟩
  · obtain ⟨N, hN⟩ := K.exists_mem x
    obtain ⟨_, ⟨e, rfl⟩, hr⟩ := hc N
    refine ⟨z N, hzl N x hN, _, fun s hs => hr s (hs.mono (singleton_subset_iff.2 hN)), ?_⟩
    rw [Pi.one_apply, one_smul]
    refine ⟨-e, 0, Submodule.zero_mem _, ?_⟩
    change succBoundary M (k + 1) (-e) = _
    rw [map_neg]
    abel

end Manifold
