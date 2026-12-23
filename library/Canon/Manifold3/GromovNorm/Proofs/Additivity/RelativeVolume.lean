/-
The relative simplicial volume and the simplicial volume with small boundary.
-/
import Canon.Manifold3.GromovNorm.Proofs.Additivity.UpperBound
import Canon.Manifold3.GromovNorm.Proofs.SmallBoundary.Finite

/-!
# Relative norm and norm with small boundary

The simplicial volume with small boundary is at least the relative simplicial volume for every
space.  For a compact 3-manifold with toroidal boundary and a covering with which the norm can be
computed along the boundary the two are equal: a bounded cocycle differs by the coboundary of a
bounded cochain from a relative one of no larger bound.

## Main results

* `Manifold3.Additivity.ofReal_simplicialVolume_le`: the inequality.
* `Manifold3.Additivity.smallBoundaryVolume_eq_ofReal_simplicialVolume`: the equality.
-/

open AlgebraicTopology Set Topology TopManifold SingularSubdivision

noncomputable section

universe u

namespace Manifold3.Additivity

variable {M : Type u} [TopologicalSpace M]

/-- The relative simplicial volume is at most the simplicial volume with small boundary. -/
theorem ofReal_simplicialVolume_le {n : ℕ}
    (μ : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ) :
    ENNReal.ofReal (simplicialVolume μ) ≤ smallBoundaryVolume μ := by
  classical
  refine le_iSup₂_of_le (1 : ℝ) one_pos (le_iInf₂ ?_)
  rintro c ⟨hc, ⟨c₀, hc₀, hfund, hcls⟩, -⟩
  refine ENNReal.ofReal_le_ofReal ?_
  unfold simplicialVolume
  refine le_trans (csInf_le ?_ ⟨c₀, hc₀, hfund, rfl⟩) ?_
  · exact ⟨0, fun r ⟨_, _, _, hr⟩ => hr ▸ Real.sInf_nonneg
      fun _ ⟨_, _, _, hs⟩ => hs ▸ relativeChainNorm_nonneg _⟩
  unfold relativeHomology.gromovNorm
  refine le_trans (csInf_le ?_ ⟨c, hc, hcls, rfl⟩) ?_
  · exact ⟨0, fun r ⟨_, _, _, hr⟩ => hr ▸ relativeChainNorm_nonneg _⟩
  unfold relativeChainNorm
  refine Finset.sum_le_sum fun σ _ => ?_
  dsimp only
  have hne : ¬∀ t, ((TopCat.toSSetObjEquiv (TopCat.of (univ : Set M)) _ σ t :
      (univ : Set M)) : M) ∈ (∅ : Set M) := fun h => h (stdSimplex.vertex 0)
  rw [if_neg hne]
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

variable {E : Type u} [TopologicalSpace E] {p : C(E, M)}

/-- **The two norms agree** when the norm can be computed along the boundary. -/
theorem smallBoundaryVolume_eq_ofReal_simplicialVolume [T2Space M] [CompactSpace M]
    [ConnectedSpace M] (hM : IsTopologicalManifold (2 + 1) M) (hbd : HasToroidalBoundary M)
    (hp : IsNormCover p (∅ : Set M) (manifoldBoundary (2 + 1) M))
    (μ : ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) M)ᶜ) :
    smallBoundaryVolume μ = ENNReal.ofReal (simplicialVolume μ) := by
  refine le_antisymm (le_of_forall_lt fun a ha => ?_) (ofReal_simplicialVolume_le μ)
  have := hM.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace E := hp.isCoveringMap.isLocalHomeomorph.locallyPathConnectedSpace
  have : Nonempty E := by
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    obtain ⟨τ, -⟩ := hp.exists_lift (ContinuousMap.const (Splx 0) x)
    exact ⟨τ (stdSimplex.vertex 0)⟩
  obtain ⟨d, hd, hd'⟩ := exists_between ha
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, ENNReal.ofReal t = d :=
    ⟨d.toReal, ENNReal.ofReal_toReal (ne_top_of_lt hd')⟩
  refine hd.trans_le ?_
  obtain ⟨z, hz, hμ⟩ := exists_fundamental_chain hM μ
  obtain ⟨f, hf1, hf, hdual⟩ :=
    exists_cocycle_of_lt hM hz hμ (SmallBoundary.smallBoundaryVolume_ne_top hM hbd μ) hd'
  obtain ⟨c, hc⟩ : ∃ c : (∅ : Set M) × ℝ → M, IsOpenEmbedding c :=
    ⟨fun q => q.1.2.elim, IsOpenEmbedding.of_isEmpty _⟩
  have hrange : range c = ∅ := range_eq_empty _
  obtain ⟨F, b, hb, hfF, hF1, hF, hF0⟩ := exists_cochain_vanishing hp hc (fun s => s.2.elim)
    (by rw [image_eq_empty.2 (eq_empty_iff_forall_notMem.2 fun q => q.1.2.elim)]
        exact isClosed_empty)
    rfl (by rw [hrange]; exact disjoint_empty _)
    (isClosed_boundary_of_forall_exists_chart fun y => hM.exists_halfSpace_chart y) hf hf1
  exact ENNReal.ofReal_le_ofReal ((hdual F b hb hfF fun ρ hρ =>
    hF0 ρ (hρ.trans subset_union_left)).trans (linearCombination_le_simplicialVolume hM hz hμ hF
      hF1 fun ρ hρ => hF0 ρ (hρ.trans subset_union_left)))

end Manifold3.Additivity
