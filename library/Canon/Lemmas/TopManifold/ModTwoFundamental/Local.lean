/-
The fundamental class of a compact oriented manifold at its interior points, modulo two.
-/
import Canon.Lemmas.AlgebraicTopology.RelChainClassMap
import Canon.Lemmas.MixedLemmas.Duality.RelativeCycles
import Canon.Lemmas.TopManifold.EulerBoundary
import Canon.Lemmas.TopManifold.RelativeFundamentalClassExists

/-!
# The fundamental class at the interior points, modulo two

A compact oriented manifold `W` has an integral chain whose boundary lies in `∂W` and which
generates the local homology at every interior point `x`.  The local homology in the degree below
the dimension is zero, so a local cocycle of top degree modulo two that is not exact has the value
one on this chain.

## Main results

* `TopManifold.exists_fundamentalChain_modTwo`
-/

open AlgebraicTopology Set Topology

noncomputable section

namespace TopManifold

/-- A compact oriented manifold `W` has a relative cycle of `(W, ∂W)` on which every local cocycle
of top degree modulo two at an interior point has the value one, unless it is exact. -/
theorem exists_fundamentalChain_modTwo {W : Type} [TopologicalSpace W] [CompactSpace W] {n : ℕ}
    (hW : IsTopologicalManifold (n + 2) W) (o : Orientation (n + 2) W) :
    ∃ z : singularChain W (n + 2),
      singularChainBoundary W (n + 2) z ∈ singularChainsIn W (boundary (n + 2) W) (n + 1) ∧
        ∀ x ∉ boundary (n + 2) W, ∀ θ ∈ relativeCocycles (ZMod 2) W (ZMod 2) {x}ᶜ (n + 2),
          θ ∉ relativeCoboundaries (ZMod 2) W (ZMod 2) {x}ᶜ (n + 2) →
            Finsupp.linearCombination ℤ θ z = 1 := by
  have := hW.t2Space
  have hB : IsClosed (manifoldBoundary (n + 2) W) :=
    isClosed_boundary_of_forall_exists_chart fun x => hW.exists_halfSpace_chart x
  obtain ⟨μ⟩ := o.nonempty_rOrientation
  obtain ⟨κ, hκ⟩ := exists_isRelativeFundamentalClass hW μ
  obtain ⟨z, hz, rfl⟩ := exists_relChainClass_eq _ (n + 1) κ
  refine ⟨z, hz, fun x hx θ hθ hn => ?_⟩
  have hs : boundary (n + 2) W ⊆ {x}ᶜ := subset_compl_singleton_iff.2 hx
  have hzx := singularChainsIn_mono hs _ hz
  -- the chain generates the local homology at the point
  have hspan : Submodule.span ℤ {relChainClass ({x}ᶜ : Set W) (n + 2) z} = ⊤ := by
    have h := map_relChainClass (ContinuousMap.id W) (fun _ h => hs h) (n := n + 2) hz
    rw [show singularChainPush (n + 2) (ContinuousMap.id W) z = z from Finsupp.mapDomain_id] at h
    rw [← h]
    refine (congrArg (fun a => Submodule.span ℤ {a}) (hκ ⟨x, hx⟩)).trans ?_
    exact LinearMap.span_singleton_apply_eq_top _
      (relativeHomology.bijective_map_val_compl_singleton ℤ hB ⟨x, hx⟩ isClosed_singleton _).2
      (μ.toFun ⟨x, hx⟩).span_eq_top
  by_contra h1
  have h0 : Finsupp.linearCombination ℤ θ z = 0 := by
    revert h1
    generalize Finsupp.linearCombination ℤ θ z = a
    revert a
    decide
  -- so the cocycle vanishes on all local cycles
  have hc0 : ∀ c ∈ relativeCycles W ({x}ᶜ : Set W) (n + 2),
      Finsupp.linearCombination ℤ θ c = 0 := fun c hc => by
    obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.1
      (hspan ▸ Submodule.mem_top : relChainClass ({x}ᶜ : Set W) (n + 2) c ∈ _)
    obtain ⟨w, u, hu, hw⟩ := homologousRel_of_relChainClass_eq (d := n + 1) hc
      (by rw [map_zsmul]; exact zsmul_mem hzx m) (hm.symm.trans
        ((int_smul_eq_zsmul _ m _).trans (relChainClass_zsmul (n := n + 2) hzx m).symm))
    have h2 : Finsupp.linearCombination ℤ θ (singularChainBoundary W (n + 3) w) = 0 := by
      rw [← linearCombination_singularCoboundary_eq (R := ZMod 2), hθ.2]
      simp
    rw [hw, map_sub, map_sub, map_zsmul, h0, smul_zero,
      linearCombination_eq_zero_of_mem_relativeCochains hθ.1 hu] at h2
    simpa using h2
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin (n + 2))),
      x ∈ Φ.source := by
    rcases hW.2.2 x with h | ⟨_, Φ, hΦ, h0⟩
    · exact h
    · exact absurd ⟨Φ, hΦ, h0⟩ hx
  have hlow : Subsingleton (homologyAlong ℤ ({x} : Set W) (n + 1)) := by
    have := ModuleCat.isZero_iff_subsingleton.1
      (homologyAlong.isZero_singleton_of_isOpenEmbedding_of_ne_finrank (R := ℤ) (i := n + 1) _
        Φ.isOpenEmbedding_restrict ⟨x, hΦ⟩ (by simp))
    exact (homologyAlong.bijective_map ℤ _ Φ.open_source.isOpenEmbedding_subtypeVal ⟨x, hΦ⟩
      (n + 1)).2.subsingleton
  obtain ⟨η, hη, hηθ⟩ := mem_relativeCoboundaries_succ_iff.1
    (MixedLemmas.mem_relativeCoboundaries_of_forall hc0 (μ := 0) (fun k _ => smul_zero k)
      fun c hc => ⟨0, homologousRel_of_relChainClass_eq (d := n) hc (by simp)
        (hlow.elim _ _)⟩)
  refine hn (mem_relativeCoboundaries_succ_iff.2 ⟨η,
    mem_relativeCochains_iff_forall.2 (mem_relativeCochains_iff_forall.1 hη), funext fun τ => ?_⟩)
  rw [singularCoboundary_apply_eq_linearCombination,
    ← singularCoboundary_apply_eq_linearCombination (R := ℤ), hηθ]

end TopManifold
