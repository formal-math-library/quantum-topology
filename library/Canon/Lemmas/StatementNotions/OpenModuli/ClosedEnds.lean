/-
The outer parts of the collars of a family of surfaces are closed.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Strips

/-!
# Closed ends

The outer parts of the collars of a family of surfaces are closed in the total space, as the collars
do not depend on the parameter where they run out of the surface.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.isClosed_outgoing`
* `StatementNotions.OpenModuli.SurfaceFamily.isClosed_incoming`
-/

open Set Filter Topology Function Manifold TopologicalSpace
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- If a continuous family of maps does not depend on the parameter far out, where it runs out of
the space, its values on a closed set form a closed set. -/
theorem isClosed_exists_eq {B Q M : Type*} [TopologicalSpace B] [TopologicalSpace Q]
    [TopologicalSpace M] [T2Space M] [WeaklyLocallyCompactSpace M] {c : B → Q → M}
    (hc : Continuous fun q : B × Q => c q.1 q.2) {A : Set Q} (hA : IsClosed A)
    {l : Filter Q} (hl : cocompact Q ⊓ 𝓟 A ≤ l) (hE : ∀ᶠ z in l, ∀ b b', c b' z = c b z)
    (ht : ∀ b, Tendsto (c b) l (cocompact M)) : IsClosed {q : B × M | ∃ z ∈ A, c q.1 z = q.2} := by
  refine isClosed_of_closure_subset fun ⟨b, x⟩ hx => ?_
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  have h1 : ∀ᶠ z in cocompact Q ⊓ 𝓟 A, ∀ b', c b' z ∉ K := by
    filter_upwards [hl hE, hl ((ht b).eventually hK.compl_mem_cocompact)] with z hz hz' b'
    rw [hz b b']
    exact hz'
  obtain ⟨C, hC, hCA⟩ := mem_cocompact.1 (mem_inf_principal.1 h1)
  have hcl : IsClosed {q : B × M | ∃ z ∈ A ∩ C, c q.1 z = q.2} := by
    have : CompactSpace (A ∩ C : Set Q) := isCompact_iff_compactSpace.1 (hC.inter_left hA)
    have h2 : IsClosed {p : (B × M) × (A ∩ C : Set Q) | c p.1.1 p.2.1 = p.1.2} :=
      isClosed_eq (hc.comp (by fun_prop : Continuous fun p : (B × M) × (A ∩ C : Set Q) =>
        (p.1.1, p.2.1))) (by fun_prop)
    convert isClosedMap_fst_of_compactSpace _ h2 using 1
    ext q
    simp
  have hsub : (b, x) ∈ closure {q : B × M | ∃ z ∈ A ∩ C, c q.1 z = q.2} := by
    rw [mem_closure_iff_frequently] at hx ⊢
    refine (hx.and_eventually (continuousAt_snd.eventually hxK)).mono ?_
    rintro ⟨b', x'⟩ ⟨⟨z, hz, e⟩, hx'⟩
    refine ⟨z, ⟨hz, by_contra fun hzC => hCA hzC hz b' ?_⟩, e⟩
    rwa [e]
  obtain ⟨z, hz, e⟩ := hcl.closure_subset hsub
  exact ⟨z, hz.1, e⟩

namespace SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ}

instance (X : SurfaceFamily α β n) : LocallyCompactSpace X.carrier :=
  Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)

/-- The outer parts of the outgoing collars are closed. -/
theorem isClosed_outgoing (X : SurfaceFamily α β n) (k : Fin β.numOpen) {r : ℝ} (hr : 1 < r) :
    IsClosed {q : ExtendedSimplex n × X.carrier |
      ∃ z ∈ {z | r ≤ radius z}, X.outgoing k q.1 z = q.2} := by
  refine isClosed_exists_eq (l := comap radius (𝓝[<] 8))
    (X.isCollar_outgoing k).isEmbeddingFamily.contMDiff_uncurry.continuous
    (isClosed_le continuous_const continuous_radius) (fun S hS => ?_) ?_ (X.tendsto_outgoing k)
  · obtain ⟨T, hT, hTS⟩ := hS
    obtain ⟨s, hs, hsT⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hT
    refine mem_inf_principal.2
      (mem_of_superset (isCompact_radius_mem_Icc hr hs).compl_mem_cocompact ?_)
    exact fun z hz hrz => hTS (hsT ⟨not_le.1 fun h => hz ⟨hrz, h⟩, z.2.2⟩)
  · exact ⟨_, Ioo_mem_nhdsLT (show (4 : ℝ) < 8 by norm_num), fun z hz b b' =>
      (X.isCollar_outgoing k).eq_of_mem b' b hz.1⟩

/-- The outer parts of the incoming collars are closed. -/
theorem isClosed_incoming (X : SurfaceFamily α β n) (k : Fin α.numOpen) {r : ℝ} (hr : r < 8) :
    IsClosed {q : ExtendedSimplex n × X.carrier |
      ∃ z ∈ {z | radius z ≤ r}, X.incoming k q.1 z = q.2} := by
  refine isClosed_exists_eq (l := comap radius (𝓝[>] 1))
    (X.isCollar_incoming k).isEmbeddingFamily.contMDiff_uncurry.continuous
    (isClosed_le continuous_radius continuous_const) (fun S hS => ?_) ?_ (X.tendsto_incoming k)
  · obtain ⟨T, hT, hTS⟩ := hS
    obtain ⟨s, hs, hsT⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hT
    refine mem_inf_principal.2
      (mem_of_superset (isCompact_radius_mem_Icc hs hr).compl_mem_cocompact ?_)
    exact fun z hz hrz => hTS (hsT ⟨z.2.1, not_le.1 fun h => hz ⟨h, hrz⟩⟩)
  · exact ⟨_, Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num), fun z hz b b' =>
      (X.isCollar_incoming k).eq_of_mem b' b hz.2⟩

end SurfaceFamily

end StatementNotions.OpenModuli

end
