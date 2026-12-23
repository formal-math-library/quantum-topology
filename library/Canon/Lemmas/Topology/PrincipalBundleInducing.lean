import Canon.Lemmas.Topology.PrincipalBundle

/-!
# Equivariant maps of principal bundles along an inclusion of groups

A continuous map between principal bundles over one base, equivariant along the inclusion of a
subgroup, identifies its source with a subspace of its target: a reduction of the structure group is
a subspace of the bundle.

## Main results

* `IsPrincipalBundle.isInducing_of_map_smul`: the topology of the source is induced by the map.
-/

open Topology Filter

/-- A continuous map between the total spaces of two principal bundles over one base that is
equivariant along a homomorphism inducing the topology of its source induces the topology of its
source. -/
theorem IsPrincipalBundle.isInducing_of_map_smul {G H P P' X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [TopologicalSpace P] [TopologicalSpace P'] [TopologicalSpace X]
    [MulAction G P] [MulAction H P'] {π : P → X} {π' : P' → X} (h : IsPrincipalBundle G π)
    (h' : IsPrincipalBundle H π') {χ : G →* H} (hχ : IsInducing χ) {φ : P → P'}
    (hφ : Continuous φ) (hπ : ∀ p, π' (φ p) = π p) (hs : ∀ (g : G) p, φ (g • p) = χ g • φ p) :
    IsInducing φ := by
  refine isInducing_iff_nhds.2 fun p₀ => le_antisymm hφ.continuousAt.tendsto.le_comap ?_
  obtain ⟨e, hx, he⟩ := h.exists_leftChart (π p₀)
  obtain ⟨e', hx', he'⟩ := h'.exists_leftChart (π p₀)
  -- the group coordinate of a point is determined by its image
  let s : P' → P := fun y => e.toOpenPartialHomeomorph.symm (π' y, 1)
  have hsπ : ∀ p, π p ∈ e.baseSet → π (s (φ p)) = π p := fun p hp => by
    simp only [s, hπ]
    exact e.proj_symm_apply' hp
  let κ : P' → H := fun y => (e' y).2 * (e' (φ (s y))).2⁻¹
  have hκ : ∀ p, π p ∈ e.baseSet → π p ∈ e'.baseSet → χ (e p).2 = κ (φ p) := by
    intro p hp hp'
    have hes : e (s (φ p)) = (π p, 1) := by
      simp only [s, hπ]
      exact e.apply_symm_apply' hp
    obtain ⟨h1, h2⟩ := he _ (e.mem_source.2 ((hsπ p hp).symm ▸ hp)) (e p).2
    have h3 : (e p).2 • s (φ p) = p := e.injOn h1 (e.mem_source.2 hp) (by
      change e _ = e p
      rw [h2, hes, mul_one]
      exact Prod.ext (e.coe_fst' hp).symm rfl)
    have h4 := (he' (φ (s (φ p))) (e'.mem_source.2 (by rwa [hπ, hsπ p hp])) (χ (e p).2)).2
    rw [← hs, h3] at h4
    simp only [κ]
    rw [h4, mul_inv_cancel_right]
  have hbase : Tendsto (fun p => π' (φ p)) (comap φ (𝓝 (φ p₀))) (𝓝 (π p₀)) := by
    have h1 := (h'.continuous.tendsto (φ p₀)).comp (tendsto_comap (f := φ))
    rwa [hπ p₀] at h1
  have hev : ∀ᶠ p in comap φ (𝓝 (φ p₀)), π p ∈ e.baseSet ∧ π p ∈ e'.baseSet := by
    filter_upwards [hbase.eventually (e.open_baseSet.mem_nhds hx),
      hbase.eventually (e'.open_baseSet.mem_nhds hx')] with p h1 h2
    exact ⟨hπ p ▸ h1, hπ p ▸ h2⟩
  have hκc : Tendsto (fun p => κ (φ p)) (comap φ (𝓝 (φ p₀))) (𝓝 (κ (φ p₀))) := by
    refine Tendsto.comp (g := κ) ?_ tendsto_comap
    have hsc : ContinuousAt s (φ p₀) :=
      (e.toOpenPartialHomeomorph.symm.continuousAt (e.mem_target.2 (by rwa [hπ]))).comp
        (h'.continuous.continuousAt.prodMk continuousAt_const)
    refine ContinuousAt.mul (continuous_snd.continuousAt.comp
      (e'.continuousAt (e'.mem_source.2 (by rwa [hπ])))) (ContinuousAt.inv ?_)
    exact continuous_snd.continuousAt.comp (ContinuousAt.comp (g := e') (f := fun y => φ (s y))
      (e'.continuousAt (e'.mem_source.2 (by rwa [hπ, hsπ p₀ hx]))) (hφ.continuousAt.comp hsc))
  have hcoord : Tendsto (fun p => (e p).2) (comap φ (𝓝 (φ p₀))) (𝓝 (e p₀).2) := by
    rw [hχ.nhds_eq_comap, tendsto_comap_iff, hκ p₀ hx hx']
    exact hκc.congr' (hev.mono fun p hp => (hκ p hp.1 hp.2).symm)
  have hsymm := (e.toOpenPartialHomeomorph.symm.continuousAt (x := (π p₀, (e p₀).2))
    (e.mem_target.2 hx)).tendsto.comp (hbase.prodMk_nhds hcoord)
  rw [show e.toOpenPartialHomeomorph.symm (π p₀, (e p₀).2) = p₀ from
    e.symm_apply_mk_proj (e.mem_source.2 hx)] at hsymm
  refine tendsto_id'.1 (hsymm.congr' (hev.mono fun p hp => ?_))
  simp only [Function.comp_apply, hπ]
  exact e.symm_apply_mk_proj (e.mem_source.2 hp.1)
