import Canon.Lemmas.Topology.EquivariantGluing
import Canon.Lemmas.Topology.EquivariantMap
import Canon.Topology.ClassifyingMap
import Mathlib.Topology.Homotopy.Equiv

/-!
# Classifying maps of principal bundles

## Main results

* `IsUniversalPrincipalBundle.isClassifyingMap_id`: the identity of the base classifies a
  universal bundle.
* `IsUniversalPrincipalBundle.exists_isClassifyingMap`: a principal bundle over a paracompact
  normal base has a classifying map.
* `IsPrincipalBundle.IsClassifyingMap.homotopic`: two classifying maps of a principal bundle over
  such a base are homotopic.
* `IsPrincipalBundle.IsClassifyingMap.exists_homotopyEquiv`,
  `IsUniversalPrincipalBundle.nonempty_homotopyEquiv`: a classifying map of a universal bundle is
  a homotopy equivalence, so that the bases of two universal bundles of one group are homotopy
  equivalent.
* `IsPrincipalBundle.IsClassifyingMap.comp`: a classifying map composed with the map of bases of
  a morphism of bundles is a classifying map of the source bundle.
* `IsUniversalPrincipalBundle.isClassifyingMap_const`,
  `IsPrincipalBundle.IsClassifyingMap.exists_continuousMap_smul_of_const`: the bundles with a
  constant classifying map are the trivial ones.
* `IsPrincipalBundle.IsClassifyingMap.exists_isEmbedding_prodMk`: a bundle is the pull-back of
  the universal bundle along a classifying map.
* `IsPrincipalBundle.IsClassifyingMap.exists_homeomorph`: two bundles over one base with a common
  classifying map are isomorphic.
-/

open Set Topology

namespace IsUniversalPrincipalBundle

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {EG BG : Type*}
  [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {π : EG → BG} {E M : Type*}
  [TopologicalSpace E] [TopologicalSpace M] [MulAction G E] {p : E → M}

/-- The identity of the base is a classifying map of a universal bundle. -/
theorem isClassifyingMap_id (h : IsUniversalPrincipalBundle G π) :
    IsPrincipalBundle.IsClassifyingMap G π π (ContinuousMap.id BG) :=
  ⟨h, .of_isUniversalPrincipalBundle h, ContinuousMap.id EG, fun _ _ => rfl, fun _ => rfl⟩

/-- A principal bundle with a family of local trivialisations and a partition of unity on the
base subordinate to their base sets has a classifying map. -/
theorem exists_isClassifyingMap_of_partitionOfUnity (h : IsUniversalPrincipalBundle G π)
    (hp : IsPrincipalBundle G p) {ι : Type*} (ρ : PartitionOfUnity ι M)
    (c : ι → Bundle.Trivialization G p)
    (hc : ∀ i, tsupport (ρ i) ⊆ (c i).baseSet ∧ ∀ e ∈ (c i).source, ∀ g : G,
      g • e ∈ (c i).source ∧ c i (g • e) = ((c i e).1, (c i e).2 * g⁻¹)) :
    ∃ γ : C(M, BG), IsPrincipalBundle.IsClassifyingMap G π p γ := by
  have hπ : IsPrincipalBundle G π := .of_isUniversalPrincipalBundle h
  have hs : ContinuousSMul G EG := hπ.continuousSMul
  have hE : ContractibleSpace EG := h.2.2.2.2
  obtain ⟨f, hf⟩ := hp.exists_continuousMap_smul_of_partitionOfUnity ρ c hc (Y := EG)
  obtain ⟨γ, hγ⟩ := hp.exists_continuousMap_apply_proj hπ f hf
  exact ⟨γ, h, hp, f, hf, fun e => (hγ e).symm⟩

/-- Every principal bundle over a paracompact normal base has a classifying map. -/
theorem exists_isClassifyingMap [NormalSpace M] [ParacompactSpace M]
    (h : IsUniversalPrincipalBundle G π) (hp : IsPrincipalBundle G p) :
    ∃ γ : C(M, BG), IsPrincipalBundle.IsClassifyingMap G π p γ := by
  obtain ⟨ρ, c, hc⟩ := hp.exists_partitionOfUnity_trivialization
  exact h.exists_isClassifyingMap_of_partitionOfUnity hp ρ c hc

/-- A universal principal bundle has a classifying map with respect to every universal principal
bundle of the same group. -/
theorem exists_isClassifyingMap_of_isUniversalPrincipalBundle (h : IsUniversalPrincipalBundle G π)
    (hp : IsUniversalPrincipalBundle G p) :
    ∃ γ : C(M, BG), IsPrincipalBundle.IsClassifyingMap G π p γ := by
  obtain ⟨ι, ρ, c, hc⟩ := hp.1
  exact h.exists_isClassifyingMap_of_partitionOfUnity (.of_isUniversalPrincipalBundle hp) ρ c hc

/-- A trivial principal bundle, one whose total space has a continuous map to the group that
carries the action of `g` to left multiplication by `g`, is classified by every constant map. -/
theorem isClassifyingMap_const (h : IsUniversalPrincipalBundle G π) (hp : IsPrincipalBundle G p)
    (τ : C(E, G)) (hτ : ∀ (g : G) (e : E), τ (g • e) = g * τ e) (y : EG) :
    IsPrincipalBundle.IsClassifyingMap G π p (ContinuousMap.const M (π y)) := by
  have hπ : IsPrincipalBundle G π := .of_isUniversalPrincipalBundle h
  have hs : ContinuousSMul G EG := hπ.continuousSMul
  refine ⟨h, hp, ⟨fun e => τ e • y, τ.continuous.smul continuous_const⟩, fun g e => ?_,
    fun e => hπ.map_smul (τ e) y⟩
  change τ (g • e) • y = g • τ e • y
  rw [hτ, mul_smul]

end IsUniversalPrincipalBundle

namespace IsPrincipalBundle.IsClassifyingMap

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {EG BG : Type*}
  [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {π : EG → BG} {E M E' M' : Type*}
  [TopologicalSpace E] [TopologicalSpace M] [MulAction G E] [TopologicalSpace E']
  [TopologicalSpace M'] [MulAction G E'] {p : E → M} {p' : E' → M'}

/-- Two classifying maps of a principal bundle with a family of local trivialisations and a
partition of unity on the base subordinate to their base sets are homotopic. -/
theorem homotopic_of_partitionOfUnity {γ₀ γ₁ : C(M, BG)} (h₀ : IsClassifyingMap G π p γ₀)
    (h₁ : IsClassifyingMap G π p γ₁) {ι : Type*} (ρ : PartitionOfUnity ι M)
    (c : ι → Bundle.Trivialization G p)
    (hc : ∀ i, tsupport (ρ i) ⊆ (c i).baseSet ∧ ∀ e ∈ (c i).source, ∀ g : G,
      g • e ∈ (c i).source ∧ c i (g • e) = ((c i e).1, (c i e).2 * g⁻¹)) :
    γ₀.Homotopic γ₁ := by
  obtain ⟨hU, hp, f₀, hf₀, hc₀⟩ := h₀
  obtain ⟨-, -, f₁, hf₁, hc₁⟩ := h₁
  have hπ : IsPrincipalBundle G π := .of_isUniversalPrincipalBundle hU
  have hs : ContinuousSMul G EG := hπ.continuousSMul
  have hE : ContractibleSpace EG := hU.2.2.2.2
  obtain ⟨F, hF0, hF1, hF⟩ := hp.exists_homotopy_smul_of_partitionOfUnity ρ c hc f₀ f₁ hf₀ hf₁
  obtain ⟨H, hH⟩ := hp.exists_continuousMap_prod_apply_proj hπ F hF
  refine ⟨⟨H.comp ContinuousMap.prodSwap, fun m => ?_, fun m => ?_⟩⟩
  · obtain ⟨e, rfl⟩ := hp.surjective m
    change H (p e, 0) = γ₀ (p e)
    rw [hH, hF0, hc₀]
  · obtain ⟨e, rfl⟩ := hp.surjective m
    change H (p e, 1) = γ₁ (p e)
    rw [hH, hF1, hc₁]

/-- Two classifying maps of a principal bundle over a paracompact normal base are homotopic. -/
theorem homotopic [NormalSpace M] [ParacompactSpace M] {γ₀ γ₁ : C(M, BG)}
    (h₀ : IsClassifyingMap G π p γ₀) (h₁ : IsClassifyingMap G π p γ₁) : γ₀.Homotopic γ₁ := by
  obtain ⟨ρ, c, hc⟩ := h₀.2.1.exists_partitionOfUnity_trivialization
  exact h₀.homotopic_of_partitionOfUnity h₁ ρ c hc

/-- Two classifying maps of a universal principal bundle are homotopic. -/
theorem homotopic_of_isUniversalPrincipalBundle (hp : IsUniversalPrincipalBundle G p)
    {γ₀ γ₁ : C(M, BG)} (h₀ : IsClassifyingMap G π p γ₀) (h₁ : IsClassifyingMap G π p γ₁) :
    γ₀.Homotopic γ₁ := by
  obtain ⟨ι, ρ, c, hc⟩ := hp.1
  exact h₀.homotopic_of_partitionOfUnity h₁ ρ c hc

/-- A classifying map of a principal bundle, composed with the map of bases of a morphism of
bundles into it, is a classifying map of the source bundle. -/
theorem comp {γ : C(M, BG)} (hγ : IsClassifyingMap G π p γ) (hp' : IsPrincipalBundle G p')
    (Φ : C(E', E)) (hΦ : ∀ (g : G) (e : E'), Φ (g • e) = g • Φ e) (k : C(M', M))
    (hk : ∀ e : E', p (Φ e) = k (p' e)) : IsClassifyingMap G π p' (γ.comp k) := by
  obtain ⟨hU, -, f, hf, hc⟩ := hγ
  refine ⟨hU, hp', f.comp Φ, fun g e => ?_, fun e => ?_⟩
  · change f (Φ (g • e)) = g • f (Φ e)
    rw [hΦ, hf]
  · change π (f (Φ e)) = γ (k (p' e))
    rw [hc, hk]

/-- A classifying map of a universal principal bundle is a homotopy equivalence of the bases. -/
theorem exists_homotopyEquiv (hp : IsUniversalPrincipalBundle G p) {γ : C(M, BG)}
    (hγ : IsClassifyingMap G π p γ) : ∃ e : ContinuousMap.HomotopyEquiv M BG, e.toFun = γ := by
  have hU : IsUniversalPrincipalBundle G π := hγ.1
  obtain ⟨γ', hγ'⟩ := hp.exists_isClassifyingMap_of_isUniversalPrincipalBundle hU
  have h1 : IsClassifyingMap G p p (γ'.comp γ) := by
    obtain ⟨-, hpp, f, hf, hc⟩ := hγ
    exact hγ'.comp hpp f hf γ hc
  have h2 : IsClassifyingMap G π π (γ.comp γ') := by
    obtain ⟨-, hπ, f', hf', hc'⟩ := hγ'
    exact hγ.comp hπ f' hf' γ' hc'
  exact ⟨⟨γ, γ', homotopic_of_isUniversalPrincipalBundle hp h1 hp.isClassifyingMap_id,
    homotopic_of_isUniversalPrincipalBundle hU h2 hU.isClassifyingMap_id⟩, rfl⟩

/-- A principal bundle with a constant classifying map is trivial: its total space has a
continuous map to the group that carries the action of `g` to left multiplication by `g`. -/
theorem exists_continuousMap_smul_of_const {b : BG}
    (hγ : IsClassifyingMap G π p (ContinuousMap.const M b)) :
    ∃ τ : C(E, G), ∀ (g : G) (e : E), τ (g • e) = g * τ e := by
  obtain ⟨hU, -, f, hf, hc⟩ := hγ
  obtain ⟨t, hb, ht⟩ := (IsPrincipalBundle.of_isUniversalPrincipalBundle hU).exists_leftChart b
  have hsrc : ∀ e : E, f e ∈ t.source := fun e => t.mem_source.2 (by rw [hc]; exact hb)
  refine ⟨⟨fun e => (t (f e)).2,
    continuous_snd.comp (t.continuousOn_toFun.comp_continuous f.continuous hsrc)⟩, fun g e => ?_⟩
  change (t (f (g • e))).2 = g * (t (f e)).2
  rw [hf, (ht (f e) (hsrc e) g).2]

/-- A principal bundle is the pull-back of the universal bundle along each of its classifying
maps: a morphism of bundles `f` over `γ`, taken together with `p`, is a homeomorphism of the total
space onto the fibre product `{(m, x) | γ m = π x}` of `γ` and `π`. -/
theorem exists_isEmbedding_prodMk {γ : C(M, BG)}
    (hγ : IsClassifyingMap G π p γ) :
    ∃ f : C(E, EG), (∀ (g : G) (e : E), f (g • e) = g • f e) ∧
      IsEmbedding (fun e : E => (p e, f e)) ∧
      range (fun e : E => (p e, f e)) = {q : M × EG | γ q.1 = π q.2} := by
  obtain ⟨hU, hp, f, hf, hc⟩ := hγ
  have hπ : IsPrincipalBundle G π := .of_isUniversalPrincipalBundle hU
  exact ⟨f, hf, hp.isEmbedding_prodMk hπ f hf, hp.range_prodMk hπ hf hc⟩

/-- Two principal bundles over one base with a common classifying map are isomorphic. -/
theorem exists_homeomorph {E₂ : Type*} [TopologicalSpace E₂] [MulAction G E₂] {p₂ : E₂ → M}
    {γ : C(M, BG)} (hγ : IsClassifyingMap G π p γ) (hγ₂ : IsClassifyingMap G π p₂ γ) :
    ∃ Φ : E ≃ₜ E₂, (∀ e : E, p₂ (Φ e) = p e) ∧ ∀ (g : G) (e : E), Φ (g • e) = g • Φ e := by
  obtain ⟨hU, hp, f, hf, hc⟩ := hγ
  obtain ⟨-, hp₂, f₂, hf₂, hc₂⟩ := hγ₂
  obtain ⟨Φ, h1, -, h3⟩ := hp.exists_homeomorph_of_apply_proj_eq hp₂
    (.of_isUniversalPrincipalBundle hU) f f₂ hf hf₂ hc hc₂
  exact ⟨Φ, h1, h3⟩

end IsPrincipalBundle.IsClassifyingMap

namespace IsUniversalPrincipalBundle

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {EG BG : Type*}
  [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {π : EG → BG} {E M : Type*}
  [TopologicalSpace E] [TopologicalSpace M] [MulAction G E] {p : E → M}

/-- The bases of two universal principal bundles of one group are homotopy equivalent: the
classifying space of the group is determined up to homotopy equivalence. -/
theorem nonempty_homotopyEquiv (h : IsUniversalPrincipalBundle G π)
    (hp : IsUniversalPrincipalBundle G p) : Nonempty (ContinuousMap.HomotopyEquiv M BG) := by
  obtain ⟨γ, hγ⟩ := h.exists_isClassifyingMap_of_isUniversalPrincipalBundle hp
  obtain ⟨e, -⟩ := hγ.exists_homotopyEquiv hp
  exact ⟨e⟩

end IsUniversalPrincipalBundle
