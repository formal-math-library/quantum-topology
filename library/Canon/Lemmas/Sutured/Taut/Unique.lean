/-
The class of `R(γ)` is unique.
-/
import Canon.Lemmas.Sutured.Taut.Surfaces

/-!
# The class of `R(γ)`

The class `[R(γ)]` in `H₂(M, γ; ℤ)` of a sutured manifold does not depend on the fundamental cycle
of `M` whose boundary is divided.

## Main results

* `Sutured.SuturedManifold.existsUnique_isClassOfR`
-/

open AlgebraicTopology Set Topology
open scoped Manifold ContDiff

noncomputable section

/-- A chain of a subspace lies in a set if its image does. -/
theorem AlgebraicTopology.mem_singularChainsIn_preimage_val {X : Type} [TopologicalSpace X]
    {B S : Set X} {n : ℕ} {c : singularChain B n}
    (h : singularChainPush n ⟨Subtype.val, continuous_subtype_val⟩ c ∈ singularChainsIn X S n) :
    c ∈ singularChainsIn B (Subtype.val ⁻¹' S) n := by
  let ι : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  refine mem_singularChainsIn_of_singularChainPush_mem (f := ι) (S := ι ⁻¹' S)
    Subtype.val_injective ?_
  rw [image_preimage_eq_inter_range]
  exact mem_singularChainsIn_inter h
    (singularChainPush_mem_singularChainsIn_of_forall n ι (fun x => mem_range_self x) c)

namespace Sutured.SuturedManifold

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : SuturedManifold o)

/-- The chain `z₁ - z₂` of `R(γ)` agrees near each interior point of `R(γ)`, up to sign, with the
boundary of the fundamental cycle. -/
theorem exists_chain_boundary {μ : singularChain M 3} (hμ : Manifold.IsFundamentalCycle o μ)
    {z₁ z₂ : singularChain M 2} (h₁ : z₁ ∈ singularChainsIn M γ.rPlus 2)
    (h₂ : z₂ ∈ singularChainsIn M γ.rMinus 2)
    (hv : singularChainBoundary M 3 μ - z₁ - z₂ ∈ singularChainsIn M (γ.annuli ∪ γ.tori) 2) :
    ∃ y d : singularChain ((𝓡∂ 3).boundary M) 2,
      singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ y = singularChainBoundary M 3 μ ∧
      singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ d = z₁ - z₂ ∧
      ∀ x : (𝓡∂ 3).boundary M, (x : M) ∉ γ.annuli ∪ γ.tori →
        ((x : M) ∈ γ.rPlus → HomologousRel {x}ᶜ y d) ∧
          ((x : M) ∉ γ.rPlus → HomologousRel {x}ᶜ (-y) d) := by
  let ι : C((𝓡∂ 3).boundary M, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hlift : ∀ {c : singularChain M 2}, c ∈ singularChainsIn M ((𝓡∂ 3).boundary M) 2 →
      ∃ e, singularChainPush 2 ι e = c := fun h =>
    exists_singularChainPush_eq_of_isEmbedding (f := ι) IsEmbedding.subtypeVal (by
      rwa [show range ι = (𝓡∂ 3).boundary M from Subtype.range_val])
  have hR : γ.surfaceR ⊆ (𝓡∂ 3).boundary M := fun x hx => by
    rw [γ.boundary_eq]
    exact Or.inl (Or.inl hx)
  have hoff : ∀ {S : Set M} {c : singularChain ((𝓡∂ 3).boundary M) 2} {x : (𝓡∂ 3).boundary M},
      (x : M) ∉ S → singularChainPush 2 ι c ∈ singularChainsIn M S 2 →
        c ∈ singularChainsIn _ {x}ᶜ 2 := fun {S c x} hx h => by
    have h1 : Subtype.val ⁻¹' S ⊆ {x}ᶜ := subset_compl_singleton_iff.2 hx
    exact singularChainsIn_mono h1 2 (mem_singularChainsIn_preimage_val h)
  obtain ⟨y, hy⟩ := hlift hμ.2.1
  obtain ⟨e₁, rfl⟩ := hlift (singularChainsIn_mono (subset_union_left.trans hR) 2 h₁)
  obtain ⟨e₂, rfl⟩ := hlift (singularChainsIn_mono (subset_union_right.trans hR) 2 h₂)
  rw [← hy, ← map_sub, ← map_sub] at hv
  refine ⟨y, e₁ - e₂, hy, map_sub _ _ _, fun x hx => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · have h2 := hoff (fun h => disjoint_left.1 γ.disjoint_rPlus_rMinus hp h) h₂
    refine .of_sub (.of_mem ?_)
    convert sub_mem (neg_mem (hoff hx hv)) (add_mem h2 h2) using 1
    abel
  · have h1 := hoff hp h₁
    refine .of_sub (.of_mem ?_)
    convert add_mem (hoff hx hv) (add_mem h1 h1) using 1
    abel

/-- **`R(γ)` has exactly one class** in `H₂(M, γ; ℤ)`. -/
theorem existsUnique_isClassOfR : ∃! r, γ.IsClassOfR r := by
  obtain ⟨μ, hμ, z₁, h₁, z₂, h₂, hv⟩ := γ.exists_isFundamentalCycle
  refine ⟨_, ⟨μ, hμ, z₁, h₁, z₂, h₂, hv, rfl⟩, ?_⟩
  rintro _ ⟨μ', hμ', z₁', h₁', z₂', h₂', hv', rfl⟩
  let ι : C((𝓡∂ 3).boundary M, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hb := singularChainBoundary_mem_annuli_union_tori
    (singularChainBoundary_singularChainBoundary 1 μ) h₁ h₂ hv
  have hb' := singularChainBoundary_mem_annuli_union_tori
    (singularChainBoundary_singularChainBoundary 1 μ') h₁' h₂' hv'
  refine relChainClass_eq_of_homologousRel hb' ?_
  obtain ⟨y, d, hy, hd, hyd⟩ := γ.exists_chain_boundary hμ h₁ h₂ hv
  obtain ⟨y', d', hy', hd', hyd'⟩ := γ.exists_chain_boundary hμ' h₁' h₂' hv'
  rw [← hd, singularChainBoundary_singularChainPush] at hb
  rw [← hd', singularChainBoundary_singularChainPush] at hb'
  replace hb := mem_singularChainsIn_preimage_val hb
  replace hb' := mem_singularChainsIn_preimage_val hb'
  -- the boundaries of the two fundamental cycles are homologous in the boundary
  have hyy : HomologousRel ∅ y' y := by
    obtain ⟨w, u, hu, hw⟩ := hμ'.homologousRel_boundary hμ
    obtain ⟨b, rfl⟩ := exists_singularChainPush_eq_of_isEmbedding (f := ι) IsEmbedding.subtypeVal
      (n := 3) (c := u) (by rwa [show range ι = (𝓡∂ 3).boundary M from Subtype.range_val])
    refine ⟨b, 0, zero_mem _, singularChainPush_injective 2 (f := ι) Subtype.val_injective ?_⟩
    have h := singularChainBoundary_singularChainBoundary 2 w
    rw [hw, map_sub, map_sub, sub_eq_zero] at h
    rw [sub_zero, map_sub, hy, hy', h]
    exact (singularChainBoundary_singularChainPush 3 ι b).symm
  obtain ⟨G, -, W, h0, -, hW, -, -, hG, hN⟩ := γ.exists_squeeze
  have hloc : ∀ x ∈ Wᶜ, HomologousRel {x}ᶜ d' d := fun x hx => by
    have hxN : (x : M) ∉ γ.annuli ∪ γ.tori := fun h => hx (hN x h).1
    have h := hyy.mono (empty_subset {x}ᶜ)
    by_cases hp : (x : M) ∈ γ.rPlus
    · exact ((hyd' x hxN).1 hp).symm.trans (h.trans ((hyd x hxN).1 hp))
    · exact ((hyd' x hxN).2 hp).symm.trans (h.neg.trans ((hyd x hxN).2 hp))
  have hdd : HomologousRel W d' d := by
    have : CompactSpace ((𝓡∂ 3).boundary M) :=
      isCompact_iff_compactSpace.1 ((𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)).isCompact
    have h := (Manifold.isLocallyDetected_of_isInteriorPoint (I := 𝓡 2) finrank_euclideanSpace_fin
      hW.isClosed_compl.isCompact fun _ _ => BoundarylessManifold.isInteriorPoint).2 (d - d')
    rw [compl_compl] at h
    refine .of_sub (h ?_ fun x hx => ?_)
    · rw [map_sub]
      exact singularChainsIn_mono (fun x hx => (hN x hx).1) 1 (sub_mem hb hb')
    · simpa [sub_eq_add_neg] using (hloc x hx).symm.add (.refl _ (-d'))
  rw [← hd, ← hd']
  exact (HomologousRel.of_collapse (N := W) G h0 (fun t x hx => (hN x hx).2 t) hG hb' hb
    hdd).push ι fun x hx => hx

end Sutured.SuturedManifold
