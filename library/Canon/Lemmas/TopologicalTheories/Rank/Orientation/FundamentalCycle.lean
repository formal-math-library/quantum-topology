/-
A compact oriented topological manifold has a relative fundamental cycle.
-/
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.Duality.Orientation
import Canon.Lemmas.TopologicalTheories.Rank.Orientation.Squeeze
import Canon.Lemmas.TopManifold.OrientationChains
import Canon.TopManifold.RhoInvariant

/-!
# Relative fundamental cycles

An oriented compact manifold has a fundamental chain on every compact part of its interior.  The
end of the squeeze of a collar moves one of them to a relative fundamental cycle.

Route: a point is reached by the squeeze only from a compact part of the interior, and the chain
of that part is homologous to the first one relative to the complement of the squeezed part.

## Main results

* `FarTopology.Rank.exists_isRelativeFundamentalCycle`.
-/

open AlgebraicTopology Set Topology
open TopManifold TopManifold.IsRhoInvariant
open scoped unitInterval

noncomputable section

namespace FarTopology.Rank

/-- **A compact oriented manifold has a relative fundamental cycle.** -/
theorem exists_isRelativeFundamentalCycle {W : Type} [TopologicalSpace W] [CompactSpace W]
    (hW : IsTopologicalManifold 4 W) (o : Orientation 4 W) :
    ∃ z : singularChain W 4, IsRelativeFundamentalCycle z := by
  have := hW.t2Space
  obtain ⟨O, hO, -⟩ := o.exists_isOrientation hW
  let ι : C(↥(manifoldInterior 4 W), W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : IsOpenEmbedding ι := hW.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
  have hint : ∀ x, x ∉ boundary 4 W → x ∈ manifoldInterior 4 W := fun x hx _ => hx
  obtain ⟨H, K, hK, hKb, hH0, hHfix, hH1⟩ := exists_squeeze hW (e := ContinuousMap.id W)
    IsClosedEmbedding.id
    (isClosed_boundary_of_forall_exists_chart
      fun x => hW.exists_halfSpace_chart x).isOpen_compl.isOpenEmbedding_subtypeVal
  rw [ContinuousMap.coe_id, image_id, compl_compl] at hHfix hH1
  rw [ContinuousMap.coe_id, image_id] at hKb
  have hsub : ∀ {L : Set W}, Disjoint L (boundary 4 W) → IsCompact L → IsCompact (ι ⁻¹' L) :=
    fun hd hL => hι.isInducing.isCompact_preimage' hL fun x hx =>
      ⟨⟨x, hint x (disjoint_left.1 hd hx)⟩, rfl⟩
  have hKd : Disjoint K (boundary 4 W) := disjoint_left.2 fun _ hx => hKb hx
  obtain ⟨z₀, hz₀⟩ := exists_isOrientedFundamentalChain hO (hsub hKd hK)
  let H₁ : C(W, W) := homotopySlice H 1
  let P : singularChain ↥(manifoldInterior 4 W) 4 →ₗ[ℤ] singularChain W 4 :=
    singularChainPush 4 H₁ ∘ₗ singularChainPush 4 ι
  have hend : ∀ {n : ℕ} (c : singularChain ↥(manifoldInterior 4 W) n),
      c ∈ singularChainsIn _ (ι ⁻¹' K)ᶜ n →
        singularChainPush n H₁ (singularChainPush n ι c) ∈ singularChainsIn W (boundary 4 W) n :=
    fun {n} c hc => singularChainPush_mem_singularChainsIn n H₁ (S := Kᶜ) (T := boundary 4 W) hH1
      (singularChainPush_mem_singularChainsIn n ι (S := (ι ⁻¹' K)ᶜ) (T := Kᶜ) (fun _ h => h) hc)
  refine ⟨P z₀, ?_, fun x hx c hc => ?_⟩
  · show singularChainBoundary W 4 (singularChainPush 4 H₁ (singularChainPush 4 ι z₀)) ∈ _
    rw [singularChainBoundary_singularChainPush, singularChainBoundary_singularChainPush]
    exact hend _ hz₀.1
  -- the part of the interior that the squeeze brings to `x`
  set L : Set W := K ∪ Prod.snd '' (H ⁻¹' {x}) with hL
  have hLc : IsCompact L := hK.union ((isClosed_singleton.preimage H.continuous).isCompact.image
    continuous_snd)
  have hLd : Disjoint L (boundary 4 W) := disjoint_union_left.2 ⟨hKd,
    disjoint_left.2 fun y hy hb => by
    obtain ⟨⟨t, y⟩, ht, rfl⟩ := hy
    exact hx (show x ∈ boundary 4 W from (mem_singleton_iff.1 ht).symm.trans (hHfix t y hb) ▸ hb)⟩
  obtain ⟨z₂, hz₂⟩ := exists_isOrientedFundamentalChain hO (hsub hLd hLc)
  have hxL : x ∈ L := Or.inr ⟨(0, x), hH0 x, rfl⟩
  have hxi : x ∈ manifoldInterior 4 W := hint x hx
  -- the two squeezed chains differ in the boundary
  obtain ⟨w, u, hu, hw⟩ := (hz₂.mono (preimage_mono subset_union_left)).homologousRel hO
    (hsub hKd hK) hz₀
  have h₁ : HomologousRel {x}ᶜ (P z₂) (P z₀) :=
    ⟨singularChainPush 5 H₁ (singularChainPush 5 ι w), P u, singularChainsIn_mono
      (subset_compl_singleton_iff.2 hx) _ (hend _ hu), by
      rw [singularChainBoundary_singularChainPush, singularChainBoundary_singularChainPush]
      show P (singularChainBoundary _ 5 w) = _
      rw [hw, map_sub, map_sub]⟩
  -- the squeeze does not move the larger chain near `x`
  have h₂ : HomologousRel {x}ᶜ (singularChainPush 4 ι z₂) (P z₂) := by
    have hid : singularChainPush 4 (homotopySlice H 0) (singularChainPush 4 ι z₂) =
        singularChainPush 4 ι z₂ := by
      rw [← singularChainPush_comp, show (homotopySlice H 0).comp ι = ι from
        ContinuousMap.ext fun y => hH0 _]
    refine ⟨prismOperator H 4 (singularChainPush 4 ι z₂),
      prismOperator H 3 (singularChainBoundary W 4 (singularChainPush 4 ι z₂)),
      prismOperator_mem_singularChainsIn H 3 (S := Lᶜ) (T := {x}ᶜ) (fun y hy t h => hy
        (Or.inr ⟨(t, y), h, rfl⟩)) ?_, ?_⟩
    · rw [singularChainBoundary_singularChainPush]
      exact singularChainPush_mem_singularChainsIn 3 ι (S := (ι ⁻¹' L)ᶜ) (T := Lᶜ)
        (fun _ h => h) hz₂.1
    · rw [singularChainBoundary_prismOperator_succ, hid]
      rfl
  -- generation
  set p : ↥(manifoldInterior 4 W) := ⟨x, hxi⟩
  have himg : ι '' {p} = {x} := image_singleton
  obtain ⟨c', hc', hcc⟩ := exists_homologousRel_singularChainPush hι (K := {p})
    (by rw [himg]; exact isClosed_singleton) c (by rwa [himg])
  obtain ⟨m, hm⟩ := hO.exists_homologousRel_zsmul (by norm_num) (hz₂.2 p hxL) c' hc'
  have hm' := hm.singularChainPush_compl hι.injective
  rw [himg, map_zsmul] at hm'
  rw [himg] at hcc
  obtain ⟨w', u', hu', hw'⟩ := ((hcc.trans hm').trans ((h₂.trans h₁).zsmul m)).symm
  exact ⟨m, w', u', hu', hw'⟩

end FarTopology.Rank
