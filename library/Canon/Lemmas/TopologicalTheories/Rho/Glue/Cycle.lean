/-
The cycle of two bounding manifolds glued along their boundary.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Bounding.Cycle
import Canon.Lemmas.TopologicalTheories.Rho.Glue.Glued
import Canon.Lemmas.TopologicalFour.LTwoSignature.LocalDuality

/-!
# The glued cycle

Two relative fundamental cycles whose boundaries are the same cycle of the common boundary, up to
boundaries in it, give a cycle of the glued manifold.  It generates the local homology off the
seam, where only one of the two counts, and hence on the seam, because near a point it is one
multiple of one generator.

## Main results

* `FarTopology.Rho.Glued.isLocallyGenerating`: the glued cycle is locally generating.
-/

open CategoryTheory Simplicial Opposite Set Topology AlgebraicTopology
open TopManifold TopManifold.IsRhoInvariant TopologicalFour.LTwo

noncomputable section

namespace FarTopology.Rho

variable {M V W X : Type} [TopologicalSpace M] [TopologicalSpace V] [TopologicalSpace W]
  [TopologicalSpace X] [T2Space X]

/-- A relative fundamental cycle, less a chain of the boundary and pushed along an embedding which
is open on the interior, generates at the images of the interior points. -/
theorem generatesAt_push_sub [T2Space V] (hV : IsTopologicalManifold 4 V) {e : C(V, X)}
    (he : IsEmbedding e) (hopen : IsOpen (e '' (boundary 4 V)ᶜ)) {z b : singularChain V 4}
    (hz : IsRelativeFundamentalCycle z) (hb : b ∈ singularChainsIn V (boundary 4 V) 4)
    {v : V} (hv : v ∉ boundary 4 V) :
    GeneratesAt (singularChainPush 4 e (z - b)) (e v) := by
  obtain ⟨hzb, hgen⟩ := isRelativeFundamentalCycle_iff.1 hz
  have hsub : boundary 4 V ⊆ ({v}ᶜ : Set V) := fun p hp h =>
    hv ((show p = v from h) ▸ hp)
  have hb' : singularChainBoundary V 4 b ∈ singularChainsIn V {v}ᶜ 3 := by
    refine singularChainsIn_mono hsub _ ?_
    obtain ⟨c, rfl⟩ := hb
    exact ⟨singularChainBoundary _ 4 c, (singularChainBoundary_singularChainPush 4 _ c).symm⟩
  have hgv : GeneratesAt (z - b) v :=
    (hgen v hv).of_homologousRel (HomologousRel.of_sub (HomologousRel.of_mem (by
      rw [sub_sub_cancel_left]
      exact neg_mem (singularChainsIn_mono hsub _ hb))))
      (by
        rw [map_sub]
        exact sub_mem (singularChainsIn_mono hsub _ hzb) hb')
  obtain ⟨Φ, hΦ⟩ := Rank.exists_chart_of_notMem_boundary hV hv
  have hbo : IsOpen (boundary 4 V)ᶜ :=
    (isClosed_boundary_of_forall_exists_chart fun x => hV.exists_halfSpace_chart x).isOpen_compl
  set Φ' := Φ.restrOpen _ hbo
  refine GeneratesAt.push (e := Φ') ⟨hΦ, hv⟩
    ⟨he.comp IsEmbedding.subtypeVal, ?_⟩ (fun p hp => he.injective hp) hgv
  obtain ⟨O, hO, hOe⟩ := he.isInducing.isOpen_iff.1 Φ'.open_source
  have : range (Φ'.source.domRestrict e) = O ∩ e '' (boundary 4 V)ᶜ := by
    rw [Set.range_domRestrict]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(Set.ext_iff.1 hOe p).2 hp, p, hp.2, rfl⟩
    · rintro ⟨hx, p, -, rfl⟩
      exact ⟨p, (Set.ext_iff.1 hOe p).1 hx, rfl⟩
  rw [this]
  exact hO.inter hopen

/-- **The glued cycle is locally generating.** -/
theorem Glued.isLocallyGenerating {iV : C(M, V)} {iW : C(M, W)} (G : Glued iV iW X)
    [T2Space V] [T2Space W] (hV : IsTopologicalManifold 4 V) (hW : IsTopologicalManifold 4 W)
    (hbV : range iV = boundary 4 V) (hbW : range iW = boundary 4 W) {zM : singularChain M 3}
    {zV bV : singularChain V 4} {zW bW : singularChain W 4}
    (hzV : IsRelativeFundamentalCycle zV) (hV' : bV ∈ singularChainsIn V (boundary 4 V) 4)
    (heV : singularChainBoundary V 4 zV =
      singularChainPush 3 iV zM + singularChainBoundary V 4 bV)
    (hzW : IsRelativeFundamentalCycle zW) (hW' : bW ∈ singularChainsIn W (boundary 4 W) 4)
    (heW : singularChainBoundary W 4 zW =
      singularChainPush 3 iW zM + singularChainBoundary W 4 bW) :
    IsLocallyGenerating
      (singularChainPush 4 G.eA (zV - bV) - singularChainPush 4 G.eB (zW - bW)) := by
  set Z := singularChainPush 4 G.eA (zV - bV) - singularChainPush 4 G.eB (zW - bW) with hZ
  have hZ0 : singularChainBoundary X 4 Z = 0 := by
    rw [hZ, map_sub, singularChainBoundary_singularChainPush,
      singularChainBoundary_singularChainPush, map_sub (singularChainBoundary V 4), heV,
      map_sub (singularChainBoundary W 4), heW, add_sub_cancel_right, add_sub_cancel_right,
      ← singularChainPush_comp, ← singularChainPush_comp, G.eA_comp, G.eB_comp, sub_self]
  have himA : G.eA '' boundary 4 V = range G.seam.mid := by
    rw [← hbV, ← range_comp, ← ContinuousMap.coe_comp, G.eA_comp]
  have himB : G.eB '' boundary 4 W = range G.seam.mid := by
    rw [← hbW, ← range_comp, ← ContinuousMap.coe_comp, G.eB_comp]
  have hA : G.eA '' (boundary 4 V)ᶜ = G.seam.Bᶜ := by
    rw [compl_eq_univ_sdiff, image_sdiff G.isEmbedding_eA.injective, image_univ, G.range_eA,
      himA, ← G.seam.inter_eq]
    ext x
    have hu := G.seam.union.symm.subset (mem_univ x)
    simp only [mem_union] at hu
    simp only [mem_sdiff, mem_inter_iff, mem_compl_iff]
    tauto
  have hB : G.eB '' (boundary 4 W)ᶜ = G.seam.Aᶜ := by
    rw [compl_eq_univ_sdiff, image_sdiff G.isEmbedding_eB.injective, image_univ, G.range_eB,
      himB, ← G.seam.inter_eq]
    ext x
    have hu := G.seam.union.symm.subset (mem_univ x)
    simp only [mem_union] at hu
    simp only [mem_sdiff, mem_inter_iff, mem_compl_iff]
    tauto
  have hb : ∀ x, singularChainBoundary X 4 Z ∈ singularChainsIn X {x}ᶜ 3 := fun x => by
    rw [hZ0]
    exact zero_mem _
  have hoff : ∀ x, x ∉ G.seam.B → GeneratesAt Z x := fun x hx => by
    obtain ⟨v, hv, rfl⟩ := hA.symm.subset hx
    have hne : ∀ w, G.eB w ∈ ({G.eA v}ᶜ : Set X) := fun w h => hx (by
      rw [← G.range_eB, ← mem_singleton_iff.1 h]
      exact mem_range_self w)
    refine (generatesAt_push_sub hV G.isEmbedding_eA
      (hA ▸ G.seam.isClosed_B.isOpen_compl) hzV hV' hv).of_homologousRel
      (HomologousRel.of_sub (HomologousRel.of_mem ?_)) (hb _)
    rw [hZ, sub_sub_cancel_left]
    exact neg_mem (singularChainPush_mem_singularChainsIn_of_forall _ _ hne _)
  have hoff' : ∀ x, x ∉ G.seam.A → GeneratesAt Z x := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := hB.symm.subset hx
    have hne : ∀ v, G.eA v ∈ ({G.eB w}ᶜ : Set X) := fun v h => hx (by
      rw [← G.range_eA, ← mem_singleton_iff.1 h]
      exact mem_range_self v)
    refine ((generatesAt_push_sub hW G.isEmbedding_eB (hB ▸ G.seam.isClosed_A.isOpen_compl)
      hzW hW' hw).zsmul isUnit_one.neg).of_homologousRel
      (HomologousRel.of_sub (HomologousRel.of_mem ?_)) (hb _)
    rw [hZ, neg_smul, one_smul, sub_neg_eq_add, sub_add_cancel]
    exact singularChainPush_mem_singularChainsIn_of_forall _ _ hne _
  refine ⟨hZ0, fun x c hc => (show GeneratesAt Z x from ?_).2 c hc⟩
  by_cases hxA : x ∉ G.seam.A
  · exact hoff' x hxA
  by_cases hxB : x ∉ G.seam.B
  · exact hoff x hxB
  obtain ⟨y, rfl⟩ := G.seam.inter ⟨not_not.1 hxA, not_not.1 hxB⟩
  obtain ⟨N, hN, z₀, m, h⟩ :=
    exists_nhds_generator (G.exists_chart (G.seam.collar (0, y))) Z (hb _)
  have hlim : Filter.Tendsto (fun s : ℝ => G.seam.collar (s, y)) (𝓝[>] 0)
      (𝓝 (G.seam.collar (0, y))) :=
    ((G.seam.collar.continuous.comp
      (continuous_id.prodMk continuous_const)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), G.seam.collar (s, y) ∈ N := hlim hN
  obtain ⟨s, hsN, hs⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨h₀, hfree, hb', hm⟩ := h _ (mem_of_mem_nhds hN)
  obtain ⟨h₀s, hfrees, hbs, hms⟩ := h _ hsN
  exact (generatesAt_iff_isUnit h₀ hfree hb' hm).2
    ((generatesAt_iff_isUnit h₀s hfrees hbs hms).1
      (hoff _ fun hsB => (not_lt.2 ((G.seam.mem_B s y).1 hsB)) hs))

end FarTopology.Rho
