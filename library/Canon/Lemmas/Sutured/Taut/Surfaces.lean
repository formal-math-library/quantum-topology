/-
The class of a surface in a sutured manifold is the cap product with a map to the circle.
-/
import Canon.Lemmas.Checks.Manifold3.HomologicalDual.SignedParts
import Canon.Lemmas.Checks.Manifold3.HomologicalDual.SurfaceSides
import Canon.Lemmas.FurtherTheory.Lasagna.BoundaryHomologous
import Canon.Lemmas.FurtherTheorems.DualSurface.Submanifold
import Canon.Lemmas.Sutured.Taut.Squeeze
import Canon.Lemmas.Sutured.Taut.SurfaceClass
import Canon.Lemmas.Sutured.Taut.Weights
import Canon.Lemmas.TopManifold.OrientationTransport

/-!
# Surfaces off `R(γ)` and maps to the circle

A compact orientable surface `S` in a sutured manifold `(M, γ)` that does not meet `R(γ)` has a
collar off `R(γ)`.  The class of `S` in `H₂(M, γ; ℤ)`, where `γ` is the union of the annuli and
tori, is the cap product of a fundamental cycle of `M` with the turns of the map to the circle that
passes across `S` in the collar.

## Main results

* `Sutured.SuturedManifold.isClassOfSurface_iff_exists_isPassage`
* `Sutured.SuturedManifold.IsClassOfR.isHomologousToR_iff`
-/

open AlgebraicTopology Set Topology TopManifold Checks.DualSurface
open Checks.HomologicalDual Checks.SurfaceDuality SpinorCocycle
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.SuturedManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : Set M} {k : ℕ} {μ : singularChain M 3}
  {s : relativeHomology ℤ (univ : Set M) (γ.annuli ∪ γ.tori) (subset_univ _) 2}

/-- The annuli and tori lie in the boundary. -/
theorem annuli_union_tori_subset : γ.annuli ∪ γ.tori ⊆ (𝓡∂ 3).boundary M :=
  union_subset (iUnion_subset fun i => (image_subset_range _ _).trans (γ.collar_subset i))
    fun _ hx => γ.boundary_eq.superset (.inl (.inr hx))

/-- The points of the boundary off `R(γ)` lie in the annuli and tori. -/
theorem mem_annuli_union_tori {x : M} (hx : x ∈ (𝓡∂ 3).boundary M) (hR : x ∉ γ.surfaceR) :
    x ∈ γ.annuli ∪ γ.tori := by
  rw [γ.boundary_eq] at hx
  obtain ⟨h | h⟩ | h := hx
  · exact (hR h).elim
  · exact .inr h
  · exact .inl (iUnion_mono (fun i => image_mono (preimage_mono Ioo_subset_Icc_self)) h)

/-- **The class of a surface and maps to the circle.** -/
theorem isClassOfSurface_iff_exists_isPassage (hk : Surface.HasChiMinus S k)
    (hμ : Manifold.IsFundamentalCycle o μ)
    (hμR : singularChainBoundary M 3 μ ∈
      singularChainsIn M (γ.annuli ∪ γ.tori) 2 ⊔ singularChainsIn M γ.surfaceR 2) :
    IsProperSubmanifold 3 2 S ∧ Disjoint S γ.surfaceR ∧ IsClassOfSurface S s ↔
      ∃ (c : ↥S × ℝ → M) (F : C(M, Circle)), IsTwoSidedCollar c ∧ (∀ q, c q ∉ γ.surfaceR) ∧
        IsPassage c univ F ∧ relChainClass (γ.annuli ∪ γ.tori) 2
          (frontCapChain 1 2 3 (factorCochain fun y => (F y : ℂ)) μ) = s := by
  have hSc : IsCompact S := isCompact_iff_compactSpace.2 hk.compactSpace
  have hS := FurtherTheorems.DualSurface.exists_halfPlane_chart hk
  have hB := isClosed_boundary_of_forall_exists_chart hS
  have hR : IsClosed γ.surfaceR := γ.isClosed_rPlus.union γ.isClosed_rMinus
  have hRM : γ.surfaceR ⊆ (𝓡∂ 3).boundary M := fun x hx => γ.boundary_eq.superset (.inl (.inl hx))
  -- the isotopy moves a neighbourhood `V` of the annuli and tori in the boundary into them
  obtain ⟨G, hG, hG0, hGN, hG1⟩ := γ.exists_isotopy_squeezing
  have hGM : ∀ x, G 1 x ∈ (𝓡∂ 3).boundary M ↔ x ∈ (𝓡∂ 3).boundary M := fun x => by
    rw [← boundary_eq_modelBoundary]
    exact mem_boundary_iff_of_isOpenEmbedding (G 1).isOpenEmbedding x
  let V : Set M := {x ∈ (𝓡∂ 3).boundary M | G 1 x ∉ γ.surfaceR}
  have hVM : V ⊆ (𝓡∂ 3).boundary M := sep_subset _ _
  have hGV : ∀ x ∈ V, G 1 x ∈ γ.annuli ∪ γ.tori := fun x hx =>
    mem_annuli_union_tori ((hGM x).2 hx.1) hx.2
  have hNV : γ.annuli ∪ γ.tori ⊆ V := fun x hx => ⟨annuli_union_tori_subset hx, hG1 x hx⟩
  have hVc : IsClosed ((𝓡∂ 3).boundary M \ V) := by
    have h : (𝓡∂ 3).boundary M \ V = G 1 ⁻¹' γ.surfaceR := by
      ext x
      exact ⟨fun h => by_contra fun hx => h.2 ⟨h.1, hx⟩,
        fun h => ⟨(hGM x).1 (hRM h), fun hx => hx.2 h⟩⟩
    rw [h]
    exact hR.preimage (G 1).continuous
  have hμV : Disjoint S γ.surfaceR → singularChainBoundary M 3 μ ∈
      singularChainsIn M V 2 ⊔ singularChainsIn M Sᶜ 2 := fun h =>
    sup_le_sup (singularChainsIn_mono hNV 2) (singularChainsIn_mono h.subset_compl_left 2) hμR
  have key : ∀ {c : ↥S × ℝ → M} {F : C(M, Circle)} {z : singularChain S 2},
      (∀ q, c q ∉ γ.surfaceR) → IsPassage c univ F →
      singularChainBoundary S 2 z ∈ singularChainsIn S (boundary 2 ↥S) 1 →
      MapsTo Subtype.val (boundary 2 ↥S) (γ.annuli ∪ γ.tori) →
      HomologousRel V (singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ z)
        (frontCapChain 1 2 3 (factorCochain fun y => (F y : ℂ)) μ) →
      relChainClass (γ.annuli ∪ γ.tori) 2
          (singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ z) =
        relChainClass (γ.annuli ∪ γ.tori) 2
          (frontCapChain 1 2 3 (factorCochain fun y => (F y : ℂ)) μ) := by
    intro c F z hcR hF hz hN h
    have h1 : singularChainBoundary M 2 (singularChainPush 2
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, M)) z) ∈
          singularChainsIn M (γ.annuli ∪ γ.tori) 1 := by
      rw [singularChainBoundary_singularChainPush]
      exact singularChainPush_mem_singularChainsIn 1 _ (fun x hx => hN hx) hz
    refine relChainClass_eq_of_homologousRel h1 (HomologousRel.of_collapse
      ⟨fun p => G p.1 p.2, hG⟩ hG0 hGN hGV h1 ?_ h)
    refine singularChainBoundary_frontCapChain_mem_of_sup (n := 1)
      (singularCoboundary_factorCochain F) (fun σ hσ => factorCochain_eq_zero F fun t => ?_) hμR
    rw [hF.eq_one _ fun ⟨q, _, hq⟩ => hcR q (hq ▸ hσ t)]
    exact Circle.exp_pi_ne_one.symm
  constructor
  · rintro ⟨hSp, hSR, hs⟩
    obtain ⟨hN, z, hz, hgen, rfl⟩ := (isClassOfSurface_iff hB).1 hs
    obtain ⟨c, hc⟩ := exists_isTwoSidedCollar o hSp hk
    obtain ⟨d, hd, hdR⟩ := hc.exists_forall_mem hSc hR.isOpen_compl hSR.subset_compl_right
    obtain ⟨c', F, hc', hr, hF, h⟩ := exists_isPassage_homologousRel hk hd hμ hVM hVc
      (fun p hp => hNV (mem_annuli_union_tori hp (hdR p).2)) (hμV hSR) hz hgen
    have hcR : ∀ q, c' q ∉ γ.surfaceR := fun q => by
      obtain ⟨p, hp⟩ := hr ⟨q, rfl⟩
      rw [← hp]
      exact (hdR p).2
    exact ⟨c', F, hc', hcR, hF, (key hcR hF hz hN h).symm⟩
  · rintro ⟨c, F, hc, hcR, hF, rfl⟩
    have hSR : Disjoint S γ.surfaceR := disjoint_left.2 fun x hx hxR => hcR (⟨x, hx⟩, 0) (by
      rwa [hc.apply_zero])
    have hN : MapsTo Subtype.val (boundary 2 ↥S) (γ.annuli ∪ γ.tori) := fun x hx => by
      have h := (apply_mem_boundary_iff hc hS x 0).2 hx
      rw [hc.apply_zero] at h
      exact mem_annuli_union_tori h (disjoint_left.1 hSR x.2)
    obtain ⟨z, hz, hgen, h⟩ := exists_chain_homologousRel hk hc hμ hVM hVc
      (fun p hp => hNV (mem_annuli_union_tori hp (hcR p))) (hμV hSR) hF
    refine ⟨?_, hSR, (isClassOfSurface_iff hB).2 ⟨hN, z, hz, hgen, key hcR hF hz hN h⟩⟩
    obtain rfl | ⟨x, -⟩ := S.eq_empty_or_nonempty
    · exact ⟨by norm_num, isClosed_empty, fun x hx => hx.elim⟩
    · exact FurtherTheorems.DualSurface.isProperSubmanifold_of_isDualSurface
        (hF.isDualSurface hSc hc (x₀ := x) (φ := windingHom F x) fun _ => rfl) hk

/-- A cycle of the boundary is the sum of a chain `z₁` in `R₊(γ)`, a chain `z₂` in `R₋(γ)` and a
chain in the annuli and tori.  Then the boundary of `z₁ - z₂` lies in the annuli and tori. -/
theorem singularChainBoundary_mem_annuli_union_tori {w z₁ z₂ : singularChain M 2}
    (hw : singularChainBoundary M 2 w = 0) (h₁ : z₁ ∈ singularChainsIn M γ.rPlus 2)
    (h₂ : z₂ ∈ singularChainsIn M γ.rMinus 2)
    (hv : w - z₁ - z₂ ∈ singularChainsIn M (γ.annuli ∪ γ.tori) 2) :
    singularChainBoundary M 2 (z₁ - z₂) ∈ singularChainsIn M (γ.annuli ∪ γ.tori) 1 := by
  let d : singularChain M 2 →ₗ[ℤ] singularChain M 1 := singularChainBoundary M 2
  have h3 : d z₁ ∈ singularChainsIn M γ.rPlus 1 :=
    singularChainBoundary_mem_singularChainsIn (n := 2) h₁
  have h4 : d z₂ ∈ singularChainsIn M γ.rMinus 1 :=
    singularChainBoundary_mem_singularChainsIn (n := 2) h₂
  have h5 : d z₁ + d z₂ ∈ singularChainsIn M (γ.annuli ∪ γ.tori) 1 := by
    have h : d (w - z₁ - z₂) ∈ singularChainsIn M (γ.annuli ∪ γ.tori) 1 :=
      singularChainBoundary_mem_singularChainsIn (n := 2) hv
    rw [map_sub, map_sub, show d w = 0 from hw, zero_sub, ← neg_add'] at h
    exact neg_mem_iff.1 h
  have h6 : d z₁ ∈ singularChainsIn M (γ.annuli ∪ γ.tori) 1 :=
    (mem_singularChainsIn_iff _).2 fun s hs => (mem_singularChainsIn_iff _).1 h5 s <| by
      have h0 : d z₂ s = 0 := by_contra fun h => disjoint_left.1 γ.disjoint_rPlus_rMinus
        ((mem_singularChainsIn_iff _).1 h3 s hs (stdSimplex.vertex 0))
        ((mem_singularChainsIn_iff _).1 h4 s (Finsupp.mem_support_iff.2 h) (stdSimplex.vertex 0))
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, h0, add_zero]
      exact Finsupp.mem_support_iff.1 hs
  have h7 : d (z₁ - z₂) = d z₁ + d z₁ - (d z₁ + d z₂) := by
    rw [map_sub, add_sub_add_left_eq_sub]
  exact h7 ▸ sub_mem (add_mem h6 h6) h5

/-- **Surfaces with the class of `R(γ)`.**  A compact orientable surface is a fibre of a map to the
circle that is dual to `R(γ)` exactly when it is properly embedded off `R(γ)` and, for one of its
orientations, has the class of `R(γ)` in `H₂(M, γ; ℤ)`. -/
theorem IsClassOfR.isHomologousToR_iff (hs : γ.IsClassOfR s) (hk : Surface.HasChiMinus S k) :
    γ.IsHomologousToR S ↔
      IsProperSubmanifold 3 2 S ∧ Disjoint S γ.surfaceR ∧ IsClassOfSurface S s := by
  obtain ⟨μ, hμ, z₁, hz₁, z₂, hz₂, hv, rfl⟩ := hs
  have h₁ : z₁ ∈ singularChainsIn M γ.surfaceR 2 := singularChainsIn_mono subset_union_left 2 hz₁
  have h₂ : z₂ ∈ singularChainsIn M γ.surfaceR 2 := singularChainsIn_mono subset_union_right 2 hz₂
  have hμR : singularChainBoundary M 3 μ ∈
      singularChainsIn M (γ.annuli ∪ γ.tori) 2 ⊔ singularChainsIn M γ.surfaceR 2 :=
    Submodule.mem_sup.2 ⟨_, hv, z₁ + z₂, add_mem h₁ h₂, by
      rw [sub_sub, sub_add_cancel]⟩
  rw [isClassOfSurface_iff_exists_isPassage hk hμ hμR, isHomologousToR_iff_exists_isPassage
    (isCompact_iff_compactSpace.2 hk.compactSpace)]
  refine exists_congr fun c => exists_congr fun F => and_congr_right fun _ => and_congr_right
    fun hcR => and_congr_right fun hF => ?_
  have hF1 : ∀ x ∈ γ.surfaceR, F x = 1 := fun x hx => hF.eq_one x fun ⟨q, _, hq⟩ => hcR q (hq ▸ hx)
  rw [← γ.homologousRel_frontCapChain_iff_isDualTurn hμ hz₁ hz₂ hv hF1]
  have hb := singularChainBoundary_mem_annuli_union_tori
    (singularChainBoundary_singularChainBoundary 1 μ) hz₁ hz₂ hv
  have hb' := singularChainBoundary_frontCapChain_mem_of_sup (n := 1)
    (singularCoboundary_factorCochain F) (fun τ hτ => factorCochain_eq_zero F fun t => by
      rw [hF1 _ (hτ t)]
      exact Circle.exp_pi_ne_one.symm) hμR
  exact ⟨fun h => (relChainClass_eq_of_homologousRel (n := 2) hb h).symm, fun h =>
    homologousRel_of_relChainClass_eq (d := 1) hb hb' h.symm⟩

end Sutured.SuturedManifold
