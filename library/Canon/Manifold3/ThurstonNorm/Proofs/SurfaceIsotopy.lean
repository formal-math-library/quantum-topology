/-
A homeomorphism of a compact surface with boundary is isotopic to a diffeomorphism.
-/
import Canon.Lemmas.Manifold.SurfaceCollar
import Canon.Lemmas.Topology.CollarIsotopy
import Canon.Lemmas.Topology.Isotopy
import Canon.Manifold3.ThurstonNorm.Proofs.Smoothing.CurveIsotopy
import Canon.Manifold3.ThurstonNorm.Proofs.Smoothing.InteriorBand
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph

/-!
# Homeomorphisms of surfaces with boundary are isotopic to diffeomorphisms

A homeomorphism of a compact smooth surface with boundary, orientable or not, is made a product in
a collar by an isotopy, its restriction to the boundary curves is moved to a diffeomorphism along
the collar, and the interior is smoothed by a motion fixed near the boundary.

Route: no triangulation and no mapping class theory is used.

## Main result

* `Manifold.exists_diffeomorph_isotopicB`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Manifold

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace 2) W] [IsManifold (𝓡∂ 2) ∞ W]

/-- **A homeomorphism of a compact surface with boundary is isotopic to a diffeomorphism.** -/
theorem exists_diffeomorph_isotopicB (b : W ≃ₜ W) :
    ∃ Φ : W ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ W, b.IsotopicB Φ.toHomeomorph := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary W) :=
    BoundaryChart.boundaryChartedSpace 2 W
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary W) := BoundaryChart.isManifold_boundary 2 W
  have : CompactSpace ((𝓡∂ 2).boundary W) := compactSpace_boundary
  obtain ⟨c, hcl, hcinj, hc0, -, -⟩ := exists_collar_boundary (F := W)
  have hc : IsOpenEmbedding c :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap hcl.contMDiff.continuous hcinj hcl.isOpenMap
  have hmem : ∀ x, x ∈ (𝓡∂ 2).boundary W ↔ b x ∈ (𝓡∂ 2).boundary W := fun x => by
    rw [← Canon.manifoldBoundary_eq_boundary,
      Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding b.isOpenEmbedding]
  let bC : (𝓡∂ 2).boundary W ≃ₜ (𝓡∂ 2).boundary W := b.subtype hmem
  obtain ⟨F, hFb, hF0, hF1⟩ := exists_isotopy_collarPush hc hc b bC.toEquiv
    fun x => by rw [hc0, hc0]; rfl
  obtain ⟨G, hGb, hG0, hG1⟩ := Manifold.exists_isotopy_diffeomorph_curve bC
  obtain ⟨S, ⟨S', hS', hS0, hS1, -⟩, hSc⟩ := Manifold3.exists_isotopicToId_collarShift hc
    (H := fun s z => G (s, bC.symm z))
    (G.continuous.comp (continuous_fst.prodMk (bC.symm.continuous.comp continuous_snd)))
    (fun s => (hGb s).comp bC.symm.bijective) fun z => by rw [hG0, bC.apply_symm_apply]
  let b₁ : W ≃ₜ W := (show Continuous (Equiv.ofBijective _
    (S.bijective.comp (hFb 1))) from
      S.continuous.comp (F.continuous.comp (Continuous.prodMk_right 1))).homeoOfEquivCompactToT2
  let O : Set W := c '' {p | Manifold.halfLineCoord p.1 < 1}
  have hO : IsOpen O := hc.isOpenMap _
    (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const)
  have hbO : (𝓡∂ 2).boundary W ⊆ O := fun x hx =>
    ⟨(halfLineMk 0, ⟨x, hx⟩), by simp, hc0 _⟩
  have hreg : ∀ x ∈ O, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ b₁ x := by
    rintro _ ⟨⟨r, z⟩, hr, rfl⟩
    have hB : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞
        (c ∘ Prod.map id fun w => G (1, w)) (r, z) :=
      (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph r).prodMap
        (hG1 z)).comp (K := 𝓡∂ 2) (P := W) (hcl _)
    refine (hcl (r, z)).of_comp_right (hB.congr_of_eventuallyEq ?_)
    filter_upwards [(isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
      continuous_const).mem_nhds hr] with q hq
    show S (F (1, c (q.1, q.2))) = c (q.1, G (1, q.2))
    rw [hF1 _ _ (le_of_lt hq), hSc _ _ (le_of_lt hq)]
    exact congrArg (fun w => c (q.1, G (1, w))) (bC.symm_apply_apply q.2)
  -- the interior
  have hA : IsClosed ((𝓡∂ 2).boundary W) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := W) (n := ∞) (by simp)
  obtain ⟨O₁, hO₁, hbO₁, hO₁O⟩ := normal_exists_closure_subset hA hO hbO
  obtain ⟨O₂, hO₂, hbO₂, hO₂O₁⟩ := normal_exists_closure_subset hA hO₁ hbO₁
  have hint : ∀ x, x ∉ (𝓡∂ 2).boundary W → (𝓡∂ 2).IsInteriorPoint x := fun x hx =>
    ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x).resolve_right hx
  have hint' : ∀ x, x ∉ (𝓡∂ 2).boundary W → b₁ x ∉ (𝓡∂ 2).boundary W :=
      fun x hx => by
    rwa [← Canon.manifoldBoundary_eq_boundary,
      Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding b₁.isOpenEmbedding,
      Canon.manifoldBoundary_eq_boundary]
  obtain ⟨T, hT, hTb, hT0, -, hTd⟩ := Canon.exists_motion_localDiffeomorphAt (J := 𝓡∂ 2) b₁
    (K := closure O₁) (C := O₁ᶜ) (U := (closure O₂)ᶜ) isClosed_closure
    (fun x hx => hreg x (hO₁O hx)) hO₁.isClosed_compl.isCompact
    (fun x hx => by
      obtain ⟨Φ, hΦ⟩ := Canon.exists_planeDiffeomorph (hint x fun h => hx (hbO₁ h))
      let e := Φ.toOpenPartialHomeomorph.restr (closure O₂)ᶜ
      refine ⟨{ toPartialEquiv := e.toPartialEquiv
                open_source := e.open_source
                open_target := e.open_target
                contMDiffOn_toFun := Φ.contMDiffOn.mono inter_subset_left
                contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono inter_subset_left },
        ⟨hΦ, ?_⟩, fun y hy => interior_subset hy.2⟩
      rw [isClosed_closure.isOpen_compl.interior_eq]
      exact fun h => hx (hO₂O₁ h))
    (fun x hx => Canon.exists_planeDiffeomorph (hint _ (hint' x fun h => hx (hbO₁ h))))
  have hd : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (b₁ ∘ T 1) := fun x => hTd x (by
    by_cases h : x ∈ O₁
    exacts [.inl (subset_closure h), .inr h])
  refine ⟨hd.diffeomorphOfBijective (b₁.bijective.comp (hTb 1)), ?_⟩
  refine (?_ : b.IsotopicB b₁).trans ?_
  · refine Homeomorph.IsotopicB.trans (g := (show Continuous (Equiv.ofBijective _ (hFb 1)) from
      F.continuous.comp (Continuous.prodMk_right 1)).homeoOfEquivCompactToT2)
      ⟨{ toContinuousMap := F, map_zero_left := hF0, map_one_left := fun _ => rfl,
         prop' := fun s => isHomeomorph_iff_continuous_bijective.2
           ⟨F.continuous.comp (Continuous.prodMk_right s), hFb s⟩ }⟩
      ⟨{ toFun := fun q => (S' (q.1, F (1, q.2))).2
         continuous_toFun := by fun_prop
         map_zero_left := fun x => by rw [hS0]; rfl
         map_one_left := fun x => by rw [hS1]; rfl
         prop' := fun s => isHomeomorph_iff_continuous_bijective.2 ⟨by fun_prop,
           (show Bijective fun y => (S' (s, y)).2 from
            ⟨fun y y' h => (Prod.ext_iff.1 (S'.injective
              (Prod.ext ((hS' (s, y)).trans (hS' (s, y')).symm) h))).2, fun y => by
              obtain ⟨⟨s', y'⟩, hy⟩ := S'.surjective (s, y)
              obtain rfl : s' = s := (hS' _).symm.trans (congrArg Prod.fst hy)
              exact ⟨y', congrArg Prod.snd hy⟩⟩).comp (hFb 1)⟩ }⟩
  · exact ⟨{ toFun := fun q => b₁ (T q.1 q.2)
             continuous_toFun := b₁.continuous.comp hT
             map_zero_left := fun x => by rw [hT0]; rfl
             map_one_left := fun x => rfl
             prop' := fun s => isHomeomorph_iff_continuous_bijective.2
               ⟨b₁.continuous.comp (hT.comp (Continuous.prodMk_right s)),
                b₁.bijective.comp (hTb s)⟩ }⟩

end Manifold
