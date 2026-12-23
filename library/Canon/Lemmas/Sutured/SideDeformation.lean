/-
Neighbourhoods of the two sides of a sutured manifold and the push off the boundary.
-/
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Sutured.SideSurface
import Mathlib.Topology.UnitInterval

/-!
# A neighbourhood of a side deforms onto it

In the boundary of a sutured manifold a side together with the open half of each collar next to
it deforms onto the side along the collars, and a collar of the boundary carries this into the
manifold.  The same collar pushes the whole manifold off its boundary.

## Main results

* `Sutured.SuturedManifold.IsSide.exists_deformation`: an open set about the side, moved in the
  manifold onto the side with the side fixed.
* `Sutured.exists_push_off_boundary`: a homotopy of the identity into the interior.
-/

open scoped Manifold ContDiff Topology
open Set Topology Filter Manifold

noncomputable section

namespace Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]

variable (M) in
/-- The manifold can be pushed off its boundary: the points of positive time are interior. -/
theorem exists_push_off_boundary :
    ∃ K : C(M × unitInterval, M), (∀ x, K (x, 0) = x) ∧
      (∀ x, ∀ t : unitInterval, 0 < (t : ℝ) → K (x, t) ∈ (𝓡∂ 3).interior M) := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M) :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 M
  obtain ⟨c, -, hco, hc0, hcint⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := M)
  change EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M at c
  have : CompactSpace ((𝓡∂ 3).boundary M) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)).isCompact
  classical
  let push : EuclideanHalfSpace 1 → unitInterval → EuclideanHalfSpace 1 := fun u s =>
    halfLineMk (halfLineCoord u + (s : ℝ) * max (1 - halfLineCoord u) 0)
  have hpush : Continuous fun p : EuclideanHalfSpace 1 × unitInterval => push p.1 p.2 := by
    have := continuous_halfLineCoord
    exact continuous_halfLineMk.comp (by fun_prop)
  let K : M × unitInterval → M := fun p => if h : ∃ q, c q = p.1 then c (push h.choose.1 p.2, h.choose.2)
    else p.1
  have hK : ∀ q s, K (c q, s) = c (push q.1 s, q.2) := fun q s => by
    have h : ∃ q', c q' = c q := ⟨q, rfl⟩
    simp only [K, dif_pos h, hco.injective h.choose_spec]
  have hK' : ∀ x s, x ∉ range c → K (x, s) = x := fun x s hx => dif_neg hx
  let C : Set M := c '' ((halfLineMk '' Icc 0 1) ×ˢ univ)
  have hC : IsClosed C := (((isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ).image
    hco.continuous).isClosed
  have hfix : ∀ x ∉ C, ∀ s, K (x, s) = x := by
    intro x hx s
    by_cases hr : x ∈ range c
    · obtain ⟨q, rfl⟩ := hr
      have hq : 1 < halfLineCoord q.1 := not_le.1 fun h => hx ⟨q, ⟨⟨halfLineCoord q.1,
        ⟨halfLineCoord_nonneg _, h⟩, halfLineMk_coord _⟩, mem_univ _⟩, rfl⟩
      rw [hK]
      simp [push, max_eq_right (by linarith : 1 - halfLineCoord q.1 ≤ 0)]
    · exact hK' x s hr
  have hKc : Continuous K := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hr : p.1 ∈ range c
    · obtain ⟨q, hq⟩ := hr
      have he : IsOpenEmbedding (Prod.map c (id : unitInterval → unitInterval)) := hco.prodMap .id
      rw [show p = Prod.map c id (q, p.2) from Prod.ext hq.symm rfl, ← he.continuousAt_iff,
        show K ∘ Prod.map c id = fun r : (EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M) × unitInterval =>
          c (push r.1.1 r.2, r.1.2) from funext fun r => hK r.1 r.2]
      exact (hco.continuous.comp ((hpush.comp
        (continuous_fst.fst.prodMk continuous_snd)).prodMk continuous_fst.snd)).continuousAt
    · have hx : p.1 ∉ C := fun h => hr (image_subset_range _ _ h)
      exact continuousAt_fst.congr (((hC.isOpen_compl.preimage continuous_fst).mem_nhds hx |>
        eventually_of_mem) fun r hr => (hfix r.1 hr r.2).symm)
  refine ⟨⟨K, hKc⟩, fun x => ?_, fun x t ht => ?_⟩
  · by_cases hr : x ∈ range c
    · obtain ⟨q, rfl⟩ := hr
      simp [hK, push]
    · exact hK' x 0 hr
  · by_cases hr : x ∈ range c
    · obtain ⟨q, rfl⟩ := hr
      show K (c q, t) ∈ _
      rw [hK]
      refine hcint _ _ ?_
      rw [halfLineCoord_mk]
      refine lt_max_of_lt_left ?_
      rcases le_or_gt 1 (halfLineCoord q.1) with h | h
      · rw [max_eq_right (by linarith)]; linarith
      · rw [max_eq_left (by linarith)]
        have := mul_pos ht (sub_pos.2 h)
        linarith [halfLineCoord_nonneg q.1]
    · show K (x, t) ∈ _
      rw [hK' x t hr]
      refine ((𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun hb => hr ?_
      exact ⟨(halfLineMk 0, ⟨x, hb⟩), hc0 ⟨x, hb⟩⟩

namespace SuturedManifold

variable {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o} {σ : ℝ} {P : Set M}

/-- An open set about a side moves in the manifold onto the side, the side staying fixed. -/
theorem IsSide.exists_deformation (hP : γ.IsSide σ P) :
    ∃ (N : Set M) (H : C(N × unitInterval, M)), IsOpen N ∧ P ⊆ N ∧ (∀ x, H (x, 0) = x) ∧
      (∀ x, H (x, 1) ∈ P) ∧ ∀ x : N, (x : M) ∈ P → ∀ t, H (x, t) = x := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M) :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 M
  obtain ⟨c, -, hco, hc0, -⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := M)
  change EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M at c
  classical
  let G := fun q : (Fin γ.numAnnuli × Circle) × ℝ =>
    (⟨γ.collar q.1.1 (q.1.2, q.2), γ.collar_subset _ (mem_range_self _)⟩ : (𝓡∂ 3).boundary M)
  have hG : IsOpenEmbedding G := γ.isOpenEmbedding_collars
  let P' : Set ((𝓡∂ 3).boundary M) := Subtype.val ⁻¹' P
  have hGP : ∀ q, G q ∈ P' ↔ 1 ≤ σ * q.2 := fun q => hP.mem_iff _ _
  let O : Set ((Fin γ.numAnnuli × Circle) × ℝ) := {q | 0 < σ * q.2}
  let N' : Set ((𝓡∂ 3).boundary M) := P' ∪ G '' O
  have hint : ∀ y ∈ P', y ∉ range G → P' ∈ 𝓝 y := fun y hy hn => by
    refine preimage_coe_mem_nhds_subtype.2 (hP.mem_nhds_boundary y hy fun ha => hn ?_)
    obtain ⟨i, z, he⟩ := hP.exists_eq_collar_of_mem_annuli hy ha
    exact ⟨((i, z), σ), Subtype.ext he.symm⟩
  have hO : IsOpen (G '' O) := hG.isOpenMap _ (isOpen_lt continuous_const (by fun_prop))
  have hN' : IsOpen N' := isOpen_iff_mem_nhds.2 fun y hy => by
    by_cases hr : y ∈ range G
    · obtain ⟨q, rfl⟩ := hr
      refine mem_of_superset (hO.mem_nhds ⟨q, ?_, rfl⟩) subset_union_right
      rcases hy with hy | ⟨q', hq', he⟩
      · exact zero_lt_one.trans_le ((hGP q).1 hy)
      · exact hG.injective he ▸ hq'
    · exact mem_of_superset (hint y (hy.resolve_right fun h => hr (image_subset_range _ _ h)) hr)
        subset_union_left
  let slide : ℝ → unitInterval → ℝ := fun t s => σ * (σ * t + (s : ℝ) * max (1 - σ * t) 0)
  have hσ := hP.sq_eq_one
  have hslide : ∀ t s, σ * slide t s = σ * t + (s : ℝ) * max (1 - σ * t) 0 := fun t s => by
    simp only [slide, ← mul_assoc, hσ, one_mul]
  have hslide1 : ∀ t s, 1 ≤ σ * t → slide t s = t := fun t s h => by
    simp only [slide, max_eq_right (by linarith : 1 - σ * t ≤ 0), mul_zero, add_zero,
      ← mul_assoc, hσ, one_mul]
  let F : (𝓡∂ 3).boundary M × unitInterval → (𝓡∂ 3).boundary M := fun p =>
    if h : ∃ q, G q = p.1 then G (h.choose.1, slide h.choose.2 p.2) else p.1
  have hF : ∀ q s, F (G q, s) = G (q.1, slide q.2 s) := fun q s => by
    have h : ∃ q', G q' = G q := ⟨q, rfl⟩
    simp only [F, dif_pos h, hG.injective h.choose_spec]
  have hF' : ∀ y s, y ∈ P' → F (y, s) = y := by
    intro y s hy
    by_cases hr : y ∈ range G
    · obtain ⟨q, rfl⟩ := hr
      rw [hF, hslide1 _ _ ((hGP q).1 hy)]
    · exact dif_neg hr
  have hFc : ContinuousOn F (N' ×ˢ univ) := by
    refine fun p hp => ContinuousAt.continuousWithinAt ?_
    by_cases hr : p.1 ∈ range G
    · obtain ⟨q, hq⟩ := hr
      have he : IsOpenEmbedding (Prod.map G (id : unitInterval → unitInterval)) := hG.prodMap .id
      rw [show p = Prod.map G id (q, p.2) from Prod.ext hq.symm rfl, ← he.continuousAt_iff,
        show F ∘ Prod.map G id = fun r : ((Fin γ.numAnnuli × Circle) × ℝ) × unitInterval =>
          G (r.1.1, slide r.1.2 r.2) from funext fun r => hF r.1 r.2]
      exact (hG.continuous.comp (continuous_fst.fst.prodMk (by fun_prop))).continuousAt
    · have hp1 : p.1 ∈ P' := hp.1.resolve_right fun h => hr (image_subset_range _ _ h)
      exact continuousAt_fst.congr ((eventually_of_mem
        (continuous_fst.continuousAt.preimage_mem_nhds (hint _ hp1 hr))
        fun r hr' => (hF' r.1 r.2 hr').symm))
  let e : ↥(univ ×ˢ N' : Set (EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M)) ≃ₜ
      ↥(c '' (univ ×ˢ N')) := hco.isEmbedding.homeomorphImage _
  have he : ∀ x, c (e.symm x : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M) = (x : M) := fun x =>
    congrArg Subtype.val (e.apply_symm_apply x)
  refine ⟨c '' (univ ×ˢ N'), ⟨fun p => c (halfLineMk ((1 - (p.2 : ℝ)) *
      halfLineCoord (e.symm p.1).1.1), F ((e.symm p.1).1.2, p.2)), ?_⟩,
    hco.isOpenMap _ (isOpen_univ.prod hN'),
    fun x hx => ⟨(halfLineMk 0, ⟨x, hP.subset_boundary hx⟩), ⟨mem_univ _, .inl hx⟩, hc0 _⟩,
    fun x => ?_, fun x => ?_, fun x hx t => ?_⟩
  · have h1 : Continuous fun p : ↥(c '' (univ ×ˢ N')) × unitInterval => ((e.symm p.1).1.2, p.2) := by fun_prop
    have h2 := hFc.comp_continuous h1 fun p => ⟨(e.symm p.1).2.2, mem_univ _⟩
    have := continuous_halfLineCoord
    exact hco.continuous.comp ((continuous_halfLineMk.comp (by fun_prop)).prodMk h2)
  · rw [← he x]
    show c (halfLineMk ((1 - ((0 : unitInterval) : ℝ)) * _), F (_, 0)) = _
    rw [Set.Icc.coe_zero, sub_zero, one_mul, halfLineMk_coord]
    refine congrArg c (Prod.ext rfl ?_)
    by_cases hr : ((e.symm x).1.2) ∈ range G
    · obtain ⟨q, hq⟩ := hr
      show F (_, 0) = _
      rw [← hq, hF]
      simp [slide, ← mul_assoc, hσ]
    · exact dif_neg hr
  · show c (halfLineMk ((1 - ((1 : unitInterval) : ℝ)) * _), F (_, 1)) ∈ P
    rw [Set.Icc.coe_one, sub_self, zero_mul, hc0]
    rcases (e.symm x).2.2 with h | ⟨q, hq, heq⟩
    · rw [hF' _ _ h]; exact h
    · show F ((e.symm x).1.2, 1) ∈ P'
      rw [← heq, hF, hGP, hslide]
      rcases le_or_gt 1 (σ * q.2) with h | h
      · rw [max_eq_right (by linarith)]; simpa using h
      · rw [max_eq_left (by linarith)]; simp
  · have hxe : e.symm x = ⟨(halfLineMk 0, ⟨x, hP.subset_boundary hx⟩), mem_univ _, .inl hx⟩ :=
      e.injective ((e.apply_symm_apply x).trans (Subtype.ext
        (hc0 ⟨x, hP.subset_boundary hx⟩).symm))
    show c (halfLineMk ((1 - (t : ℝ)) * _), F (_, t)) = x
    rw [hxe, hF' _ _ hx]
    simp [hc0]

end SuturedManifold

end Sutured

end
