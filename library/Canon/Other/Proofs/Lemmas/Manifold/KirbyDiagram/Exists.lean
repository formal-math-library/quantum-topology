import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Closing
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Diagram
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.LowLevel
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.LevelSlice
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.LowerPresentation
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.MiddleBand
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.MiddleFeet
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.MiddleField
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.MorseConjunct
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.SaddleBoxes
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.UpperLevel

/-!
# Closed connected four-manifolds have Kirby diagrams

The dotted ball of a handle order at its lower level, the handles at its saddles of index two in
general position and a wedge of circles at its maximum are a Kirby diagram; reversed, the order
shows that surgery on the diagram gives what surgery on a zero-framed unlink gives.

## Main results

* `Canon.IsHandleOrder.exists_boxes`: boxes in general position at the saddles of index two;
* `Canon.exists_isKirbyDiagram`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon

open FlowHandle

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [CompactSpace M]

/-- When the descending orbits of the saddles of index two pass the lower level off a closed set,
there are disjoint boxes at these saddles whose sides pass it there too and are met once by each
orbit; their cocores come from the saddles and make up, with the points coming from the zeros of
index at most one, the complement of the high orbits. -/
theorem IsHandleOrder.exists_boxes {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)}
    {φ : ℝ → M → M} {a b : ℝ} (h : IsHandleOrder f X φ a b) (o : ManifoldOrientation (𝓡 4) M)
    {A : Set M} (hA : IsClosed A) (hdesc : ∀ p, IsLinearZero X p 2 → DescendsOff f φ a A p) :
    ∃ (n : ℕ) (c : Fin n → ℂ × ℂ → M),
      (∀ i, IsFlowBox φ (c i)) ∧
      (Pairwise fun i j => Disjoint (c i '' boxDomain) (c j '' boxDomain)) ∧
      (∀ p, IsLinearZero X p 2 ↔ ∃ i, c i 0 = p) ∧
      (∀ i, ContinuousOn (c i) {p | ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 2}) ∧
      (∀ i u w, ‖u‖ = 1 → ‖w‖ ≤ 2 → ∃ t, f (φ t (c i (u, w))) = a ∧ φ t (c i (u, w)) ∉ A) ∧
      (∀ i j, ∀ p ∈ closedSide, ∀ p' ∈ closedSide, ∀ t, φ t (c i p) = c j p' → i = j ∧ p = p') ∧
      (∀ i (y : ℂ), ‖y‖ < 2 → ∀ t,
        φ t (c i (0, y)) ∉ {x | ∃ q k, k ≤ 1 ∧ IsLinearZero X q k ∧
          Tendsto (fun t => φ t x) atBot (𝓝 q)}) ∧
      {x | ∃ q k, k ≤ 1 ∧ IsLinearZero X q k ∧ Tendsto (fun t => φ t x) atBot (𝓝 q)} ∪
        {x | ∃ i y, boxExtend φ (c i) (0, y) = x} = (highOrbits X φ)ᶜ := by
  have hfc := h.isMorse.1
  obtain ⟨n, S, lo, hi, B, hS, -⟩ := h.exists_saddleBand o fun p x hp hne hl =>
    let ⟨t, ht, _⟩ := hdesc p hp x hne hl; ⟨t, ht⟩
  have hcover : ∀ p, IsLinearZero X p 2 → ∃ i, (S i).point = p := fun p hp =>
    B.exists_eq_point p (h.isCriticalPoint_iff.2 ⟨2, hp⟩)
      ⟨B.lo_lt.le.trans (h.index_middle p hp).1.le, (h.index_middle p hp).2.le.trans B.lt_hi.le⟩
  obtain ⟨ε₀, hε₀, hr₀, hboxes⟩ :=
    exists_forall_isFlowBox h.isGradientLike h.isFlow S B.injective_point
  obtain ⟨β₀, hβ₀, hsides⟩ := exists_forall_box_side h.isGradientLike h.isFlow hfc
    (fun p hp => h.ne_low hp) S hA (fun i => hdesc _ (hS i)) hε₀ hr₀
  obtain ⟨β₁, hβ₁, honce⟩ := exists_forall_box_side_injective h.isGradientLike h.isFlow hfc
    (fun p hp => h.ne_low hp) S B.injective_point
    (fun i x hx hl => let ⟨t, ht, _⟩ := hdesc _ (hS i) x hx hl; ⟨t, ht⟩) hε₀ hr₀
  set β := min ε₀ (min β₀ β₁)
  have hβ : 0 < β := lt_min hε₀ (lt_min hβ₀ hβ₁)
  have hr : ∀ i, 2 * ε₀ ≤ (S i).radius ∧ 2 * β ≤ (S i).radius := fun i =>
    ⟨hr₀ i, by linarith [hr₀ i, min_le_left ε₀ (min β₀ β₁)]⟩
  obtain ⟨hc, hdisj⟩ := hboxes ε₀ β hε₀ hβ le_rfl (min_le_left _ _)
  refine ⟨n, fun i => (S i).box ε₀ β, hc, hdisj, fun p => ⟨fun hp => ?_, ?_⟩, fun i => ?_,
    hsides β hβ ((min_le_right _ _).trans (min_le_left _ _)), fun i j p hp p' hp' => ?_,
    fun i y hy t => ?_, h.lowOrbits_union_cocores S hcover hε₀ hβ hr⟩
  · obtain ⟨i, rfl⟩ := hcover p hp
    exact ⟨i, (S i).box_zero ε₀ β⟩
  · rintro ⟨i, rfl⟩
    simpa only [(S i).box_zero] using hS i
  · exact (S i).contMDiffOn_embed.continuousOn.comp (by fun_prop) fun p hp =>
      (S i).equiv_mem_target ((S i).norm_scale_le_radius hε₀.le hβ.le (hr i).1 (hr i).2
        (hp.1.trans one_le_two) hp.2)
  · exact honce β hβ ((min_le_right _ _).trans (min_le_right _ _)) i j p p'
      (mem_sphere_zero_iff_norm.1 hp.1) (mem_closedBall_zero_iff.1 hp.2)
      (mem_sphere_zero_iff_norm.1 hp'.1) (mem_closedBall_zero_iff.1 hp'.2)
  · -- the cocores come from the saddles
    rintro ⟨q, k, hk, hq, hlim⟩
    have hm : ((0 : ℂ), y) ∈ boxOrbits := by simp [boxOrbits]
    have hd : ((0 : ℂ), y) ∈ boxDomain := ⟨by simp, hy⟩
    have hp : Tendsto (fun u => φ u ((S i).box ε₀ β (0, y))) atBot (𝓝 (S i).point) :=
      ((S i).range_boxExtend_box h.isGradientLike h.isFlow hε₀ hβ (hr i).1 (hr i).2).le
        ⟨y, (hc i).boxExtend_of_mem h.isFlow hm hd⟩
    obtain rfl := tendsto_nhds_unique ((h.isFlow.tendsto_atBot_iff_flow t).1 hlim) hp
    have := hq.unique (hS i)
    omega

/-- A closed connected oriented four-manifold has a Kirby diagram. -/
theorem exists_isKirbyDiagram [ConnectedSpace M] (o : ManifoldOrientation (𝓡 4) M) :
    ∃ (F : SpatialFramedLink) (S : Finset (Fin F.numComponents)), F.IsKirbyDiagram S o := by
  obtain ⟨f, X₀, φ₀, a, b, h₀⟩ := exists_isHandleOrder M
  obtain ⟨U, Δ, τ, A, hUcard, hA, hAc, -, hall⟩ := h₀.exists_dottedLevel o
  obtain ⟨X, φ, h, heq, hdesc⟩ := h₀.exists_descendsOff hA hAc
  obtain ⟨Ψ, κ, s, hD, hreach, hlevel, hcross⟩ := hall X φ h heq
  obtain ⟨n, c, hc, hdisj, hc2, hcc, hsides, honce, hcocore, hunion⟩ := h.exists_boxes o hA hdesc
  have hside : ∀ i u w, ‖u‖ = 1 → ‖w‖ ≤ 2 → ∃ t y, toSphereThree y ∉ U.toLink.sphereImage ∧
      φ t (c i (u, w)) = κ (toSphereThree y) := fun i u w hu hw => by
    obtain ⟨t, ht, htA⟩ := hsides i u w hu hw
    obtain ⟨t', y, hy, he⟩ := hcross _ ht htA
    exact ⟨t' + t, y, hy, by rw [h.isFlow.map_add, he]⟩
  obtain ⟨Ψ', κ', foot, hD', hT, hpole, horb⟩ :=
    hD.exists_flowTubes h.isFlow hc hdisj hside hcc honce hcocore
  have hcore : ∀ i t j y, ‖y‖ < 2 → ∀ a, φ a (c j (0, y)) ≠ s i (t, 0) := fun i t j y hy a e =>
    hcocore j y hy a (e ▸ hD.core_mem i t)
  -- the handlebody
  obtain ⟨F, T, τ', Δ', ψ, σ, s', hF0, hTcard, ⟨e, he, hψ⟩, ⟨g, hg, hσ⟩, hE, hfill, hsub, hsurg,
      horbF⟩ :=
    hT.exists_handlebody h.isFlow hD'.framing hD'.discs hD'.tubeFramings hD'.flowBall
      hD'.positive hD'.surgery hpole hcore
  rw [hD'.image_union, hunion] at hfill
  obtain ⟨H, hfix, hE', hΓ, hfill'⟩ := h.exists_circleWedge_compl hE hfill
  have hindex : {q | IsLinearZero X₀ q 1} = {q | IsLinearZero X q 1} :=
    Set.ext fun q => h₀.hasMorseIndex_iff.symm.trans h.hasMorseIndex_iff
  have hclose := h.isClosingFunction hfix hfill hD'.flowBall hsub he hψ hc hc2 hg hσ
    (by rw [hTcard, hUcard, hindex])
  -- the upper level is the surgery on the diagram, and on a zero-framed unlink
  obtain ⟨hreachF, hlevelF⟩ := h.surgeryOrbits_high hc (fun j => (hc2 _).2 ⟨j, rfl⟩)
    (fun p hp => (hc2 p).1 hp)
    (fun p x hp hne hl => let ⟨t, ht, _⟩ := hdesc p hp x hne hl; ⟨t, ht⟩)
    (horb.symm ▸ hreach) (horb.symm ▸ hlevel) horbF
  obtain ⟨N, ι, hι, hιe, hιr⟩ := h.exists_levelSlices o b (mem_insert_of_mem _ rfl)
  obtain ⟨ψN, σN, hglue, -, -⟩ := hsurg.exists_isSurgeryGluing h.isMorse.1 h.isGradientLike h.isFlow
    hreachF hlevelF hD'.flowBall hsub hD'.positive hι hιe hιr
  refine ⟨F, T, hF0, h.exists_closing (fun o f X φ a b hh N κ hκ he hr =>
    hh.exists_unlink_presentation hκ he hr) hι hιe hιr ?_, τ', Δ', _, _, _, hE', hΓ, hfill',
    f, b, hclose⟩
  exact ⟨F, (SpatialFramedLink.isIsotopic_refl F).isIsotopicUnoriented, τ', ψN, σN, hE.tubes,
    hglue⟩

end Canon

end
