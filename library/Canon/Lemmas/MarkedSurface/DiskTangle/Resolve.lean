/-
Resolving a crossing of a tangle in a disc.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Basic
import Canon.Lemmas.MarkedSurface.StateSum.ResolutionUnion

/-!
# Resolving a crossing of a tangle in a disc

A crossing of a tangle inside a disc is resolved in a planar chart whose domain lies in the
interior of the disc: the two resolutions are again tangles in the disc, they agree with the
tangle outside a compact subset of the interior of the disc, their crossings are the other
crossings of the tangle, and they resolve every curve diagram made of the tangle and of a set
that misses the interior of the disc.

## Main results

* `MarkedSurface.CrossesAt.of_inter_eq`: crossing is a local condition.
* `MarkedSurface.IsDiskTangle.exists_resolution_eq`: the two resolutions of a tangle at a crossing
  inside the disc, with their crossings.
* `MarkedSurface.IsDiskTangle.exists_resolution`: the same, with the count of the crossings.
-/

open Set Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- Two sets cross at `x` when two sets that agree with them on an open neighbourhood of `x` cross
there. -/
theorem CrossesAt.of_inter_eq {K K' A A' U : Set S} {x : S} (h : CrossesAt K A x)
    (hU : IsOpen U) (hx : x ∈ U) (hK : K ∩ U = K' ∩ U) (hA : A ∩ U = A' ∩ U) :
    CrossesAt K' A' x := by
  obtain ⟨e, hxe, hx0, hKe, hAe⟩ := h
  rw [image_inter_source_eq_iff] at hKe hAe
  refine ⟨e.restrOpen U hU, ⟨hxe, hx⟩, hx0, ?_, ?_⟩
  · rw [image_inter_source_eq_iff]
    rintro y ⟨hy, hyU⟩
    have h1 : y ∈ K ↔ y ∈ K' := by
      have h2 := Set.ext_iff.1 hK y
      simpa [hyU] using h2
    exact h1.symm.trans (hKe y hy)
  · rw [image_inter_source_eq_iff]
    rintro y ⟨hy, hyU⟩
    have h1 : y ∈ A ↔ y ∈ A' := by
      have h2 := Set.ext_iff.1 hA y
      simpa [hyU] using h2
    exact h1.symm.trans (hAe y hy)

variable {M B Γ K₀ F : Set S}

/-- Replacing, in a chart inside the interior of the disc, the cross of a tangle by a smoothing
gives a tangle in the disc, if inside the disc the new set agrees with a curve diagram: it agrees
with the tangle outside the compact inverse image of the closed square, and its crossings inside
the disc are those of the tangle other than the centre of the chart. -/
theorem IsDiskTangle.of_smoothing [T2Space S] {N : Set S} {x : S} {ε : ℝ} (hε : ε ≠ 0)
    (h : IsDiskTangle M B Γ K₀ F) (g : OpenPartialHomeomorph S ℂ) (hgB : g.source ⊆ B \ Γ)
    (hxg : x ∈ g.source) (hx0 : g x = 0) (hD : {z : ℂ | |z.re| + |z.im| ≤ 1} ⊆ g.target)
    (hMg : ∀ y ∈ g.source ∩ M, 1 < |(g y).re| + |(g y).im|)
    (hK : g '' (K₀ ∩ g.source) = cross ∩ g.target)
    (hN : g '' (N ∩ g.source) = smoothing ε ∩ g.target)
    (hout : N \ g.source = K₀ \ g.source)
    (hdiag : ∃ K, IsCurveDiagram M K ∧ K ∩ (B \ Γ) = N ∩ (B \ Γ)) :
    N \ g.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1} = K₀ \ g.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1} ∧
      IsDiskTangle M B Γ N F ∧ tangleCrossings M B Γ N = tangleCrossings M B Γ K₀ \ {x} := by
  have hQc : IsClosed (g.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1}) :=
    (isCompact_square.image_of_continuousOn (g.continuousOn_symm.mono hD)).isClosed
  have hQs : g.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1} ⊆ g.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact g.map_target (hD hz)
  have hiff : ∀ y, y ∉ g.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1} → (y ∈ N ↔ y ∈ K₀) :=
    fun y hy => mem_resolution_iff_of_notMem g hK hN hout hy
  have hN' := (image_inter_source_eq_iff g).1 hN
  have hΓQ : ∀ y ∈ Γ, y ∉ g.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1} := fun y hyΓ hyQ =>
    (hgB (hQs hyQ)).2 hyΓ
  have hcl : IsClosed N := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    by_cases hyQ : y ∈ g.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1}
    · have hys : y ∈ g.source := hQs hyQ
      have hopen : IsOpen (g.source ∩ g ⁻¹' (smoothing ε)ᶜ) :=
        g.isOpen_inter_preimage (isClosed_smoothing ε).isOpen_compl
      refine Filter.mem_of_superset
        (hopen.mem_nhds ⟨hys, fun hmem => hy ((hN' y hys).2 hmem)⟩) ?_
      rintro w ⟨hws, hw⟩ hwN
      exact hw ((hN' w hws).1 hwN)
    · have hopen : IsOpen ((g.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1})ᶜ ∩ K₀ᶜ) :=
        hQc.isOpen_compl.inter h.closed.isOpen_compl
      refine Filter.mem_of_superset
        (hopen.mem_nhds ⟨hyQ, fun hyK => hy ((hiff y hyQ).2 hyK)⟩) ?_
      rintro w ⟨hwQ, hwK⟩ hwN
      exact hwK ((hiff w hwQ).1 hwN)
  refine ⟨?_, ⟨h.disk, h.isOpen, hcl, h.finite_corners, ?_, ?_, hdiag⟩, ?_⟩
  · ext y
    exact ⟨fun hy => ⟨(hiff y hy.2).1 hy.1, hy.2⟩, fun hy => ⟨(hiff y hy.2).2 hy.1, hy.2⟩⟩
  · exact h.finite_inter.subset fun y hy => ⟨(hiff y (hΓQ y hy.2)).1 hy.1, hy.2⟩
  · intro y hy hyF
    have hyQ := hΓQ y hy.2
    refine (h.crosses y ⟨(hiff y hyQ).1 hy.1, hy.2⟩ hyF).of_inter_eq hQc.isOpen_compl hyQ ?_ rfl
    ext w
    exact ⟨fun hw => ⟨(hiff w hw.2).2 hw.1, hw.2⟩, fun hw => ⟨(hiff w hw.2).1 hw.1, hw.2⟩⟩
  · ext q
    have hcr := isCrossing_iff_of_smoothing hε g hxg hx0 hD hMg hK hN hout q
    constructor
    · rintro ⟨hqB, hqM, hqc⟩
      obtain ⟨⟨-, -, hqc₀⟩, hqx⟩ :=
        hcr.1 ⟨hqc.mem_of_zero_mem (Or.inl Complex.zero_re), hqM, hqc⟩
      exact ⟨⟨hqB, hqM, hqc₀⟩, hqx⟩
    · rintro ⟨⟨hqB, hqM, hqc₀⟩, hqx⟩
      obtain ⟨-, -, hqc⟩ :=
        hcr.2 ⟨⟨hqc₀.mem_of_zero_mem (Or.inl Complex.zero_re), hqM, hqc₀⟩, hqx⟩
      exact ⟨hqB, hqM, hqc⟩

/-- **Resolving a crossing of a tangle in a disc.**  On a Hausdorff space with a closed set of
marked points, a crossing `x` of a tangle `K₀` inside the disc has two resolutions `K₁`, `K₂`:
tangles in the disc that agree with `K₀` outside a compact subset of the interior of the disc,
whose crossings inside the disc are those of `K₀` other than `x`, and which resolve every curve
diagram `K₀ ∪ A` whose other part `A` misses the interior of the disc. -/
theorem IsDiskTangle.exists_resolution_eq [T2Space S] {x : S} (hM : IsClosed M)
    (h : IsDiskTangle M B Γ K₀ F) (hx : x ∈ tangleCrossings M B Γ K₀) :
    ∃ K₁ K₂ Q : Set S, IsCompact Q ∧ Q ⊆ B \ Γ ∧ K₁ \ Q = K₀ \ Q ∧ K₂ \ Q = K₀ \ Q ∧
      IsDiskTangle M B Γ K₁ F ∧ IsDiskTangle M B Γ K₂ F ∧
      tangleCrossings M B Γ K₁ = tangleCrossings M B Γ K₀ \ {x} ∧
      tangleCrossings M B Γ K₂ = tangleCrossings M B Γ K₀ \ {x} ∧
      ∀ A : Set S, A ∩ (B \ Γ) = ∅ → IsCurveDiagram M (K₀ ∪ A) →
        IsCurveDiagram M (K₁ ∪ A) ∧ IsCurveDiagram M (K₂ ∪ A) ∧
          IsResolution M (K₀ ∪ A) x (K₁ ∪ A) (K₂ ∪ A) := by
  obtain ⟨hxB, hxM, hxc⟩ := hx
  have hcr : IsCrossing M K₀ x := ⟨hxc.mem_of_zero_mem (Or.inl Complex.zero_re), hxM, hxc⟩
  -- a resolution in a chart inside the interior of the disc
  obtain ⟨L₁, L₂, hL⟩ := hcr.exists_resolution hM
  obtain ⟨g, N₁, N₂, hdisj, hxg, hx0, hD, hMg, hK, hN₁, hN₂, hout₁, hout₂⟩ :=
    hL.exists_disjoint h.isOpen.isClosed_compl (not_not.2 hxB)
  have hgB : g.source ⊆ B \ Γ := fun y hy => by_contra fun hyB => disjoint_left.1 hdisj hy hyB
  have hK' := (image_inter_source_eq_iff g).1 hK
  -- the same resolution of a curve diagram that agrees with the tangle inside the disc
  obtain ⟨K, hKd, hKeq⟩ := h.diagram
  have hmem : ∀ y ∈ g.source, (y ∈ K ↔ y ∈ K₀) := fun y hy => by
    have h2 := Set.ext_iff.1 hKeq y
    simpa [hgB hy] using h2
  have hdiag : ∀ {N : Set S} {ε : ℝ}, g '' (N ∩ g.source) = smoothing ε ∩ g.target →
      N \ g.source = K₀ \ g.source →
      g '' ((K \ g.source ∪ N ∩ g.source) ∩ g.source) = smoothing ε ∩ g.target ∧
        (K \ g.source ∪ N ∩ g.source) \ g.source = K \ g.source ∧
        (K \ g.source ∪ N ∩ g.source) ∩ (B \ Γ) = N ∩ (B \ Γ) := by
    intro N ε hN hout
    have hN' := (image_inter_source_eq_iff g).1 hN
    refine ⟨?_, ?_, ?_⟩
    · rw [image_inter_source_eq_iff]
      intro y hy
      rw [← hN' y hy]
      exact ⟨fun hy' => hy'.elim (fun h1 => absurd hy h1.2) fun h1 => h1.1,
        fun hy' => Or.inr ⟨hy', hy⟩⟩
    · ext y
      exact ⟨fun hy => hy.1.elim (fun h1 => h1) fun h1 => absurd h1.2 hy.2,
        fun hy => ⟨Or.inl hy, hy.2⟩⟩
    · ext y
      constructor
      · rintro ⟨hy | hy, hyB⟩
        · have h1 : y ∈ K₀ := by
            have h2 := Set.ext_iff.1 hKeq y
            exact (h2.1 ⟨hy.1, hyB⟩).1
          have h3 : y ∈ N \ g.source := hout ▸ ⟨h1, hy.2⟩
          exact ⟨h3.1, hyB⟩
        · exact ⟨hy.1, hyB⟩
      · rintro ⟨hyN, hyB⟩
        by_cases hys : y ∈ g.source
        · exact ⟨Or.inr ⟨hyN, hys⟩, hyB⟩
        · have h1 : y ∈ K₀ \ g.source := hout ▸ ⟨hyN, hys⟩
          have h2 := Set.ext_iff.1 hKeq y
          exact ⟨Or.inl ⟨(h2.2 ⟨h1.1, hyB⟩).1, hys⟩, hyB⟩
  obtain ⟨hd₁, hd₁', hd₁''⟩ := hdiag hN₁ hout₁
  obtain ⟨hd₂, hd₂', hd₂''⟩ := hdiag hN₂ hout₂
  have hres : IsResolution M K x (K \ g.source ∪ N₁ ∩ g.source) (K \ g.source ∪ N₂ ∩ g.source) :=
    ⟨g, hxg, hx0, hD, hMg,
      (image_inter_source_eq_iff g).2 fun y hy => (hmem y hy).trans (hK' y hy), hd₁, hd₂, hd₁',
      hd₂'⟩
  obtain ⟨hq₁, hT₁, hc₁⟩ := h.of_smoothing one_ne_zero g hgB hxg hx0 hD hMg hK hN₁ hout₁
    ⟨_, hres.isCurveDiagram_left hKd, hd₁''⟩
  obtain ⟨hq₂, hT₂, hc₂⟩ := h.of_smoothing (neg_ne_zero.2 one_ne_zero) g hgB hxg hx0 hD hMg hK
    hN₂ hout₂ ⟨_, hres.isCurveDiagram_right hKd, hd₂''⟩
  refine ⟨N₁, N₂, g.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1},
    isCompact_square.image_of_continuousOn (g.continuousOn_symm.mono hD), ?_, hq₁, hq₂, hT₁, hT₂,
    hc₁, hc₂, fun A hA hAd => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hgB (g.map_target (hD hz))
  · -- the chart does not meet `A`
    have hAg : ∀ y ∈ g.source, y ∉ A := fun y hy hyA =>
      (Set.ext_iff.1 hA y).1 ⟨hyA, hgB hy⟩
    have hunion : ∀ {X : Set S} {Y : Set ℂ}, g '' (X ∩ g.source) = Y ∩ g.target →
        g '' ((X ∪ A) ∩ g.source) = Y ∩ g.target := by
      intro X Y hX
      rw [image_inter_source_eq_iff] at hX ⊢
      intro y hy
      rw [← hX y hy]
      exact ⟨fun hyu => hyu.resolve_right (hAg y hy), Or.inl⟩
    have hresA : IsResolution M (K₀ ∪ A) x (N₁ ∪ A) (N₂ ∪ A) :=
      ⟨g, hxg, hx0, hD, hMg, hunion hK, hunion hN₁, hunion hN₂,
        by rw [union_sdiff_distrib, union_sdiff_distrib, hout₁],
        by rw [union_sdiff_distrib, union_sdiff_distrib, hout₂]⟩
    exact ⟨hresA.isCurveDiagram_left hAd, hresA.isCurveDiagram_right hAd, hresA⟩

/-- **Resolving a crossing of a tangle in a disc**, with the count of the crossings.  On a
Hausdorff space with a closed set of marked points, a crossing of a tangle inside the disc has two
resolutions, tangles with fewer crossings that agree with `K₀` outside a compact subset of the
interior of the disc; they resolve every curve diagram `K₀ ∪ A` whose other part `A` misses the
interior of the disc. -/
theorem IsDiskTangle.exists_resolution [T2Space S] {x : S} (hM : IsClosed M)
    (h : IsDiskTangle M B Γ K₀ F) (hx : x ∈ tangleCrossings M B Γ K₀) :
    ∃ K₁ K₂ Q : Set S, IsCompact Q ∧ Q ⊆ B \ Γ ∧ K₁ \ Q = K₀ \ Q ∧ K₂ \ Q = K₀ \ Q ∧
      IsDiskTangle M B Γ K₁ F ∧ IsDiskTangle M B Γ K₂ F ∧
      (tangleCrossings M B Γ K₁).ncard < (tangleCrossings M B Γ K₀).ncard ∧
      (tangleCrossings M B Γ K₂).ncard < (tangleCrossings M B Γ K₀).ncard ∧
      ∀ A : Set S, A ∩ (B \ Γ) = ∅ → IsCurveDiagram M (K₀ ∪ A) →
        IsCurveDiagram M (K₁ ∪ A) ∧ IsCurveDiagram M (K₂ ∪ A) ∧
          IsResolution M (K₀ ∪ A) x (K₁ ∪ A) (K₂ ∪ A) := by
  obtain ⟨K₁, K₂, Q, hQ, hQB, h₁, h₂, hT₁, hT₂, hc₁, hc₂, hA⟩ := h.exists_resolution_eq hM hx
  have hfin := h.finite_tangleCrossings
  refine ⟨K₁, K₂, Q, hQ, hQB, h₁, h₂, hT₁, hT₂, ?_, ?_, hA⟩
  · rw [hc₁]
    exact ncard_sdiff_singleton_lt_of_mem hx hfin
  · rw [hc₂]
    exact ncard_sdiff_singleton_lt_of_mem hx hfin

end MarkedSurface
