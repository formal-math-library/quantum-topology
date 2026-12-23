/-
Two resolutions of a curve diagram at different crossings commute.
-/
import Canon.Lemmas.MarkedSurface.Crossings
import Canon.Lemmas.MarkedSurface.StateSum.ResolutionUnion

/-!
# Resolutions at two crossings commute

Let `p ≠ q` be two crossings of a curve diagram `K` on a Hausdorff space with a set `M` of marked
points, resolved in charts `e` at `p` and `e'` at `q`.  The crossing `q` does not lie in
the domain of `e`, where `p` is the only crossing, so `K` can be resolved at `q` in a chart `g`
whose domain misses the closed square of `e`.  The chart `e`, restricted to the complement of the
closed square of `g`, still resolves `K` at `p`.  The two closed squares are disjoint, and
replacing the cross in both by smoothings gives four diagrams, which are the resolutions at `q`
of the two resolutions at `p` and the resolutions at `p` of the two resolutions at `q`.

## Main results

* `MarkedSurface.mem_resolution_iff`: the points of a resolution, inside and outside the closed
  square of its chart.
* `MarkedSurface.isResolution_of_forall_mem_iff`: a set that agrees with `K` in a chart in which
  `K` is resolved is resolved in the same chart.
* `MarkedSurface.IsResolution.exists_commute`: resolutions at two different crossings commute,
  once the second is carried out in a small chart.
-/

open Set Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- Outside the closed square `|re z| + |im z| ≤ 1` a smoothing of the cross is the cross. -/
theorem mem_smoothing_iff_mem_cross {ε : ℝ} {z : ℂ} (hz : 1 < |z.re| + |z.im|) :
    z ∈ smoothing ε ↔ z ∈ cross := by
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd h hz.ne'
  · exact fun h => Or.inl ⟨hz.le, h⟩

/-- The points of a resolution.  Let `K` be the cross in a chart `e` whose target contains the
closed square `|re z| + |im z| ≤ 1`, and let `N` be a smoothing of the cross in `e` that agrees
with `K` outside the chart.  A point of the inverse image of the closed square lies on `N`
exactly if the chart sends it to the smoothing, and any other point exactly if it lies on
`K`. -/
theorem mem_resolution_iff {K N : Set S} {ε : ℝ} (e : OpenPartialHomeomorph S ℂ)
    (hD : {z : ℂ | |z.re| + |z.im| ≤ 1} ⊆ e.target)
    (hK : e '' (K ∩ e.source) = cross ∩ e.target)
    (hN : e '' (N ∩ e.source) = smoothing ε ∩ e.target)
    (hout : N \ e.source = K \ e.source) (x : S) :
    x ∈ N ↔ (x ∈ e.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1} ∧ e x ∈ smoothing ε) ∨
      (x ∉ e.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1} ∧ x ∈ K) := by
  by_cases hx : x ∈ e.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1}
  · have hxs : x ∈ e.source := by
      obtain ⟨z, hz, rfl⟩ := hx
      exact e.map_target (hD hz)
    rw [(image_inter_source_eq_iff e).1 hN x hxs]
    exact ⟨fun h => Or.inl ⟨hx, h⟩, fun h => h.elim (fun h => h.2) fun h => absurd hx h.1⟩
  · rw [mem_resolution_iff_of_notMem e hK hN hout hx]
    exact ⟨fun h => Or.inr ⟨hx, h⟩, fun h => h.elim (fun h => absurd h.1 hx) fun h => h.2⟩

/-- **Resolving a set that agrees with `K` in the chart.**  Let `K` be resolved at `q` in a chart
`b`: the chart sends `q` to the origin, its target contains the closed square, no marked point
lies over the closed square and `K` is the cross in the chart.  If a set `X` has the same points
as `K` in the domain of `b`, then the sets `N₁`, `N₂` obtained from `X` by putting the two
smoothings of the cross in place of `X` over the closed square are the two resolutions of `X` at
`q`. -/
theorem isResolution_of_forall_mem_iff {M K X N₁ N₂ : Set S} {q : S}
    (b : OpenPartialHomeomorph S ℂ) (hq : q ∈ b.source) (hq0 : b q = 0)
    (hD : {z : ℂ | |z.re| + |z.im| ≤ 1} ⊆ b.target)
    (hM : ∀ x ∈ b.source ∩ M, 1 < |(b x).re| + |(b x).im|)
    (hK : b '' (K ∩ b.source) = cross ∩ b.target) (hX : ∀ x ∈ b.source, (x ∈ X ↔ x ∈ K))
    (hN₁ : ∀ x, x ∈ N₁ ↔ (x ∈ b.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1} ∧ b x ∈ smoothing 1) ∨
      (x ∉ b.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1} ∧ x ∈ X))
    (hN₂ : ∀ x, x ∈ N₂ ↔ (x ∈ b.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1} ∧ b x ∈ smoothing (-1)) ∨
      (x ∉ b.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1} ∧ x ∈ X)) :
    IsResolution M X q N₁ N₂ := by
  have hKb := (image_inter_source_eq_iff b).1 hK
  have hBs : ∀ x, x ∈ b.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1} → x ∈ b.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact b.map_target (hD hz)
  -- in the chart, off the closed square, a smoothing is the cross
  have hoff : ∀ (ε : ℝ) (x : S), x ∈ b.source → x ∉ b.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1} →
      (b x ∈ smoothing ε ↔ x ∈ X) := fun ε x hx hxB => by
    have hgt : 1 < |(b x).re| + |(b x).im| := by
      by_contra hle
      exact hxB ⟨b x, not_lt.1 hle, b.left_inv hx⟩
    rw [mem_smoothing_iff_mem_cross hgt, hX x hx, hKb x hx]
  have hin : ∀ (ε : ℝ) (N : Set S),
      (∀ x, x ∈ N ↔ (x ∈ b.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1} ∧ b x ∈ smoothing ε) ∨
        (x ∉ b.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1} ∧ x ∈ X)) →
      b '' (N ∩ b.source) = smoothing ε ∩ b.target ∧ N \ b.source = X \ b.source := by
    intro ε N hN
    constructor
    · rw [image_inter_source_eq_iff]
      intro x hx
      rw [hN x]
      by_cases hxB : x ∈ b.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1}
      · exact ⟨fun h => h.elim (fun h => h.2) fun h => absurd hxB h.1, fun h => Or.inl ⟨hxB, h⟩⟩
      · rw [hoff ε x hx hxB]
        exact ⟨fun h => h.elim (fun h => absurd h.1 hxB) fun h => h.2, fun h => Or.inr ⟨hxB, h⟩⟩
    · ext x
      constructor
      · rintro ⟨hxN, hxs⟩
        rcases (hN x).1 hxN with h | h
        · exact absurd (hBs x h.1) hxs
        · exact ⟨h.2, hxs⟩
      · rintro ⟨hxX, hxs⟩
        exact ⟨(hN x).2 (Or.inr ⟨fun h => hxs (hBs x h), hxX⟩), hxs⟩
  refine ⟨b, hq, hq0, hD, hM, ?_, (hin 1 N₁ hN₁).1, (hin (-1) N₂ hN₂).1, (hin 1 N₁ hN₁).2,
    (hin (-1) N₂ hN₂).2⟩
  rw [image_inter_source_eq_iff]
  exact fun x hx => (hX x hx).trans (hKb x hx)

/-- **Resolutions at two crossings commute.**  Let `K` be a curve diagram on a Hausdorff space
with a set `M` of marked points, resolved at two different crossings `p` and `q`, with
resolutions `K₁`, `K₂` at `p`.  Then `K` has resolutions `L₁`, `L₂` at `q`, in a chart so small
that the two pairs commute: there are four curve diagrams `K₁₁`, `K₁₂`, `K₂₁`, `K₂₂`, the
resolutions at `q` of `K₁` and of `K₂`, which are also the resolutions at `p` of `L₁` and of
`L₂`. -/
theorem IsResolution.exists_commute [T2Space S] {M K K₁ K₂ K₁' K₂' : Set S} {p q : S}
    (hK : IsCurveDiagram M K) (hpq : p ≠ q) (h : IsResolution M K p K₁ K₂)
    (h' : IsResolution M K q K₁' K₂') :
    ∃ L₁ L₂ K₁₁ K₁₂ K₂₁ K₂₂ : Set S, IsResolution M K q L₁ L₂ ∧
      IsResolution M K₁ q K₁₁ K₁₂ ∧ IsResolution M K₂ q K₂₁ K₂₂ ∧
      IsResolution M L₁ p K₁₁ K₂₁ ∧ IsResolution M L₂ p K₁₂ K₂₂ ∧
      IsCurveDiagram M L₁ ∧ IsCurveDiagram M L₂ ∧ IsCurveDiagram M K₁₁ ∧
      IsCurveDiagram M K₁₂ ∧ IsCurveDiagram M K₂₁ ∧ IsCurveDiagram M K₂₂ := by
  have hK₁d := h.isCurveDiagram_left hK
  have hK₂d := h.isCurveDiagram_right hK
  obtain ⟨e, hp, hp0, hD, hMe, hKe, hK₁e, hK₂e, ho₁, ho₂⟩ := h
  -- the closed square of the chart at `p`
  set F : Set S := e.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1} with hF
  have hFc : IsClosed F :=
    (isCompact_square.image_of_continuousOn (e.continuousOn_symm.mono hD)).isClosed
  have hFs : F ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hD hz)
  -- the crossing `q` is not in the chart at `p`, where `p` is the only crossing
  have hqe : q ∉ e.source := by
    intro hq
    obtain ⟨e', hq', hq0', -, -, hKe', -⟩ := h'
    have hqK : q ∈ K := by
      rw [(image_inter_source_eq_iff e').1 hKe' q hq', hq0']
      exact Or.inl Complex.zero_re
    have hne : e q ≠ 0 := fun h0 => hpq (e.injOn hp hq (hp0.trans h0.symm))
    exact (planarAt_line_of_cross e hKe hq hqK hne).not_cross ⟨e', hq', hq0', hKe'⟩
  -- a chart at `q` off the closed square at `p`
  obtain ⟨g, L₁, L₂, hgF, hq, hq0, hDg, hMg, hKg, hL₁g, hL₂g, hoL₁, hoL₂⟩ :=
    h'.exists_disjoint hFc fun hqF => hqe (hFs hqF)
  set G : Set S := g.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1} with hG
  have hGc : IsClosed G :=
    (isCompact_square.image_of_continuousOn (g.continuousOn_symm.mono hDg)).isClosed
  have hGs : G ⊆ g.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact g.map_target (hDg hz)
  have hFG : ∀ x, x ∈ F → x ∉ G := fun x hxF hxG => disjoint_left.1 hgF (hGs hxG) hxF
  -- the points of the four resolutions
  have cK₁ := mem_resolution_iff e hD hKe hK₁e ho₁
  have cK₂ := mem_resolution_iff e hD hKe hK₂e ho₂
  have cL₁ := mem_resolution_iff g hDg hKg hL₁g hoL₁
  have cL₂ := mem_resolution_iff g hDg hKg hL₂g hoL₂
  have hL : IsResolution M K q L₁ L₂ := ⟨g, hq, hq0, hDg, hMg, hKg, hL₁g, hL₂g, hoL₁, hoL₂⟩
  -- the chart at `p`, restricted off the closed square at `q`
  have hKe' := (image_inter_source_eq_iff e).1 hKe
  have hpe₂ : p ∈ (e.restrOpen Gᶜ hGc.isOpen_compl).source :=
    ⟨hp, hFG p ⟨0, by simp, by rw [← hp0, e.left_inv hp]⟩⟩
  have hDe₂ : {z : ℂ | |z.re| + |z.im| ≤ 1} ⊆ (e.restrOpen Gᶜ hGc.isOpen_compl).target :=
    fun z hz => ⟨hD hz, hFG _ ⟨z, hz, rfl⟩⟩
  have hMe₂ : ∀ x ∈ (e.restrOpen Gᶜ hGc.isOpen_compl).source ∩ M,
      1 < |((e.restrOpen Gᶜ hGc.isOpen_compl) x).re| +
        |((e.restrOpen Gᶜ hGc.isOpen_compl) x).im| := fun x hx => hMe x ⟨hx.1.1, hx.2⟩
  have hKe₂ : (e.restrOpen Gᶜ hGc.isOpen_compl) ''
      (K ∩ (e.restrOpen Gᶜ hGc.isOpen_compl).source) =
      cross ∩ (e.restrOpen Gᶜ hGc.isOpen_compl).target := by
    rw [image_inter_source_eq_iff]
    exact fun x hx => hKe' x hx.1
  -- the resolutions at `q` of the two resolutions at `p`
  have h₁ : IsResolution M K₁ q {x | (x ∈ G ∧ g x ∈ smoothing 1) ∨ (x ∉ G ∧ x ∈ K₁)}
      {x | (x ∈ G ∧ g x ∈ smoothing (-1)) ∨ (x ∉ G ∧ x ∈ K₁)} := by
    refine isResolution_of_forall_mem_iff g hq hq0 hDg hMg hKg (fun x hx => ?_)
      (fun x => Iff.rfl) fun x => Iff.rfl
    have hxF : x ∉ F := fun hxF => disjoint_left.1 hgF hx hxF
    rw [cK₁ x]
    exact ⟨fun h => h.elim (fun h => absurd h.1 hxF) fun h => h.2, fun h => Or.inr ⟨hxF, h⟩⟩
  have h₂ : IsResolution M K₂ q {x | (x ∈ G ∧ g x ∈ smoothing 1) ∨ (x ∉ G ∧ x ∈ K₂)}
      {x | (x ∈ G ∧ g x ∈ smoothing (-1)) ∨ (x ∉ G ∧ x ∈ K₂)} := by
    refine isResolution_of_forall_mem_iff g hq hq0 hDg hMg hKg (fun x hx => ?_)
      (fun x => Iff.rfl) fun x => Iff.rfl
    have hxF : x ∉ F := fun hxF => disjoint_left.1 hgF hx hxF
    rw [cK₂ x]
    exact ⟨fun h => h.elim (fun h => absurd h.1 hxF) fun h => h.2, fun h => Or.inr ⟨hxF, h⟩⟩
  -- they are the resolutions at `p` of the two resolutions at `q`
  have h₃ : IsResolution M L₁ p {x | (x ∈ G ∧ g x ∈ smoothing 1) ∨ (x ∉ G ∧ x ∈ K₁)}
      {x | (x ∈ G ∧ g x ∈ smoothing 1) ∨ (x ∉ G ∧ x ∈ K₂)} := by
    refine isResolution_of_forall_mem_iff (e.restrOpen Gᶜ hGc.isOpen_compl) hpe₂ hp0 hDe₂ hMe₂
      hKe₂ (fun x hx => ?_) (fun x => ?_) fun x => ?_
    · have hxG : x ∉ G := hx.2
      rw [cL₁ x]
      exact ⟨fun h => h.elim (fun h => absurd h.1 hxG) fun h => h.2, fun h => Or.inr ⟨hxG, h⟩⟩
    · have := hFG x
      change (x ∈ G ∧ g x ∈ smoothing 1) ∨ (x ∉ G ∧ x ∈ K₁) ↔
        (x ∈ F ∧ e x ∈ smoothing 1) ∨ (x ∉ F ∧ x ∈ L₁)
      rw [cK₁ x, cL₁ x]
      tauto
    · have := hFG x
      change (x ∈ G ∧ g x ∈ smoothing 1) ∨ (x ∉ G ∧ x ∈ K₂) ↔
        (x ∈ F ∧ e x ∈ smoothing (-1)) ∨ (x ∉ F ∧ x ∈ L₁)
      rw [cK₂ x, cL₁ x]
      tauto
  have h₄ : IsResolution M L₂ p {x | (x ∈ G ∧ g x ∈ smoothing (-1)) ∨ (x ∉ G ∧ x ∈ K₁)}
      {x | (x ∈ G ∧ g x ∈ smoothing (-1)) ∨ (x ∉ G ∧ x ∈ K₂)} := by
    refine isResolution_of_forall_mem_iff (e.restrOpen Gᶜ hGc.isOpen_compl) hpe₂ hp0 hDe₂ hMe₂
      hKe₂ (fun x hx => ?_) (fun x => ?_) fun x => ?_
    · have hxG : x ∉ G := hx.2
      rw [cL₂ x]
      exact ⟨fun h => h.elim (fun h => absurd h.1 hxG) fun h => h.2, fun h => Or.inr ⟨hxG, h⟩⟩
    · have := hFG x
      change (x ∈ G ∧ g x ∈ smoothing (-1)) ∨ (x ∉ G ∧ x ∈ K₁) ↔
        (x ∈ F ∧ e x ∈ smoothing 1) ∨ (x ∉ F ∧ x ∈ L₂)
      rw [cK₁ x, cL₂ x]
      tauto
    · have := hFG x
      change (x ∈ G ∧ g x ∈ smoothing (-1)) ∨ (x ∉ G ∧ x ∈ K₂) ↔
        (x ∈ F ∧ e x ∈ smoothing (-1)) ∨ (x ∉ F ∧ x ∈ L₂)
      rw [cK₂ x, cL₂ x]
      tauto
  exact ⟨L₁, L₂, _, _, _, _, hL, h₁, h₂, h₃, h₄, hL.isCurveDiagram_left hK,
    hL.isCurveDiagram_right hK, h₁.isCurveDiagram_left hK₁d, h₁.isCurveDiagram_right hK₁d,
    h₂.isCurveDiagram_left hK₂d, h₂.isCurveDiagram_right hK₂d⟩

end MarkedSurface
