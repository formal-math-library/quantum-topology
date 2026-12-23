/-
Star charts under isomorphisms of stratified manifolds.
-/
import Canon.Lemmas.TQFT.Defect.FoldingChain

/-!
# Star charts under isomorphisms

* `transfer_chart`, `HasCoordinates.transfer`: charts and coordinates pass along an open
  embedding that is an isomorphism near each point.
* `IsStarChart.transfer`: so do star charts.
* `isAdmissible_of_starCharts`: star charts through every point give admissibility.
-/

open Set Filter Topology TopologicalSpace SignedModel

noncomputable section

universe u

namespace OrientedStratified.Stratification

section Transfer

variable {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [Nonempty X] {T : Stratification C n X} {S : Stratification C n Y} {f : X → Y}
  (hf : IsOpenEmbedding f) (hiso : ∀ x, T.IsOrientedIsoAt S f x)

/-- The chart `e` moved along the open embedding `f`. -/
def moveChart (hf : IsOpenEmbedding f) (e : OpenPartialHomeomorph X (SignedModel (C n))) :
    OpenPartialHomeomorph Y (SignedModel (C n)) :=
  (hf.toOpenPartialHomeomorph f).symm.trans e

theorem mem_moveChart_source {e : OpenPartialHomeomorph X (SignedModel (C n))} {y : Y} :
    y ∈ (moveChart hf e).source ↔ ∃ x ∈ e.source, f x = y := by
  constructor
  · rintro ⟨hy, hy'⟩
    refine ⟨_, hy', ?_⟩
    exact (hf.toOpenPartialHomeomorph f).right_inv hy
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, trivial, rfl⟩, ?_⟩
    show (hf.toOpenPartialHomeomorph f).symm (f x) ∈ e.source
    rwa [hf.toOpenPartialHomeomorph_left_inv]

theorem moveChart_apply (e : OpenPartialHomeomorph X (SignedModel (C n))) (x : X) :
    moveChart hf e (f x) = e x :=
  congrArg e (hf.toOpenPartialHomeomorph_left_inv f)

include hiso in
theorem transfer_chart {e : OpenPartialHomeomorph X (SignedModel (C n))}
    (he : e ∈ T.orientation.charts) : moveChart hf e ∈ S.orientation.charts := by
  refine S.orientation.mem_of_compatible _ fun d hd =>
    (degreeGroupoid (C n)).mem_of_eventuallyEq fun q hq => ?_
  obtain ⟨hq1, hq2⟩ := hq
  have hq1' : q ∈ e.target := hq1.1
  have hval : ∀ q' ∈ e.target, (moveChart hf e).symm q' = f (e.symm q') := fun q' _ => rfl
  obtain ⟨c, hc, c', hc', hxc, hm, heq⟩ := (hiso (e.symm q)).1
  have hsrc : f (e.symm q) ∈ d.source := by
    rw [← hval q hq1']
    exact hq2
  have hback : ∀ z ∈ c.source, c'.symm (c z) = f z := fun z hz => by
    rw [← heq hz]
    exact c'.left_inv (hm hz)
  refine ⟨(e.symm.trans c).trans (c'.symm.trans d),
    (degreeGroupoid (C n)).trans (T.orientation.compatible e he c hc)
      (S.orientation.compatible c' hc' d hd), ⟨⟨hq1', hxc⟩, ?_, ?_⟩, ?_⟩
  · show c (e.symm q) ∈ c'.target
    rw [← heq hxc]
    exact c'.map_source (hm hxc)
  · show c'.symm (c (e.symm q)) ∈ d.source
    rwa [hback _ hxc]
  · filter_upwards [e.open_target.mem_nhds hq1',
      (e.continuousAt_symm hq1').preimage_mem_nhds (c.open_source.mem_nhds hxc)] with q' h1 h2
    show d ((moveChart hf e).symm q') = d (c'.symm (c (e.symm q')))
    rw [hval q' h1, hback _ h2]

include hiso in
omit [Nonempty X] in
theorem transfer_stratum_iff (x : X) (j : ℕ) : f x ∈ S.stratum j ↔ x ∈ T.stratum j :=
  Stratification.mem_stratum_iff (hiso x).2.1.self_of_nhds j

include hiso in
theorem HasCoordinates.transfer {j : ℕ} {σ : ℤˣ} {q : X → Fin j → ℝ} {x : X}
    (h : T.HasCoordinates j σ q x) :
    S.HasCoordinates j σ (fun y => q ((hf.toOpenPartialHomeomorph f).symm y)) (f x) := by
  obtain ⟨hx, c₀, hc₀, hxc₀, hq⟩ := h
  obtain ⟨φ, hφ, c, hc, c', hc', hxc, hm, heq⟩ := (hiso x).2.2 j hx
  have hφx : (φ ⟨x, hx⟩ : Y) = f x := hφ.self_of_nhds
  refine ⟨(transfer_stratum_iff hiso x j).2 hx, c'.trans (c.symm.trans c₀),
    (S.strataAtlas j).trans_mem hc' ((T.strataAtlas j).compatible c hc c₀ hc₀), ?_, ?_⟩
  · rw [show (⟨f x, (transfer_stratum_iff hiso x j).2 hx⟩ : S.stratum j) = φ ⟨x, hx⟩ from
      Subtype.ext hφx.symm]
    refine ⟨hm hxc, ?_, ?_⟩
    · show c' (φ ⟨x, hx⟩) ∈ c.target
      rw [show c' (φ ⟨x, hx⟩) = c ⟨x, hx⟩ from heq hxc]
      exact c.map_source hxc
    · show c.symm (c' (φ ⟨x, hx⟩)) ∈ c₀.source
      rw [show c' (φ ⟨x, hx⟩) = c ⟨x, hx⟩ from heq hxc, c.left_inv hxc]
      exact hxc₀
  · obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1
      (hφ.and (hq.and (c.open_source.mem_nhds hxc)))
    obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 hUo
    have hxV : x ∈ V := by
      have : (⟨x, hx⟩ : T.stratum j) ∈ Subtype.val ⁻¹' V := hVU ▸ hxU
      exact this
    have hW : ∀ᶠ y in 𝓝 (f x), y ∈ range f ∧ (hf.toOpenPartialHomeomorph f).symm y ∈ V := by
      filter_upwards [hf.isOpen_range.mem_nhds (mem_range_self x),
        ((hf.isOpenMap _ hV).mem_nhds (mem_image_of_mem f hxV))] with y hy hy'
      obtain ⟨z, hz, rfl⟩ := hy'
      exact ⟨hy, by rwa [hf.toOpenPartialHomeomorph_left_inv]⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually hW] with y hy
    obtain ⟨⟨z, hz⟩, hzV⟩ := hy
    rw [← hz, hf.toOpenPartialHomeomorph_left_inv] at hzV
    have hzT : z ∈ T.stratum j := (transfer_stratum_iff hiso z j).1 (hz ▸ y.2)
    obtain ⟨h1, h2, h3⟩ := hU ⟨z, hzT⟩ (show (⟨z, hzT⟩ : T.stratum j) ∈ U from hVU ▸ hzV)
    have hy' : y = φ ⟨z, hzT⟩ := Subtype.ext (hz.symm.trans h1.symm)
    show (c₀ (c.symm (c' y))).1 = σ ∧
      ((c₀ (c.symm (c' y))).2 : Fin j → ℝ) = q ((hf.toOpenPartialHomeomorph f).symm y)
    rw [hy', show c' (φ ⟨z, hzT⟩) = c ⟨z, hzT⟩ from heq h3, c.left_inv h3,
      show ((hf.toOpenPartialHomeomorph f).symm (φ ⟨z, hzT⟩ : Y)) = z by
        rw [h1, hf.toOpenPartialHomeomorph_left_inv]]
    exact h2

end Transfer

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {T : Stratification halfSpace 3 X} {S : Stratification halfSpace 3 Y} {f : X → Y}
  {e : OpenPartialHomeomorph X (SignedModel (halfSpace 3))} {x : X} {p : ℕ}
  {ε : Fin p → ℤˣ} {η : ℤˣ}

theorem IsStarChart.transfer [Nonempty X] (hf : IsOpenEmbedding f)
    (hiso : ∀ x, T.IsOrientedIsoAt S f x) (h : T.IsStarChart ε η x e) :
    S.IsStarChart ε η (f x) (moveChart hf e) := by
  have hco : ∀ z, coords (moveChart hf e) (f z) = coords e z := fun z => by
    rw [coords, coords, moveChart_apply]
  have hfun : ∀ {j} (g : (Fin 3 → ℝ) → Fin j → ℝ),
      (fun y => g (coords e ((hf.toOpenPartialHomeomorph f).symm y))) =
        fun y => g (coords (moveChart hf e) y) := fun g => rfl
  refine ⟨⟨transfer_chart hf hiso h.positive.1,
    (mem_moveChart_source hf).2 ⟨x, h.mem_source, rfl⟩, ?_⟩, by rw [hco]; exact h.mem_axis,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := (mem_moveChart_source hf).1 hy
    rw [moveChart_apply]
    exact h.positive.2.2 z hz
  all_goals intro y hy
  all_goals obtain ⟨z, hz, rfl⟩ := (mem_moveChart_source hf).1 hy
  · rw [transfer_stratum_iff hiso, hco]
    exact h.line_iff z hz
  · rw [transfer_stratum_iff hiso, hco]
    exact h.sheet_iff z hz
  · rw [transfer_stratum_iff hiso, hco]
    exact h.bulk_iff z hz
  · intro hy1
    exact (h.line_coords z hz ((transfer_stratum_iff hiso z 1).1 hy1)).transfer hf hiso
  · intro α hα
    rw [hco] at hα
    exact (h.sheet_coords z hz α hα).transfer hf hiso
  · intro hy3
    exact (h.bulk_coords z hz ((transfer_stratum_iff hiso z 3).1 hy3)).transfer hf hiso

/-- A stratification without points covered by star charts is admissible. -/
theorem isAdmissible_of_starCharts (h0 : T.stratum 0 = ∅)
    (h : ∀ y, ∃ (x : X) (p : ℕ) (ε : Fin p → ℤˣ) (η : ℤˣ), ∃ e,
      T.IsStarChart ε η x e ∧ y ∈ e.source) : T.IsAdmissible where
  stratum_zero := h0
  exists_wallChart y hy := by
    obtain ⟨x, p, ε, η, e, he, hye⟩ := h y
    obtain ⟨hp, m, hm⟩ := (he.sheet_iff_page hye).1 hy
    exact ⟨_, (he.exists_wallChart hp m hye hm).imp fun _ he' => he'.1⟩
  exists_starChart y hy := by
    obtain ⟨x, p, ε, η, e, he, hye⟩ := h y
    exact ⟨p, ε, η, e, he.move hye hy⟩
  bulk_oriented y hy := by
    obtain ⟨x, p, ε, η, e, he, hye⟩ := h y
    exact ⟨e, ⟨he.positive.1, hye, he.positive.2.2⟩, he.bulk_coords y hye hy⟩

end OrientedStratified.Stratification
