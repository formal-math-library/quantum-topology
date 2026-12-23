/-
Bordered pieces of a surface do not fit into a disc, an annulus or a punctured disc.
-/
import Canon.Lemmas.Jordan.CurveTheorem
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Cell data

A space is cut along circles into *cells* and *pieces*: a cell is a compact connected set, each
of its circles has a piece on the other side, and a piece either contains a special point or
leads to another circle.  If every cell that lies in a planar region has at least three circles of
that kind, then no cell lies in a planar region with at most one hole, and no such circle lies
in a disc free of special points.  The proof is the Jordan curve theorem and a descent.

## Main results

* `StableMappingClass.Moduli.CellData.not_isGood`: the descent.
* `StableMappingClass.Moduli.CellData.not_cell_subset`: cells are not planar.
* `StableMappingClass.Moduli.CellData.rim_subset_disc`: circles in discs bound pieces there.
-/

open Set Function Metric Topology

noncomputable section

namespace StableMappingClass.Moduli

/-- A space cut along circles into cells and pieces, the latter holding the special points. -/
structure CellData (D : Type*) [TopologicalSpace D] (special : Set D) (κ σ : Type*) where
  /-- The cells. -/
  cell : κ → Set D
  /-- The cell at a circle. -/
  owner : σ → κ
  /-- The circles. -/
  rim : σ → Circle → D
  /-- The piece beyond a circle. -/
  piece : σ → Set D
  /-- The circles beyond which there is a special point or a further cell. -/
  real : Set σ
  /-- A cell is compact. -/
  isCompact_cell : ∀ c, IsCompact (cell c)
  /-- A cell is preconnected. -/
  isPreconnected_cell : ∀ c, IsPreconnected (cell c)
  /-- Cells are disjoint. -/
  disjoint_cell : Pairwise (Disjoint on cell)
  /-- A circle is continuous. -/
  continuous_rim : ∀ s, Continuous (rim s)
  /-- A circle is simple. -/
  injective_rim : ∀ s, Injective (rim s)
  /-- A circle lies on its cell. -/
  rim_subset : ∀ s, range (rim s) ⊆ cell (owner s)
  /-- Circles are disjoint. -/
  disjoint_rim : Pairwise (Disjoint on fun s => range (rim s))
  /-- A circle does not disconnect its cell. -/
  isPreconnected_sdiff : ∀ s, IsPreconnected (cell (owner s) \ range (rim s))
  /-- A piece is preconnected. -/
  isPreconnected_piece : ∀ s, IsPreconnected (piece s)
  /-- Pieces avoid cells. -/
  disjoint_piece : ∀ s c, Disjoint (piece s) (cell c)
  /-- Cell and piece are the two sides of a circle. -/
  mem_nhds : ∀ s, ∀ x ∈ range (rim s), cell (owner s) ∪ piece s ∈ 𝓝 x
  /-- A real piece has a special point or leads to another circle. -/
  step : ∀ s ∈ real, (piece s ∩ special).Nonempty ∨
    ∃ t, t ≠ s ∧ range (rim t) ⊆ closure (piece s)

namespace CellData

variable {D : Type*} [TopologicalSpace D] {special : Set D} {κ σ : Type*}
  (d : CellData D special κ σ) (φ : OpenPartialHomeomorph D ℂ)

/-- The image in the plane of a circle. -/
def curve (s : σ) : Set ℂ :=
  φ '' range (d.rim s)

/-- The part of the source over the inside of a circle. -/
def inner (s : σ) : Set D :=
  φ.source ∩ φ ⁻¹' Jordan.inside (d.curve φ s)

/-- The circle `s` bounds, in the plane, a disc of the target free of special points and of its
own cell. -/
def IsGood (s : σ) : Prop :=
  range (d.rim s) ⊆ φ.source ∧ Jordan.inside (d.curve φ s) ⊆ φ.target ∧
    Disjoint (d.inner φ s) (d.cell (d.owner s) ∪ special)

variable {d φ}

/-- The image of a circle of the source is a Jordan curve. -/
theorem exists_jordan {s : σ} (hs : range (d.rim s) ⊆ φ.source) :
    ∃ γ : Circle → ℂ, Continuous γ ∧ Injective γ ∧ range γ = d.curve φ s :=
  ⟨φ ∘ d.rim s,
    φ.continuousOn.comp_continuous (d.continuous_rim s) fun x => hs (mem_range_self x),
    fun _ _ h => d.injective_rim s
      (φ.injOn (hs (mem_range_self _)) (hs (mem_range_self _)) h),
    range_comp _ _⟩

/-- The image of a circle is compact. -/
theorem isCompact_curve {s : σ} (hs : range (d.rim s) ⊆ φ.source) :
    IsCompact (d.curve φ s) :=
  (isCompact_range (d.continuous_rim s)).image_of_continuousOn (φ.continuousOn.mono hs)

/-- Each side of the curve has the curve in its closure. -/
theorem closure_sides {s : σ} (hs : range (d.rim s) ⊆ φ.source) :
    closure (Jordan.inside (d.curve φ s)) = Jordan.inside (d.curve φ s) ∪ d.curve φ s ∧
      closure (Jordan.outside (d.curve φ s)) = Jordan.outside (d.curve φ s) ∪ d.curve φ s := by
  obtain ⟨γ, hγ, hinj, e⟩ := exists_jordan hs
  rw [← e]
  exact ⟨by rw [closure_eq_self_union_frontier, Jordan.frontier_inside_range hγ hinj],
    by rw [closure_eq_self_union_frontier, Jordan.frontier_outside_range hγ hinj]⟩

/-- A preconnected set off the curve lies on one side of it. -/
theorem subset_side {s : σ} (hs : range (d.rim s) ⊆ φ.source) {A : Set ℂ}
    (hA : IsPreconnected A) (hd : Disjoint A (d.curve φ s)) :
    A ⊆ Jordan.inside (d.curve φ s) ∨ A ⊆ Jordan.outside (d.curve φ s) := by
  have hK := isCompact_curve hs
  refine hA.subset_or_subset (Jordan.isOpen_inside hK.isClosed)
    (Jordan.isOpen_outside hK.isClosed) (Jordan.disjoint_inside_outside _) ?_
  rw [Jordan.inside_union_outside]
  exact hd.subset_compl_right

/-- An unbounded preconnected set off the curve lies outside it. -/
theorem subset_outside {s : σ} (hs : range (d.rim s) ⊆ φ.source) {A : Set ℂ}
    (hA : IsPreconnected A) (hu : ¬ Bornology.IsBounded A) (hd : Disjoint A (d.curve φ s)) :
    A ⊆ Jordan.outside (d.curve φ s) :=
  (subset_side hs hA hd).resolve_left fun h =>
    hu ((Jordan.isBounded_inside (isCompact_curve hs)).subset h)

/-- The image of a cell less one of its circles avoids the circle. -/
theorem disjoint_image_sdiff {s : σ} (hs : d.cell (d.owner s) ⊆ φ.source) :
    Disjoint (φ '' (d.cell (d.owner s) \ range (d.rim s))) (d.curve φ s) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  exact hx.2 (φ.injOn (hs (d.rim_subset s hy)) (hs hx.1) hyx ▸ hy)

/-- Another circle of a cell lies in the cell less the first. -/
theorem curve_subset_image_sdiff {s t : σ} (hne : s ≠ t) (he : d.owner t = d.owner s) :
    d.curve φ t ⊆ φ '' (d.cell (d.owner s) \ range (d.rim s)) := by
  refine image_mono fun x hx => ⟨he ▸ d.rim_subset t hx, fun hxs => ?_⟩
  exact disjoint_left.1 (d.disjoint_rim hne) hxs hx

/-- The cell of `s` lies outside the curve of `s`. -/
def IsInward (d : CellData D special κ σ) (φ : OpenPartialHomeomorph D ℂ) (s : σ) : Prop :=
  φ '' (d.cell (d.owner s) \ range (d.rim s)) ⊆ Jordan.outside (d.curve φ s)

/-- All circles but at most one of a planar cell have the cell outside them. -/
theorem eq_of_not_isInward {c : κ} (hc : d.cell c ⊆ φ.source) {s t : σ} (hsc : d.owner s = c)
    (htc : d.owner t = c) (hs : ¬ d.IsInward φ s) (ht : ¬ d.IsInward φ t) : s = t := by
  by_contra hne
  have key : ∀ {u : σ}, d.owner u = c → ¬ d.IsInward φ u →
      φ '' (d.cell (d.owner u) \ range (d.rim u)) ⊆ Jordan.inside (d.curve φ u) := by
    intro u hu hu'
    refine (subset_side ((d.rim_subset u).trans (hu ▸ hc)) ?_
      (disjoint_image_sdiff (hu ▸ hc))).resolve_right hu'
    exact (d.isPreconnected_sdiff u).image _
      (φ.continuousOn.mono (sdiff_subset.trans (hu ▸ hc)))
  have hs' : range (d.rim s) ⊆ φ.source := (d.rim_subset s).trans (hsc ▸ hc)
  have ht' : range (d.rim t) ⊆ φ.source := (d.rim_subset t).trans (htc ▸ hc)
  have h1 : d.curve φ t ⊆ Jordan.inside (d.curve φ s) :=
    (curve_subset_image_sdiff hne (htc.trans hsc.symm)).trans (key hsc hs)
  have h2 : d.curve φ s ⊆ Jordan.inside (d.curve φ t) :=
    (curve_subset_image_sdiff (Ne.symm hne) (hsc.trans htc.symm)).trans (key htc ht)
  have hout : Jordan.outside (d.curve φ s) ⊆ Jordan.outside (d.curve φ t) :=
    subset_outside ht' (Jordan.isPreconnected_outside (isCompact_curve hs'))
      (Jordan.not_isBounded_outside (isCompact_curve hs'))
      ((Jordan.disjoint_inside_outside _).symm.mono_right h1)
  obtain ⟨p, hp⟩ : (d.curve φ s).Nonempty := (range_nonempty _).image _
  have hp' : p ∈ closure (Jordan.outside (d.curve φ t)) :=
    closure_mono hout (by rw [(closure_sides hs').2]; exact Or.inr hp)
  rw [(closure_sides ht').2] at hp'
  rcases hp' with hp' | hp'
  · exact disjoint_left.1 (Jordan.disjoint_inside_outside _) (h2 hp) hp'
  · exact disjoint_left.1 (Jordan.disjoint_inside _) (h2 hp) hp'

/-- The insides of two circles with the cell outside are disjoint. -/
theorem disjoint_inside_of_isInward {c : κ} (hc : d.cell c ⊆ φ.source) {s t : σ}
    (hsc : d.owner s = c) (htc : d.owner t = c) (hne : s ≠ t) (hs : d.IsInward φ s)
    (ht : d.IsInward φ t) :
    Disjoint (Jordan.inside (d.curve φ s)) (Jordan.inside (d.curve φ t)) := by
  have hs' : range (d.rim s) ⊆ φ.source := (d.rim_subset s).trans (hsc ▸ hc)
  have ht' : range (d.rim t) ⊆ φ.source := (d.rim_subset t).trans (htc ▸ hc)
  have h1 : d.curve φ t ⊆ Jordan.outside (d.curve φ s) :=
    (curve_subset_image_sdiff hne (htc.trans hsc.symm)).trans hs
  have h2 : d.curve φ s ⊆ Jordan.outside (d.curve φ t) :=
    (curve_subset_image_sdiff (Ne.symm hne) (hsc.trans htc.symm)).trans ht
  obtain ⟨γ, hγ, hinj, e⟩ := exists_jordan hs'
  have hconn : IsPreconnected (Jordan.inside (d.curve φ s)) :=
    e ▸ (Jordan.isConnected_inside_range hγ hinj).isPreconnected
  refine (Jordan.disjoint_inside_outside _).symm.mono_left ?_
  refine (subset_side ht' hconn
    ((Jordan.disjoint_inside_outside _).mono_right h1)).resolve_left fun hin => ?_
  obtain ⟨p, hp⟩ : (d.curve φ s).Nonempty := (range_nonempty _).image _
  have hp' : p ∈ closure (Jordan.inside (d.curve φ t)) :=
    closure_mono hin (by rw [(closure_sides hs').1]; exact Or.inr hp)
  rw [(closure_sides ht').1] at hp'
  rcases hp' with hp' | hp'
  · exact disjoint_left.1 (Jordan.disjoint_inside_outside _) hp' (h2 hp)
  · exact disjoint_left.1 (Jordan.disjoint_outside _) (h2 hp) hp'

variable [T2Space D]

/-- Over a disc of the target only the circle is added by closure. -/
theorem closure_inner {s : σ} (hs : range (d.rim s) ⊆ φ.source)
    (hin : Jordan.inside (d.curve φ s) ⊆ φ.target) :
    closure (d.inner φ s) ⊆ d.inner φ s ∪ range (d.rim s) := by
  have hsub : d.curve φ s ⊆ φ.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact φ.map_source (hs hx)
  have hc : IsCompact (closure (Jordan.inside (d.curve φ s))) :=
    (Jordan.isBounded_inside (isCompact_curve hs)).isCompact_closure
  rw [(closure_sides hs).1] at hc
  have him : IsCompact (φ.symm '' (Jordan.inside (d.curve φ s) ∪ d.curve φ s)) :=
    hc.image_of_continuousOn (φ.continuousOn_symm.mono (union_subset hin hsub))
  refine (closure_minimal ?_ him.isClosed).trans ?_
  · exact fun x hx => ⟨φ x, Or.inl hx.2, φ.left_inv hx.1⟩
  · rintro _ ⟨w, hw | ⟨y, hy, rfl⟩, rfl⟩
    · exact Or.inl ⟨φ.map_target (hin hw), mem_preimage.2 ((φ.right_inv (hin hw)).symm ▸ hw)⟩
    · exact Or.inr ((φ.left_inv (hs hy)).symm ▸ hy)

/-- A preconnected set off a circle that meets the disc over its inside lies in that disc. -/
theorem subset_inner {s : σ} (hs : range (d.rim s) ⊆ φ.source)
    (hin : Jordan.inside (d.curve φ s) ⊆ φ.target) {A : Set D} (hA : IsPreconnected A)
    (hd : Disjoint A (range (d.rim s))) (hne : (A ∩ d.inner φ s).Nonempty) :
    A ⊆ d.inner φ s :=
  hA.subset_of_closure_inter_subset
    (φ.isOpen_inter_preimage (Jordan.isOpen_inside (isCompact_curve hs).isClosed)) hne
    fun _ hx => (closure_inner hs hin hx.1).resolve_right (disjoint_left.1 hd hx.2)

/-- The piece of a good circle lies in its disc. -/
theorem piece_subset_inner {s : σ} (h : d.IsGood φ s) : d.piece s ⊆ d.inner φ s := by
  obtain ⟨hs, hin, hdis⟩ := h
  refine subset_inner hs hin (d.isPreconnected_piece s)
    ((d.disjoint_piece s _).mono_right (d.rim_subset s)) ?_
  set x := d.rim s 1
  have hx : x ∈ range (d.rim s) := mem_range_self _
  have hN : φ '' ((d.cell (d.owner s) ∪ d.piece s) ∩ φ.source) ∈ 𝓝 (φ x) :=
    φ.image_mem_nhds (hs hx) (Filter.inter_mem (d.mem_nhds s x hx)
      (φ.open_source.mem_nhds (hs hx)))
  have hcl : φ x ∈ closure (Jordan.inside (d.curve φ s)) := by
    rw [(closure_sides hs).1]
    exact Or.inr (mem_image_of_mem _ hx)
  obtain ⟨_, ⟨y, ⟨hy, hys⟩, rfl⟩, hyin⟩ := mem_closure_iff_nhds.1 hcl _ hN
  exact ⟨y, hy.resolve_left fun hyc => disjoint_left.1 hdis ⟨hys, hyin⟩ (Or.inl hyc), hys, hyin⟩

variable [Finite κ] [Finite σ]

/-- **Descent.**  No real circle is good. -/
theorem not_isGood
    (hst : ∀ c, d.cell c ⊆ φ.source → 3 ≤ {s | s ∈ d.real ∧ d.owner s = c}.ncard)
    {s : σ} (hr : s ∈ d.real) : ¬ d.IsGood φ s := by
  induction hn : {c | d.cell c ⊆ d.inner φ s}.ncard using Nat.strong_induction_on generalizing s
  rename_i k ih
  intro hg
  have hA := piece_subset_inner hg
  obtain ⟨hs, hin, hdis⟩ := hg
  rcases d.step s hr with ⟨p, hp, hps⟩ | ⟨t, hts, ht⟩
  · exact disjoint_left.1 hdis (hA hp) (Or.inr hps)
  have htin : range (d.rim t) ⊆ d.inner φ s := fun x hx =>
    ((closure_inner hs hin) (closure_mono hA (ht hx))).resolve_right
      (disjoint_left.1 (d.disjoint_rim hts) hx)
  have htc : d.owner t ≠ d.owner s := fun e =>
    disjoint_left.1 hdis (htin (mem_range_self 1))
      (Or.inl (e ▸ d.rim_subset t (mem_range_self 1)))
  have hcell : d.cell (d.owner t) ⊆ d.inner φ s :=
    subset_inner hs hin (d.isPreconnected_cell _)
      ((d.disjoint_cell htc).mono_right (d.rim_subset s))
      ⟨_, d.rim_subset t (mem_range_self 1), htin (mem_range_self 1)⟩
  have hc : d.cell (d.owner t) ⊆ φ.source := fun x hx => (hcell hx).1
  obtain ⟨u, ⟨hur, huc⟩, hu⟩ : ∃ u ∈ {u | u ∈ d.real ∧ d.owner u = d.owner t},
      d.IsInward φ u := by
    by_contra! hall
    have h1 : {u | u ∈ d.real ∧ d.owner u = d.owner t}.ncard ≤ 1 :=
      (ncard_le_one (toFinite _)).2 fun a ha b hb =>
        eq_of_not_isInward hc ha.2 hb.2 (hall a ha) (hall b hb)
    have h3 := hst _ hc
    omega
  have hu' : range (d.rim u) ⊆ φ.source := (d.rim_subset u).trans (huc ▸ hc)
  have hcurve : d.curve φ u ⊆ Jordan.inside (d.curve φ s) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hcell (huc ▸ d.rim_subset u hx)).2
  have hout : Jordan.outside (d.curve φ s) ⊆ Jordan.outside (d.curve φ u) :=
    subset_outside hu' (Jordan.isPreconnected_outside (isCompact_curve hs))
      (Jordan.not_isBounded_outside (isCompact_curve hs))
      ((Jordan.disjoint_inside_outside _).symm.mono_right hcurve)
  have hsub : Jordan.inside (d.curve φ u) ⊆ Jordan.inside (d.curve φ s) := by
    intro w hw
    refine (Jordan.mem_inside_or_mem_outside ?_).resolve_right fun h =>
      disjoint_left.1 (Jordan.disjoint_inside_outside _) hw (hout h)
    intro hws
    have hcl : w ∈ closure (Jordan.outside (d.curve φ u)) :=
      closure_mono hout (by rw [(closure_sides hs).2]; exact Or.inr hws)
    rw [(closure_sides hu').2] at hcl
    rcases hcl with h | h
    · exact disjoint_left.1 (Jordan.disjoint_inside_outside _) hw h
    · exact disjoint_left.1 (Jordan.disjoint_inside _) hw h
  have hsub' : d.inner φ u ⊆ d.inner φ s := inter_subset_inter_right _ (preimage_mono hsub)
  have hu_cell : Disjoint (d.inner φ u) (d.cell (d.owner u)) := by
    refine disjoint_left.2 fun x hx hxc => ?_
    by_cases hxr : x ∈ range (d.rim u)
    · exact disjoint_left.1 (Jordan.disjoint_inside _) hx.2 (mem_image_of_mem _ hxr)
    · exact disjoint_left.1 (Jordan.disjoint_inside_outside _) hx.2
        (hu (mem_image_of_mem _ ⟨hxc, hxr⟩))
  refine ih _ ?_ hur rfl ⟨hu', hsub.trans hin, disjoint_union_right.2
    ⟨hu_cell, ((disjoint_union_right.1 hdis).2).mono_left hsub'⟩⟩
  subst hn
  refine ncard_lt_ncard ⟨fun c h => h.trans hsub', fun h => ?_⟩
  have hx : d.rim u 1 ∈ d.cell (d.owner u) := d.rim_subset u (mem_range_self 1)
  exact disjoint_left.1 hu_cell (h (show d.owner t ∈ _ from hcell) (huc ▸ hx)) hx

/-- **No cell is planar.**  The region may have one hole, covered by `H₁`. -/
theorem not_cell_subset
    (hst : ∀ c, d.cell c ⊆ φ.source → 3 ≤ {s | s ∈ d.real ∧ d.owner s = c}.ncard)
    {c : κ} {H₀ H₁ : Set ℂ} (h₀ : IsPreconnected H₀) (h₀u : ¬ Bornology.IsBounded H₀)
    (h₁ : IsPreconnected H₁) (hd : Disjoint (H₀ ∪ H₁) (φ '' d.cell c))
    (hH : φ.targetᶜ ∪ φ '' (φ.source ∩ special) ⊆ H₀ ∪ H₁) :
    ¬ d.cell c ⊆ φ.source := by
  intro hc
  obtain ⟨s, ⟨hr, hsc⟩, hs, hs₁⟩ : ∃ s ∈ {s | s ∈ d.real ∧ d.owner s = c},
      d.IsInward φ s ∧ ¬ (H₁ ∩ Jordan.inside (d.curve φ s)).Nonempty := by
    by_contra! hall
    let A : Set σ := {s | (s ∈ d.real ∧ d.owner s = c) ∧ ¬ d.IsInward φ s}
    let B : Set σ := {s | (s ∈ d.real ∧ d.owner s = c) ∧ d.IsInward φ s ∧
      (H₁ ∩ Jordan.inside (d.curve φ s)).Nonempty}
    have hA : A.ncard ≤ 1 :=
      (ncard_le_one (toFinite _)).2 fun a ha b hb => eq_of_not_isInward hc ha.1.2 hb.1.2 ha.2 hb.2
    have hB : B.ncard ≤ 1 := (ncard_le_one (toFinite _)).2 fun a ha b hb => by
      by_contra hne
      obtain ⟨w, hw, hwa⟩ := ha.2.2
      obtain ⟨v, hv, hvb⟩ := hb.2.2
      have hb' : range (d.rim b) ⊆ φ.source := (d.rim_subset b).trans (hb.1.2 ▸ hc)
      have hdb : Disjoint H₁ (d.curve φ b) :=
        hd.mono subset_union_right (image_mono (hb.1.2 ▸ d.rim_subset b))
      have hwb : w ∈ Jordan.inside (d.curve φ b) :=
        (subset_side hb' h₁ hdb).resolve_right
          (fun h => disjoint_left.1 (Jordan.disjoint_inside_outside _) hvb (h hv)) hw
      exact disjoint_left.1
        (disjoint_inside_of_isInward hc ha.1.2 hb.1.2 hne ha.2.1 hb.2.1) hwa hwb
    have hsub : {s | s ∈ d.real ∧ d.owner s = c} ⊆ A ∪ B := fun s hs => by
      by_cases h : d.IsInward φ s
      exacts [Or.inr ⟨hs, h, hall s hs h⟩, Or.inl ⟨hs, h⟩]
    have h3 := hst _ hc
    have hle := (ncard_le_ncard hsub).trans (ncard_union_le A B)
    omega
  have hs' : range (d.rim s) ⊆ φ.source := (d.rim_subset s).trans (hsc ▸ hc)
  have hfree : ∀ w ∈ Jordan.inside (d.curve φ s), w ∉ H₀ ∪ H₁ := by
    rintro w hw (h | h)
    · exact disjoint_left.1 (Jordan.disjoint_inside_outside _) hw (subset_outside hs' h₀ h₀u
        (hd.mono subset_union_left (image_mono (hsc ▸ d.rim_subset s))) h)
    · exact hs₁ ⟨w, h, hw⟩
  refine not_isGood hst hr ⟨hs', fun w hw => ?_, disjoint_left.2 fun x hx hx' => ?_⟩
  · by_contra hwt
    exact hfree w hw (hH (Or.inl hwt))
  · rcases hx' with hxc | hxs
    · by_cases hxr : x ∈ range (d.rim s)
      · exact disjoint_left.1 (Jordan.disjoint_inside _) hx.2 (mem_image_of_mem _ hxr)
      · exact disjoint_left.1 (Jordan.disjoint_inside_outside _) hx.2
          (hs (mem_image_of_mem _ ⟨hxc, hxr⟩))
    · exact hfree _ hx.2 (hH (Or.inr (mem_image_of_mem _ ⟨hx.1, hxs⟩)))

/-- A circle in a disc free of special points bounds its piece there, and is not real. -/
theorem rim_subset_disc
    (hst : ∀ c, d.cell c ⊆ φ.source → 3 ≤ {s | s ∈ d.real ∧ d.owner s = c}.ncard)
    {a : ℂ} {R : ℝ} (hφ : φ.target = ball a R) (hsp : Disjoint φ.source special) {s : σ}
    (hs : range (d.rim s) ⊆ φ.source) : d.piece s ⊆ φ.source ∧ s ∉ d.real := by
  have hfit : ∀ {K : Set D}, IsCompact K → K ⊆ φ.source →
      ∃ R' < R, φ '' K ⊆ closedBall a R' := fun hK hKs =>
    (exists_lt_subset_ball (hK.image_of_continuousOn (φ.continuousOn.mono hKs)).isClosed
      (hφ ▸ image_subset_iff.2 fun x hx => φ.map_source (hKs hx))).imp fun _ h =>
        ⟨h.1, h.2.trans ball_subset_closedBall⟩
  obtain ⟨R', hR', hsub⟩ := hfit (isCompact_range (d.continuous_rim s)) hs
  have hin : Jordan.inside (d.curve φ s) ⊆ φ.target := fun w hw => by
    rw [hφ]
    by_contra hwb
    exact disjoint_left.1 (Jordan.disjoint_inside_outside _) hw
      (Jordan.compl_closedBall_subset_outside hsub fun h => hwb (closedBall_subset_ball hR' h))
  have hgood : d.IsGood φ s := by
    refine ⟨hs, hin, disjoint_union_right.2
      ⟨disjoint_left.2 fun x hx hxc => ?_, hsp.mono_left inter_subset_left⟩⟩
    have hne : x ∉ range (d.rim s) := fun h =>
      disjoint_left.1 (Jordan.disjoint_inside _) hx.2 (mem_image_of_mem _ h)
    have hsd := subset_inner hs hin (d.isPreconnected_sdiff s) disjoint_sdiff_left
      ⟨x, ⟨hxc, hne⟩, hx⟩
    have hc : d.cell (d.owner s) ⊆ φ.source := fun y hy => by
      by_cases hyr : y ∈ range (d.rim s)
      exacts [hs hyr, (hsd ⟨hy, hyr⟩).1]
    obtain ⟨R'', hR'', hsub'⟩ := hfit (d.isCompact_cell _) hc
    refine not_cell_subset hst (Jordan.isPreconnected_compl_closedBall a R'') ?_
      isPreconnected_empty ?_ ?_ hc
    · intro hb
      refine NormedSpace.unbounded_univ ℝ ℂ ?_
      rw [← compl_union_self (closedBall a R'')]
      exact hb.union isBounded_closedBall
    · rw [union_empty]
      exact disjoint_compl_left.mono_right hsub'
    · rw [union_empty, hφ]
      refine union_subset (compl_subset_compl.2 (closedBall_subset_ball hR'')) ?_
      rintro _ ⟨y, ⟨hy, hys⟩, rfl⟩
      exact absurd hys (disjoint_left.1 hsp hy)
  exact ⟨(piece_subset_inner hgood).trans inter_subset_left, fun hr => not_isGood hst hr hgood⟩

end CellData

end StableMappingClass.Moduli
