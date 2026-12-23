/-
Discs in the coordinates at a fixed point along a smooth path of pointed curves.
-/
import Canon.TopologicalTheories.ConformalBlocks.Plumbing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.CoordInv

/-!
# Uniform discs along a smooth path

Where a point of a smooth path does not move, the nearby curves have discs of one radius in their
coordinates there, inside one open set on which the coordinates vary smoothly.

## Main definitions

* `FarTopology.ConformalBlocks.PointedCurve.IsDiscFamily`: such discs.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.exists_isDiscFamily`: they exist in every
  neighbourhood.
* `FarTopology.ConformalBlocks.PointedCurve.IsDiscFamily.isOpen_setOf_notMem`: the complements of
  smaller closed discs are open in time and point.
-/

noncomputable section

open BordismB Set Filter Metric
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S : MarkedSurface} {m : ℕ}

/-- Over the times in `I` the coordinates at the point `i` are smooth on the open set `V`, and
their discs of radius `R` lie in it and vary smoothly. -/
structure IsDiscFamily (c : ℝ → PointedCurve S m) (i : PointIndex S m) (I : Set ℝ)
    (V : Set S.surface.carrier) (R : ℝ) : Prop where
  /-- The times form an open set. -/
  isOpen_times : IsOpen I
  /-- The set is open. -/
  isOpen_set : IsOpen V
  /-- The set lies in the domains. -/
  subset_domain : ∀ s ∈ I, V ⊆ (c s).coordDomain i
  /-- The coordinates are smooth in time and point. -/
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
    (fun a : ℝ × S.surface.carrier => (c a.1).coord i a.2) (I ×ˢ V)
  /-- The radius is positive. -/
  radius_pos : 0 < R
  /-- The discs are in the targets. -/
  ball_subset : ∀ s ∈ I, ball 0 R ⊆ ((c s).insertion.coord i).target
  /-- The discs lie in the set. -/
  mapsTo : ∀ s ∈ I, MapsTo ((c s).coordInv i) (ball 0 R) V
  /-- The discs vary smoothly. -/
  contMDiffOn_coordInv : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 2) ∞
    (fun a : ℝ × ℂ => (c a.1).coordInv i a.2) (I ×ˢ ball 0 R)

/-- **Uniform discs exist** at a point of a smooth path, in every neighbourhood of it. -/
theorem exists_isDiscFamily {c : ℝ → PointedCurve S m} (hc : IsSmoothPath c) (s₀ : ℝ)
    (i : PointIndex S m) {W : Set S.surface.carrier} (hW : W ∈ 𝓝 ((c s₀).point i)) :
    ∃ ε > (0 : ℝ), ∃ V ⊆ W, ∃ R, IsDiscFamily c i (Ioo (s₀ - ε) (s₀ + ε)) V R := by
  obtain ⟨U, hU, hdom, hcoord⟩ := hc.2 s₀ i
  obtain ⟨I₁, hI₁, V₁, hV₁, hsub⟩ := mem_nhds_prod_iff.1 hU
  obtain ⟨V, hVsub, hVo, hVc⟩ := _root_.mem_nhds_iff.1 (inter_mem hV₁ hW)
  have hinv := hc.eventually_coordInv s₀ i
  have hcont : ContinuousAt (fun a : ℝ × ℂ => (c a.1).coordInv i a.2) (s₀, 0) :=
    hinv.self_of_nhds.2.continuousAt
  have hmem : ∀ᶠ a : ℝ × ℂ in 𝓝 (s₀, 0), (c a.1).coordInv i a.2 ∈ V :=
    hcont.preimage_mem_nhds (hVo.mem_nhds (by simpa [coordInv_zero] using hVc))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem hinv hmem) (prod_mem_nhds hI₁ univ_mem))
  have hin : ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), ∀ z ∈ ball (0 : ℂ) δ, (s, z) ∈ ball (s₀, (0 : ℂ)) δ :=
    fun s hs z hz => by
      rw [← ball_prod_same]
      exact ⟨by rw [Real.ball_eq_Ioo]; exact hs, hz⟩
  have hI : ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), s ∈ I₁ := fun s hs =>
    (hball (hin s hs 0 (mem_ball_self hδ))).2.1
  refine ⟨δ, hδ, V, fun x hx => (hVsub hx).2, δ, isOpen_Ioo, hVo,
    fun s hs x hx => hdom (s, x) (hsub ⟨hI s hs, (hVsub hx).1⟩),
    hcoord.mono fun a ha => hsub ⟨hI a.1 ha.1, (hVsub ha.2).1⟩, hδ,
    fun s hs z hz => (hball (hin s hs z hz)).1.1.1,
    fun s hs z hz => (hball (hin s hs z hz)).1.2, fun a ha => ?_⟩
  exact ((hball (hin a.1 ha.1 a.2 ha.2)).1.1.2).contMDiffWithinAt

namespace IsDiscFamily

variable {c : ℝ → PointedCurve S m} {i : PointIndex S m} {I : Set ℝ}
  {V : Set S.surface.carrier} {R : ℝ} (h : IsDiscFamily c i I V R)

include h

/-- A disc is read in the coordinate within the set. -/
theorem mem_coordPreimage_iff {s : ℝ} (hs : s ∈ I) {U : Set ℂ} (hU : U ⊆ ball 0 R)
    (x : S.surface.carrier) :
    x ∈ (c s).coordPreimage i U ↔ x ∈ V ∧ (c s).coord i x ∈ U := by
  refine ⟨fun hx => ⟨?_, hx.2⟩, fun hx => ⟨h.subset_domain s hs hx.1, hx.2⟩⟩
  exact (c s).coordInv_coord hx.1 ▸ h.mapsTo s hs (hU hx.2)

/-- Smaller times keep uniform discs. -/
theorem mono {J : Set ℝ} (hJ : IsOpen J) (hJI : J ⊆ I) : IsDiscFamily c i J V R where
  isOpen_times := hJ
  isOpen_set := h.isOpen_set
  subset_domain := fun s hs => h.subset_domain s (hJI hs)
  contMDiffOn := h.contMDiffOn.mono (prod_mono hJI Subset.rfl)
  radius_pos := h.radius_pos
  ball_subset := fun s hs => h.ball_subset s (hJI hs)
  mapsTo := fun s hs => h.mapsTo s (hJI hs)
  contMDiffOn_coordInv := h.contMDiffOn_coordInv.mono (prod_mono hJI Subset.rfl)

/-- A smaller radius keeps uniform discs. -/
theorem mono_radius {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) : IsDiscFamily c i I V r where
  isOpen_times := h.isOpen_times
  isOpen_set := h.isOpen_set
  subset_domain := h.subset_domain
  contMDiffOn := h.contMDiffOn
  radius_pos := hr
  ball_subset := fun s hs => (ball_subset_ball hrR).trans (h.ball_subset s hs)
  mapsTo := fun s hs => (h.mapsTo s hs).mono_left (ball_subset_ball hrR)
  contMDiffOn_coordInv :=
    h.contMDiffOn_coordInv.mono (prod_mono Subset.rfl (ball_subset_ball hrR))

/-- The coordinate undoes the inverse on the disc. -/
theorem coord_coordInv {s : ℝ} (hs : s ∈ I) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    (c s).coord i ((c s).coordInv i z) = z :=
  ((c s).insertion.coord i).right_inv (h.ball_subset s hs hz)

/-- The discs of points with coordinate in an open set are open in time and point. -/
theorem isOpen_setOf_mem {U : Set ℂ} (hUo : IsOpen U) (hU : U ⊆ ball 0 R) :
    IsOpen {a : ℝ × S.surface.carrier | a.1 ∈ I ∧ a.2 ∈ (c a.1).coordPreimage i U} := by
  have e : {a : ℝ × S.surface.carrier | a.1 ∈ I ∧ a.2 ∈ (c a.1).coordPreimage i U} =
      (I ×ˢ V) ∩ (fun a : ℝ × S.surface.carrier => (c a.1).coord i a.2) ⁻¹' U := by
    ext ⟨s, x⟩
    exact ⟨fun ⟨hs, hx⟩ => ⟨⟨hs, ((h.mem_coordPreimage_iff hs hU x).1 hx).1⟩, hx.2⟩,
      fun ⟨⟨hs, hxV⟩, hx⟩ => ⟨hs, (h.mem_coordPreimage_iff hs hU x).2 ⟨hxV, hx⟩⟩⟩
  rw [e]
  exact h.contMDiffOn.continuousOn.isOpen_inter_preimage (h.isOpen_times.prod h.isOpen_set) hUo

/-- The complements of the smaller closed discs are open in time and point. -/
theorem isOpen_setOf_notMem {r : ℝ} (hr : r < R) :
    IsOpen {a : ℝ × S.surface.carrier |
      a.1 ∈ I ∧ a.2 ∉ (c a.1).coordPreimage i (closedBall 0 r)} := by
  refine isOpen_iff_mem_nhds.2 fun ⟨s, x⟩ ⟨hs, hx⟩ => ?_
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hr
  obtain ⟨η, hη, hηI⟩ := nhds_basis_closedBall.mem_iff.1 (h.isOpen_times.mem_nhds hs)
  let Φ : ℝ × ℂ → ℝ × S.surface.carrier := fun a => (a.1, (c a.1).coordInv i a.2)
  have hK : IsCompact (Φ '' (closedBall s η ×ˢ closedBall (0 : ℂ) r)) :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn
      (continuous_fst.continuousOn.prodMk
        (h.contMDiffOn_coordInv.continuousOn.mono (prod_mono hηI hsub)))
  have hnot : (s, x) ∉ Φ '' (closedBall s η ×ˢ closedBall (0 : ℂ) r) := by
    rintro ⟨⟨s', z⟩, ⟨hs', hz⟩, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    exact hx ⟨h.subset_domain _ hs (h.mapsTo _ hs (hsub hz)),
      show (c s').coord i ((c s').coordInv i z) ∈ closedBall (0 : ℂ) r by
        rwa [h.coord_coordInv hs (hsub hz)]⟩
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hnot,
    prod_mem_nhds (closedBall_mem_nhds s hη) univ_mem] with a ha ha'
  refine ⟨hηI ha'.1, fun hmem => ha ⟨(a.1, (c a.1).coord i a.2), ⟨ha'.1, hmem.2⟩, ?_⟩⟩
  exact Prod.ext rfl ((c a.1).coordInv_coord hmem.1)

end IsDiscFamily

/-- The centre is in each of the discs. -/
theorem point_mem_coordPreimage (c : PointedCurve S m) (i : PointIndex S m) {U : Set ℂ}
    (hU : (0 : ℂ) ∈ U) : c.point i ∈ c.coordPreimage i U :=
  ⟨(c.insertion.2 i).2.1, by
    show c.coord i (c.point i) ∈ U
    rw [show c.coord i (c.point i) = 0 from (c.insertion.2 i).2.2]
    exact hU⟩

/-- The centre is the point of the disc with coordinate zero. -/
theorem eq_point_of_coord_eq_zero (c : PointedCurve S m) {i : PointIndex S m}
    {x : S.surface.carrier} (hx : x ∈ c.coordDomain i) (h0 : c.coord i x = 0) : x = c.point i := by
  rw [← c.coordInv_coord hx, h0, coordInv_zero]

end FarTopology.ConformalBlocks.PointedCurve

end
