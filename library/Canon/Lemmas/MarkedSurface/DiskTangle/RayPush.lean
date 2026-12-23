/-
A ray of a diagram that crosses a lens: the chart at the crossing, and the tent pushes in it.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.TentPush
import Canon.Lemmas.MarkedSurface.DiskTangle.BigonMove
import Canon.Lemmas.MarkedSurface.DiskTangle.BigonModel
import Canon.Lemmas.MarkedSurface.Numbering.Hom

/-!
# A ray across a lens

In a sweep let exactly one ray `ρ` of the rest `K₀` of the diagram start into the lens at the
marked corner `p` and leave it through the arc `β` at the point `y`.  This file fixes the
working data of this situation (`MarkedSurface.IsRayChart`): the two arcs `β₁`, `β₂` into which
`y` cuts `β`, the two discs `E₁`, `E₂` into which `ρ` cuts the lens, and a planar chart at `y`
in which `K₀` is the imaginary axis, `β₁`, `β₂` are the two real half axes and `E₁`, `E₂` are the
third and the fourth quadrant.

The tent pushes of the plane are implanted through the chart; the images of the discs and arcs
under the implanted homeomorphisms are the discs and arcs that the resolution of the crossing
`y` needs, and their pictures in the chart are explicit.

## Main definitions and statements

* `MarkedSurface.mem_image_iff_of_mem_source`, `MarkedSurface.mem_image_iff_of_notMem_source`:
  the image of a set under a homeomorphism implanted through a chart.
* `MarkedSurface.isClosed_implant`: a closed set with a closed picture in a chart.
* `MarkedSurface.IsRayChart`: the data of a ray across a lens.
-/

open Set Topology Metric

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-! ### Homeomorphisms implanted through a chart -/

section push

variable {e : OpenPartialHomeomorph S ℂ} {g : S ≃ₜ S} {k : ℂ ≃ₜ ℂ}

/-- Outside the chart, the image of a set under a homeomorphism that is implanted through the
chart is the set itself. -/
theorem mem_image_iff_of_notMem_source (hg₁ : ∀ x, x ∉ e.source → g x = x)
    (hg₂ : ∀ x ∈ e.source, g x ∈ e.source ∧ e (g x) = k (e x)) (A : Set S) {x : S}
    (hx : x ∉ e.source) : x ∈ g '' A ↔ x ∈ A := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    by_cases has : a ∈ e.source
    · exact absurd (hg₂ a has).1 hx
    · rwa [hg₁ a has]
  · intro h
    exact ⟨x, h, hg₁ x hx⟩

/-- Inside the chart, the image of a set with the picture `P` under the homeomorphism implanted
from the homeomorphism `k` of the plane has the picture `k '' P`. -/
theorem mem_image_iff_of_mem_source (hg₁ : ∀ x, x ∉ e.source → g x = x)
    (hg₂ : ∀ x ∈ e.source, g x ∈ e.source ∧ e (g x) = k (e x)) {A : Set S} {P : Set ℂ}
    (hA : ∀ a ∈ e.source, a ∈ A ↔ e a ∈ P) {x : S} (hx : x ∈ e.source) :
    x ∈ g '' A ↔ k.symm (e x) ∈ P := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    have has : a ∈ e.source := by
      by_contra has
      rw [hg₁ a has] at hx
      exact has hx
    rw [(hg₂ a has).2, k.symm_apply_apply]
    exact (hA a has).1 ha
  · intro h
    have has : g.symm x ∈ e.source := by
      by_contra has
      have h1 := hg₁ _ has
      rw [g.apply_symm_apply] at h1
      exact has (h1 ▸ hx)
    have h2 := (hg₂ _ has).2
    rw [g.apply_symm_apply] at h2
    refine ⟨g.symm x, (hA _ has).2 ?_, g.apply_symm_apply x⟩
    rwa [h2, k.symm_apply_apply] at h

end push

/-- A closed set `A` with a closed picture `P` in a chart is closed, if outside a closed disc in
the image of the chart the picture is that of `A`. -/
theorem isClosed_implant [T2Space S] {e : OpenPartialHomeomorph S ℂ} {A : Set S} {P : Set ℂ}
    {r : ℝ} (hA : IsClosed A) (hP : IsClosed P) (he : closedBall (0 : ℂ) r ⊆ e.target)
    (h : ∀ x ∈ e.source, r < ‖e x‖ → (x ∈ A ↔ e x ∈ P)) : IsClosed (implant e A P) := by
  have hQ : IsClosed (e.symm '' closedBall (0 : ℂ) r) :=
    ((isCompact_closedBall 0 r).image_of_continuousOn (e.continuousOn_symm.mono he)).isClosed
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  by_cases hxs : x ∈ e.source
  · rw [mem_compl_iff, mem_implant_iff_of_mem hxs] at hx
    refine Filter.mem_of_superset ((e.isOpen_inter_preimage hP.isOpen_compl).mem_nhds ⟨hxs, hx⟩)
      fun x' hx' => ?_
    rw [mem_compl_iff, mem_implant_iff_of_mem hx'.1]
    exact hx'.2
  · rw [mem_compl_iff, mem_implant_iff_of_notMem hxs] at hx
    have hxQ : x ∉ e.symm '' closedBall (0 : ℂ) r := by
      rintro ⟨z, hz, rfl⟩
      exact hxs (e.map_target (he hz))
    refine Filter.mem_of_superset ((hA.isOpen_compl.inter hQ.isOpen_compl).mem_nhds ⟨hx, hxQ⟩)
      fun x' hx' => ?_
    rw [mem_compl_iff]
    by_cases hx's : x' ∈ e.source
    · rw [mem_implant_iff_of_mem hx's]
      have hr : r < ‖e x'‖ := by
        by_contra hle
        exact hx'.2 ⟨e x', mem_closedBall_zero_iff.2 (not_lt.1 hle), e.left_inv hx's⟩
      exact fun h' => hx'.1 ((h x' hx's hr).2 h')
    · rw [mem_implant_iff_of_notMem hx's]
      exact hx'.1

/-- A homeomorphism of the plane that fixes the points outside a closed disc in the image of a
chart of a Hausdorff space is implanted through the chart: the homeomorphism of the space fixes
the points outside the chart and is the given one in the chart. -/
theorem exists_homeomorph_of_chart_closedBall [T2Space S] (e : OpenPartialHomeomorph S ℂ)
    {r : ℝ} (he : closedBall (0 : ℂ) r ⊆ e.target) (k : ℂ ≃ₜ ℂ)
    (hk : ∀ z, z ∉ closedBall (0 : ℂ) r → k z = z) :
    ∃ g : S ≃ₜ S, (∀ x, x ∉ e.source → g x = x) ∧
      ∀ x ∈ e.source, g x ∈ e.source ∧ e (g x) = k (e x) := by
  obtain ⟨H, h1, h2⟩ := exists_homeomorph_of_chart e (isCompact_closedBall 0 r) he k hk
  refine ⟨H, fun x hx => h1 x ?_, h2⟩
  rintro ⟨z, hz, rfl⟩
  exact hx (e.map_target (he hz))

/-! ### The data of a ray across a lens -/

/-- The working data of a ray across a lens: in the sweep of the arc `α` to the arc `β` across
the lens `B`, the arc `ρ` of the rest `K₀` of the diagram runs in the lens from the corner `p`
to the point `y` of `β`, and `K₀` meets the lens in nothing else, except possibly the other
corner `b`; the point `y` cuts `β` into the arcs `β₁`, from `p`, and `β₂`, to `b`; the arc `ρ`
cuts the lens into the discs `E₁`, bounded by `ρ ∪ β₁`, and `E₂`, bounded by `ρ ∪ α ∪ β₂`, with
open interiors; and `e` is a planar chart at `y`, onto a set that contains the closed disc of
radius `4`, without marked points and off `α`, in which `K₀` is the imaginary axis, `β₁` and
`β₂` are the nonpositive and the nonnegative real half axis, and `E₁`, `E₂` are the third and
the fourth closed quadrant. -/
structure IsRayChart (M B K₀ α β ρ β₁ β₂ E₁ E₂ : Set S) (p b y : S)
    (e : OpenPartialHomeomorph S ℂ) : Prop where
  /-- The sweep. -/
  sweep : IsSweep M B K₀ α β p b
  /-- The ray. -/
  ray : Jordan.IsArc ρ p y
  /-- The ray is part of the rest of the diagram. -/
  ray_subset : ρ ⊆ K₀
  /-- The ray meets the boundary of the lens in its end points. -/
  ray_inter : ρ ∩ (α ∪ β) = {p, y}
  /-- Nothing else of the rest of the diagram meets the lens. -/
  inter_subset : K₀ ∩ B ⊆ ρ ∪ {b}
  /-- The first part of the second arc. -/
  left : Jordan.IsArc β₁ p y
  /-- The second part of the second arc. -/
  right : Jordan.IsArc β₂ y b
  /-- The two parts make up the second arc. -/
  union : β₁ ∪ β₂ = β
  /-- The two parts meet in the end point of the ray. -/
  inter : β₁ ∩ β₂ = {y}
  /-- The first disc cut off by the ray. -/
  disk_left : IsDisk E₁ (ρ ∪ β₁)
  /-- The second disc cut off by the ray. -/
  disk_right : IsDisk E₂ (ρ ∪ (α ∪ β₂))
  /-- The two discs make up the lens. -/
  disk_union : E₁ ∪ E₂ = B
  /-- The two discs meet in the ray. -/
  disk_inter : E₁ ∩ E₂ = ρ
  /-- The interior of the first disc is open. -/
  isOpen_left : IsOpen (E₁ \ (ρ ∪ β₁))
  /-- The interior of the second disc is open. -/
  isOpen_right : IsOpen (E₂ \ (ρ ∪ (α ∪ β₂)))
  /-- The chart is a chart at the end point of the ray. -/
  mem_source : y ∈ e.source
  /-- The chart is centred at the end point of the ray. -/
  map_eq_zero : e y = 0
  /-- The image of the chart contains the closed disc of radius `4`. -/
  subset_target : closedBall (0 : ℂ) 4 ⊆ e.target
  /-- No marked point lies in the chart. -/
  source_inter_marked : e.source ∩ M = ∅
  /-- The first arc does not meet the chart. -/
  source_inter_arc : e.source ∩ α = ∅
  /-- In the chart the rest of the diagram is the imaginary axis. -/
  mem_iff : ∀ x ∈ e.source, x ∈ K₀ ↔ (e x).re = 0
  /-- In the chart the first part of the second arc is the nonpositive real half axis. -/
  mem_left_iff : ∀ x ∈ e.source, x ∈ β₁ ↔ (e x).im = 0 ∧ (e x).re ≤ 0
  /-- In the chart the second part of the second arc is the nonnegative real half axis. -/
  mem_right_iff : ∀ x ∈ e.source, x ∈ β₂ ↔ (e x).im = 0 ∧ 0 ≤ (e x).re
  /-- In the chart the first disc is the third quadrant. -/
  mem_disk_left_iff : ∀ x ∈ e.source, x ∈ E₁ ↔ (e x).re ≤ 0 ∧ (e x).im ≤ 0
  /-- In the chart the second disc is the fourth quadrant. -/
  mem_disk_right_iff : ∀ x ∈ e.source, x ∈ E₂ ↔ 0 ≤ (e x).re ∧ (e x).im ≤ 0

namespace IsRayChart

variable {M B K₀ α β ρ β₁ β₂ E₁ E₂ : Set S} {p b y : S} {e : OpenPartialHomeomorph S ℂ}

section
variable (hR : IsRayChart M B K₀ α β ρ β₁ β₂ E₁ E₂ p b y e)
include hR

/-! #### Outside the chart -/

theorem left_notMem_source : p ∉ e.source := fun h =>
  eq_empty_iff_forall_notMem.1 hR.source_inter_arc p ⟨h, hR.sweep.left.left_mem⟩

theorem right_notMem_source : b ∉ e.source := fun h =>
  eq_empty_iff_forall_notMem.1 hR.source_inter_arc b ⟨h, hR.sweep.left.right_mem⟩

theorem notMem_arc_of_mem_source {x : S} (hx : x ∈ e.source) : x ∉ α := fun h =>
  eq_empty_iff_forall_notMem.1 hR.source_inter_arc x ⟨hx, h⟩

theorem notMem_marked_of_mem_source {x : S} (hx : x ∈ e.source) : x ∉ M := fun h =>
  eq_empty_iff_forall_notMem.1 hR.source_inter_marked x ⟨hx, h⟩

theorem left_notMem_right : p ∉ β₂ := fun h => by
  have h1 : p ∈ β₁ ∩ β₂ := ⟨hR.left.left_mem, h⟩
  rw [hR.inter] at h1
  exact hR.ray.ne h1

theorem right_notMem_left : b ∉ β₁ := fun h => by
  have h1 : b ∈ β₁ ∩ β₂ := ⟨h, hR.right.right_mem⟩
  rw [hR.inter] at h1
  exact hR.right.ne h1.symm

theorem eq_of_mem_ray_of_mem_boundary {x : S} (hx : x ∈ ρ) (hx' : x ∈ α ∪ β) :
    x = p ∨ x = y := by
  have h1 : x ∈ ρ ∩ (α ∪ β) := ⟨hx, hx'⟩
  rwa [hR.ray_inter] at h1

theorem right_notMem_ray : b ∉ ρ := fun h => by
  rcases hR.eq_of_mem_ray_of_mem_boundary h (Or.inl hR.sweep.left.right_mem) with h1 | h1
  · exact hR.sweep.left.ne h1.symm
  · exact hR.right.ne h1.symm

theorem eq_of_mem_ray_of_mem_arc {x : S} (hx : x ∈ ρ) (hx' : x ∈ α) : x = p := by
  rcases hR.eq_of_mem_ray_of_mem_boundary hx (Or.inl hx') with h1 | h1
  · exact h1
  · exact absurd hx' (h1 ▸ hR.notMem_arc_of_mem_source hR.mem_source)

theorem boundary_subset : α ∪ β ⊆ B := hR.sweep.disk.boundary_subset

theorem left_subset : β₁ ⊆ β := hR.union ▸ subset_union_left

theorem right_subset : β₂ ⊆ β := hR.union ▸ subset_union_right

theorem mem_ray_of_mem_of_mem_interior {x : S} (hx : x ∈ K₀) (hx' : x ∈ B \ (α ∪ β)) :
    x ∈ ρ := by
  rcases hR.inter_subset ⟨hx, hx'.1⟩ with h | h
  · exact h
  · exact absurd (Or.inl (h ▸ hR.sweep.left.right_mem)) hx'.2

theorem eq_of_mem_of_mem_arc {x : S} (hx : x ∈ K₀) (hx' : x ∈ α) : x = p ∨ x = b := by
  rcases hR.inter_subset ⟨hx, hR.boundary_subset (Or.inl hx')⟩ with h | h
  · exact Or.inl (hR.eq_of_mem_ray_of_mem_arc h hx')
  · exact Or.inr h

theorem eq_of_mem_of_mem_boundary {x : S} (hx : x ∈ K₀) (hx' : x ∈ α ∪ β) :
    x = p ∨ x = y ∨ x = b := by
  rcases hR.inter_subset ⟨hx, hR.boundary_subset hx'⟩ with h | h
  · rcases hR.eq_of_mem_ray_of_mem_boundary h hx' with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h)

theorem ray_subset_left : ρ ⊆ E₁ := subset_union_left.trans hR.disk_left.boundary_subset

theorem left_subset_disk : β₁ ⊆ E₁ := subset_union_right.trans hR.disk_left.boundary_subset

theorem arc_subset_disk : α ⊆ E₂ :=
  (subset_union_left.trans subset_union_right).trans hR.disk_right.boundary_subset

theorem right_subset_disk : β₂ ⊆ E₂ :=
  (subset_union_right.trans subset_union_right).trans hR.disk_right.boundary_subset

theorem disk_left_subset : E₁ ⊆ B := hR.disk_union ▸ subset_union_left

theorem disk_right_subset : E₂ ⊆ B := hR.disk_union ▸ subset_union_right

theorem right_notMem_disk_left : b ∉ E₁ := fun h => by
  have h1 : b ∈ E₁ ∩ E₂ := ⟨h, hR.arc_subset_disk hR.sweep.left.right_mem⟩
  rw [hR.disk_inter] at h1
  exact hR.right_notMem_ray h1

theorem eq_of_mem_arc_of_mem_disk_left {x : S} (hx : x ∈ α) (hx' : x ∈ E₁) : x = p := by
  have h1 : x ∈ E₁ ∩ E₂ := ⟨hx', hR.arc_subset_disk hx⟩
  rw [hR.disk_inter] at h1
  exact hR.eq_of_mem_ray_of_mem_arc h1 hx

theorem eq_of_mem_right_of_mem_disk_left {x : S} (hx : x ∈ β₂) (hx' : x ∈ E₁) : x = y := by
  have h1 : x ∈ E₁ ∩ E₂ := ⟨hx', hR.right_subset_disk hx⟩
  rw [hR.disk_inter] at h1
  rcases hR.eq_of_mem_ray_of_mem_boundary h1 (Or.inr (hR.right_subset hx)) with h2 | h2
  · exact absurd (h2 ▸ hx) hR.left_notMem_right
  · exact h2

theorem eq_of_mem_left_of_mem_disk_right {x : S} (hx : x ∈ β₁) (hx' : x ∈ E₂) :
    x = p ∨ x = y := by
  have h1 : x ∈ E₁ ∩ E₂ := ⟨hR.left_subset_disk hx, hx'⟩
  rw [hR.disk_inter] at h1
  exact hR.eq_of_mem_ray_of_mem_boundary h1 (Or.inr (hR.left_subset hx))

theorem eq_of_mem_arc_of_mem_left {x : S} (hx : x ∈ α) (hx' : x ∈ β₁) : x = p := by
  have h1 : x ∈ α ∩ β := ⟨hx, hR.left_subset hx'⟩
  rw [hR.sweep.inter] at h1
  rcases h1 with h1 | h1
  · exact h1
  · exact absurd (h1 ▸ hx') hR.right_notMem_left

theorem eq_of_mem_arc_of_mem_right {x : S} (hx : x ∈ α) (hx' : x ∈ β₂) : x = b := by
  have h1 : x ∈ α ∩ β := ⟨hx, hR.right_subset hx'⟩
  rw [hR.sweep.inter] at h1
  rcases h1 with h1 | h1
  · exact absurd (h1 ▸ hx') hR.left_notMem_right
  · exact h1

/-! #### In the chart -/

theorem mem_ray_iff {x : S} (hx : x ∈ e.source) : x ∈ ρ ↔ (e x).re = 0 ∧ (e x).im ≤ 0 := by
  rw [← hR.disk_inter, mem_inter_iff, hR.mem_disk_left_iff x hx, hR.mem_disk_right_iff x hx]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, -⟩
    exact ⟨le_antisymm h1 h3, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1.le, h2⟩, h1.ge, h2⟩

theorem mem_lens_iff {x : S} (hx : x ∈ e.source) : x ∈ B ↔ (e x).im ≤ 0 := by
  rw [← hR.disk_union, mem_union, hR.mem_disk_left_iff x hx, hR.mem_disk_right_iff x hx]
  constructor
  · rintro (h | h)
    · exact h.2
    · exact h.2
  · intro h
    rcases le_total (e x).re 0 with h1 | h1
    · exact Or.inl ⟨h1, h⟩
    · exact Or.inr ⟨h1, h⟩

theorem mem_arc_iff {x : S} (hx : x ∈ e.source) : x ∈ β ↔ (e x).im = 0 := by
  rw [← hR.union, mem_union, hR.mem_left_iff x hx, hR.mem_right_iff x hx]
  constructor
  · rintro (h | h)
    · exact h.1
    · exact h.1
  · intro h
    rcases le_total (e x).re 0 with h1 | h1
    · exact Or.inl ⟨h, h1⟩
    · exact Or.inr ⟨h, h1⟩

theorem mem_interior_iff {x : S} (hx : x ∈ e.source) : x ∈ B \ (α ∪ β) ↔ (e x).im < 0 := by
  rw [mem_sdiff, mem_union, hR.mem_lens_iff hx, hR.mem_arc_iff hx]
  constructor
  · rintro ⟨h1, h2⟩
    exact lt_of_le_of_ne h1 fun h => h2 (Or.inr h)
  · intro h
    exact ⟨h.le, fun h' => h'.elim (hR.notMem_arc_of_mem_source hx) fun h'' => h.ne h''⟩

theorem mem_diff_iff {x : S} (hx : x ∈ e.source) :
    x ∈ K₀ \ (B \ (α ∪ β)) ↔ (e x).re = 0 ∧ 0 ≤ (e x).im := by
  rw [mem_sdiff, hR.mem_iff x hx, hR.mem_interior_iff hx, not_lt]

theorem isClosed_diff : IsClosed (K₀ \ (B \ (α ∪ β))) :=
  hR.sweep.closed.sdiff hR.sweep.isOpen

/-! #### The pushes -/

/-- The push of the real axis of the chart onto the mirrored tent, as a homeomorphism of the
space. -/
theorem exists_pushDown [T2Space S] : ∃ g : S ≃ₜ S, (∀ x, x ∉ e.source → g x = x) ∧
    ∀ x ∈ e.source, g x ∈ e.source ∧ e (g x) = tentDown (e x) :=
  exists_homeomorph_of_chart_closedBall e hR.subset_target tentDown fun _ hz =>
    tentDown_of_notMem hz

/-- The push of the real axis of the chart onto the tent, as a homeomorphism of the space. -/
theorem exists_pushUp [T2Space S] : ∃ g : S ≃ₜ S, (∀ x, x ∉ e.source → g x = x) ∧
    ∀ x ∈ e.source, g x ∈ e.source ∧ e (g x) = tentUp (e x) :=
  exists_homeomorph_of_chart_closedBall e hR.subset_target tentUp fun _ hz =>
    tentUp_of_notMem hz

variable {g : S ≃ₜ S} (hg : ∀ x, x ∉ e.source → g x = x)
include hg

section down

variable (hd : ∀ x ∈ e.source, g x ∈ e.source ∧ e (g x) = tentDown (e x))
include hd

theorem mem_down_disk_left_iff {x : S} (hx : x ∈ e.source) :
    x ∈ g '' E₁ ↔ (e x).re ≤ 0 ∧ (e x).im ≤ -max 0 (1 - |(e x).re|) := by
  rw [mem_image_iff_of_mem_source hg hd (P := {w | w.re ≤ 0 ∧ w.im ≤ 0}) hR.mem_disk_left_iff hx,
    mem_ofPred_eq, tentDown_symm_re, tentDown_symm_im_nonpos_iff]

theorem mem_down_disk_right_iff {x : S} (hx : x ∈ e.source) :
    x ∈ g '' E₂ ↔ 0 ≤ (e x).re ∧ (e x).im ≤ -max 0 (1 - |(e x).re|) := by
  rw [mem_image_iff_of_mem_source hg hd (P := {w | 0 ≤ w.re ∧ w.im ≤ 0}) hR.mem_disk_right_iff
    hx, mem_ofPred_eq, tentDown_symm_re, tentDown_symm_im_nonpos_iff]

theorem mem_down_ray_iff {x : S} (hx : x ∈ e.source) :
    x ∈ g '' ρ ↔ (e x).re = 0 ∧ (e x).im ≤ -1 := by
  rw [mem_image_iff_of_mem_source hg hd (P := {w | w.re = 0 ∧ w.im ≤ 0})
    (fun a ha => hR.mem_ray_iff ha) hx, mem_ofPred_eq, tentDown_symm_re,
    tentDown_symm_im_nonpos_iff]
  refine and_congr_right fun h => ?_
  rw [h, abs_zero, sub_zero, max_eq_right zero_le_one]

theorem mem_down_left_iff {x : S} (hx : x ∈ e.source) :
    x ∈ g '' β₁ ↔ (e x).im = -max 0 (1 - |(e x).re|) ∧ (e x).re ≤ 0 := by
  rw [mem_image_iff_of_mem_source hg hd (P := {w | w.im = 0 ∧ w.re ≤ 0}) hR.mem_left_iff hx,
    mem_ofPred_eq, tentDown_symm_re, tentDown_symm_im_eq_zero_iff]

theorem mem_down_right_iff {x : S} (hx : x ∈ e.source) :
    x ∈ g '' β₂ ↔ (e x).im = -max 0 (1 - |(e x).re|) ∧ 0 ≤ (e x).re := by
  rw [mem_image_iff_of_mem_source hg hd (P := {w | w.im = 0 ∧ 0 ≤ w.re}) hR.mem_right_iff hx,
    mem_ofPred_eq, tentDown_symm_re, tentDown_symm_im_eq_zero_iff]

end down

section up

variable (hu : ∀ x ∈ e.source, g x ∈ e.source ∧ e (g x) = tentUp (e x))
include hu

theorem mem_up_disk_left_iff {x : S} (hx : x ∈ e.source) :
    x ∈ g '' E₁ ↔ (e x).re ≤ 0 ∧ (e x).im ≤ max 0 (1 - |(e x).re|) := by
  rw [mem_image_iff_of_mem_source hg hu (P := {w | w.re ≤ 0 ∧ w.im ≤ 0}) hR.mem_disk_left_iff hx,
    mem_ofPred_eq, tentUp_symm_re, tentUp_symm_im_nonpos_iff]

theorem mem_up_ray_iff {x : S} (hx : x ∈ e.source) :
    x ∈ g '' ρ ↔ (e x).re = 0 ∧ (e x).im ≤ 1 := by
  rw [mem_image_iff_of_mem_source hg hu (P := {w | w.re = 0 ∧ w.im ≤ 0})
    (fun a ha => hR.mem_ray_iff ha) hx, mem_ofPred_eq, tentUp_symm_re,
    tentUp_symm_im_nonpos_iff]
  refine and_congr_right fun h => ?_
  rw [h, abs_zero, sub_zero, max_eq_right zero_le_one]

theorem mem_up_left_iff {x : S} (hx : x ∈ e.source) :
    x ∈ g '' β₁ ↔ (e x).im = max 0 (1 - |(e x).re|) ∧ (e x).re ≤ 0 := by
  rw [mem_image_iff_of_mem_source hg hu (P := {w | w.im = 0 ∧ w.re ≤ 0}) hR.mem_left_iff hx,
    mem_ofPred_eq, tentUp_symm_re, tentUp_symm_im_eq_zero_iff]

end up

end

end IsRayChart

end MarkedSurface
