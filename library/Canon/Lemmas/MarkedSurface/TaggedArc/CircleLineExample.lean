/-
The circle and the line, with a puncture on each, and their two tagged arcs.
-/
import Canon.Lemmas.MarkedSurface.TaggedArc.CircleExample
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# The circle and the line with two punctures

The manifold is the disjoint union of the circle and the line, with a marked point on each. It
has no boundary and two punctures, so it is not a closed surface with one marked point. Its only
arc is the circle, and its only tagged arcs are the plain and the notched one, which are
incompatible.

## Main results

* `MarkedSurface.CircleLineExample.eq_plain_or_eq_notched`: there are two tagged arcs.
* `MarkedSurface.CircleLineExample.isTaggedTriangulation_singleton`: each is a tagged triangulation.
-/

open Set Metric
open scoped Manifold

noncomputable section

namespace MarkedSurface.CircleLineExample

/-- The circle and the line. -/
abbrev Space := Circle ⊕ EuclideanSpace ℝ (Fin 1)

open Classical in
/-- The marked points. -/
def M : Finset Space := {Sum.inl 1, Sum.inr 0}

/-- The marked points are the point `1` of the circle and the origin of the line. -/
theorem mem_M {x : Space} : x ∈ M ↔ x = Sum.inl 1 ∨ x = Sum.inr 0 := by
  simp [M]

/-- There are two marked points. -/
theorem card_M : M.card = 2 := by
  simp [M]

/-- The circle and the line have no boundary. -/
theorem boundary_eq_empty : (𝓡 1).boundary Space = ∅ :=
  ModelWithCorners.Boundaryless.boundary_eq_empty

/-- A continuous map of a connected space that meets the circle stays in the circle. -/
theorem range_subset_inl {α : Type*} [TopologicalSpace α] [PreconnectedSpace α] {γ : α → Space}
    (hγ : Continuous γ) {a : α} {x : Circle} (ha : γ a = Sum.inl x) :
    range γ ⊆ range Sum.inl :=
  (isPreconnected_range hγ).subset_isClopen ⟨isClosed_range_inl, isOpen_range_inl⟩
    ⟨γ a, mem_range_self a, x, ha.symm⟩

/-- A curve that represents an arc is the circle. -/
theorem curve_eq_range_inl {C : Set Space} (hC : IsSimpleArcCurve (𝓡 1) M C) :
    C = range Sum.inl := by
  obtain ⟨γ, hγ, rfl, h0, h1, hinj, -⟩ := hC.1
  by_cases hl : ∃ a x, γ a = Sum.inl x
  · obtain ⟨a, x, ha⟩ := hl
    have hsub : range γ ⊆ range Sum.inl := range_subset_inl hγ ha
    have hv : ∀ t, ∃ y, Sum.inl y = γ t := fun t => hsub (mem_range_self t)
    choose g hg using hv
    have hgc : Continuous g := (Topology.IsEmbedding.inl.continuous_iff).2 <| by
      rw [show Sum.inl ∘ g = γ from funext hg]
      exact hγ
    have hends : g 0 = g 1 := by
      have h0' := (mem_M.1 h0).resolve_right (by rw [← hg 0]; exact Sum.inl_ne_inr)
      have h1' := (mem_M.1 h1).resolve_right (by rw [← hg 1]; exact Sum.inl_ne_inr)
      exact Sum.inl_injective (((hg 0).trans h0').trans ((hg 1).trans h1').symm)
    have hu := CircleExample.range_eq_univ hgc hends fun s t h =>
      hinj s t (by rw [← hg s, ← hg t, h])
    rw [← show Sum.inl ∘ g = γ from funext hg, range_comp, hu, image_univ]
  · have hv : ∀ t, ∃ y, γ t = Sum.inr y := fun t => by
      rcases h : γ t with y | y
      exacts [absurd ⟨t, y, h⟩ hl, ⟨y, rfl⟩]
    choose g hg using hv
    have hgc : Continuous g := (Topology.IsEmbedding.inr.continuous_iff).2 <| by
      rw [show Sum.inr ∘ g = γ from funext fun t => (hg t).symm]
      exact hγ
    have hz : ∀ t, γ t ∈ M → g t = 0 := fun t h => by
      rcases mem_M.1 h with h' | h' <;> rw [hg t] at h'
      exacts [absurd h' Sum.inr_ne_inl, Sum.inr_injective h']
    exact (CircleExample.not_loop_real ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp hgc)
      (by simp [hz 0 h0, hz 1 h1]) fun s t h => hinj s t (by
        rw [hg s, hg t]
        congr 1
        ext i
        rwa [Subsingleton.elim i 0])).elim

/-- The circle represents an arc. -/
theorem isSimpleArcCurve_circle : IsSimpleArcCurve (𝓡 1) M (range (Sum.inl : Circle → Space)) := by
  obtain ⟨⟨γ, hγ, hr, h0, h1, hinj, hint⟩, -⟩ := CircleExample.isSimpleArcCurve_univ
  refine ⟨⟨fun t => Sum.inl (γ t), continuous_inl.comp hγ, ?_,
    mem_M.2 (Or.inl (congrArg _ (CircleExample.mem_M.1 h0))),
    mem_M.2 (Or.inl (congrArg _ (CircleExample.mem_M.1 h1))),
    fun s t h => hinj s t (Sum.inl_injective h),
    fun t ht0 ht1 => ⟨fun h => (hint t ht0 ht1).1 (CircleExample.mem_M.2
      (Sum.inl_injective ((mem_M.1 h).resolve_right Sum.inl_ne_inr))),
      by simp [boundary_eq_empty]⟩⟩, ?_⟩
  · rw [show (fun t => (Sum.inl (γ t) : Space)) = Sum.inl ∘ γ from rfl, range_comp, hr, image_univ]
  · rintro ⟨e, he, hinje, hC, -, -⟩
    have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
      Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
    obtain ⟨w, -, hw'⟩ := hC (mem_range_self (1 : Circle))
    obtain ⟨x, hx⟩ := range_subset_inl he hw' (mem_range_self ⟨0, by simp⟩)
    obtain ⟨v, hv, hv'⟩ := hC ⟨x, hx⟩
    rcases hinje _ _ hv' with h | ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩
    · rw [h] at hv
      simp at hv
    · norm_num at h
    · norm_num at h

/-- The circle. -/
def arc : Arc (𝓡 1) M :=
  Arc.mk _ isSimpleArcCurve_circle

/-- The circle is the only arc. -/
theorem arc_eq (a : Arc (𝓡 1) M) : a = arc := by
  obtain ⟨⟨C, hC⟩, rfl⟩ := Quot.exists_rep a
  obtain rfl := curve_eq_range_inl hC
  rfl

/-- The end point of the arc is the marked point of the circle. -/
theorem ends_arc : arc.ends = {Sum.inl 1} := by
  ext x
  simp only [arc, Arc.ends, Arc.mk, mem_inter_iff, mem_range, SetLike.mem_coe, mem_M,
    mem_singleton_iff]
  exact ⟨fun ⟨⟨y, hy⟩, h⟩ => h.resolve_right (hy ▸ Sum.inl_ne_inr),
    fun h => ⟨⟨1, h.symm⟩, Or.inl h⟩⟩

/-- The circle cuts out no monogon. -/
theorem not_monogon : ¬ arc.CutsOutOncePuncturedMonogon := by
  rintro ⟨C, ⟨hC, -⟩, e, he, hcirc, hn⟩
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  rw [curve_eq_range_inl hC] at hn hcirc
  obtain ⟨w, -, hw⟩ := hcirc.ge (mem_range_self (1 : Circle))
  have : (range e ∩ ↑M) \ range (Sum.inl : Circle → Space) = ∅ :=
    sdiff_eq_empty.2 fun x hx => range_subset_inl he.continuous hw hx.1
  simp [this] at hn

/-- Both marked points are punctures; so is that of the circle. -/
theorem isPuncture_inl : IsPuncture (𝓡 1) M (Sum.inl 1) :=
  ⟨mem_M.2 (Or.inl rfl), BoundarylessManifold.isInteriorPoint⟩

/-- The plain arc. -/
def plain : TaggedArc (𝓡 1) M :=
  ⟨arc, ∅, empty_subset _, not_monogon⟩

/-- The notched arc. -/
def notched : TaggedArc (𝓡 1) M :=
  ⟨arc, {Sum.inl 1}, by rintro p rfl; exact ⟨by simp [ends_arc], isPuncture_inl⟩, not_monogon⟩

/-- The plain and the notched arc are different. -/
theorem plain_ne_notched : plain ≠ notched := fun h =>
  (singleton_ne_empty (Sum.inl 1 : Space)) (congrArg TaggedArc.notched h).symm

/-- There are only the plain and the notched arc. -/
theorem eq_plain_or_eq_notched (α : TaggedArc (𝓡 1) M) : α = plain ∨ α = notched := by
  have h : α.notched ⊆ {Sum.inl 1} := fun p hp => by
    have := (α.notched_subset hp).1
    rwa [arc_eq α.arc, ends_arc] at this
  rcases subset_singleton_iff_eq.1 h with h | h
  · exact Or.inl (TaggedArc.ext (arc_eq _) h)
  · exact Or.inr (TaggedArc.ext (arc_eq _) h)

/-- Each of the two tagged arcs is a tagged triangulation by itself. -/
theorem isTaggedTriangulation_singleton (α : TaggedArc (𝓡 1) M) :
    IsTaggedTriangulation ({α} : Set (TaggedArc (𝓡 1) M)) := by
  refine ⟨pairwise_singleton _ _, fun β h => ?_⟩
  obtain ⟨-, -, h'⟩ := h α rfl
  obtain ⟨p, hp, hiff⟩ := h' ((arc_eq _).trans (arc_eq _).symm)
  rw [arc_eq β.arc, ends_arc] at hp
  rw [show p = Sum.inl 1 from hp] at hiff
  rcases eq_plain_or_eq_notched α with rfl | rfl <;>
    rcases eq_plain_or_eq_notched β with rfl | rfl <;>
    simp [plain, notched] at hiff ⊢

end MarkedSurface.CircleLineExample
