/-
Tests for tagged arcs, their compatibility and tagged triangulations.
-/
import Canon.MarkedSurface.TaggedArc.Tagged
import Canon.MarkedSurface.TaggedArc.Arc.Sanity
import Canon.MarkedSurface.TaggedArc.Witnesses.Digon
import Canon.Lemmas.FareySet.ArcSystem
import Canon.Lemmas.MarkedSurface.TaggedArc.EnclosingLoopUnique
import Canon.Lemmas.MarkedSurface.TaggedArc.HalfLineExample
import Canon.Lemmas.MarkedSurface.TaggedArc.DetourArcs
import Canon.Lemmas.MarkedSurface.TaggedArc.HalfPlaneExample
import Canon.Lemmas.MarkedSurface.TaggedArc.PlanarCrossing

/-!
# Tests for tagged arcs

The surface is the closed half-plane with three marked points `p = (1, 0)`, `q = (3, 0)`,
`r = (1, 5)`, all punctures. Two segments `p q`, `p r` and the circle through `p` around `q` are
arcs; the circle cuts out a once-punctured monogon and is the one of the three that cannot be
tagged. In the plane with four punctures a loop around two of them can be tagged, and crosses the
segment from one of them to a point outside.

The square, a disc with four marked points on its circle, has two tagged triangulations, one for
each diagonal, both plain. The half-line with a boundary mark and a puncture, the one-dimensional
analogue of a once-punctured monogon, has one: the plain segment with its notched copy.
-/

namespace MarkedSurface

noncomputable section

open Set Metric
open scoped Manifold

section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {M : Finset S}

/-- An isotopy fixing the marked points carries a representative to a representative with the
same marked points. -/
theorem Arc.IsRepresentative.ends_eq {a : Arc I M} {C : Set S} (h : a.IsRepresentative C) :
    a.ends = C ∩ ↑M := by
  obtain ⟨hC, rfl⟩ := h
  rfl

/-- Every arc has an end point. -/
theorem Arc.ends_nonempty (a : Arc I M) : a.ends.Nonempty := by
  induction a using Quot.ind with
  | mk C =>
    obtain ⟨γ, -, hr, h0, -⟩ := C.2.1
    exact ⟨γ 0, hr ▸ mem_range_self 0, h0⟩

/-- Every tagged arc is compatible with itself. -/
theorem TaggedArc.compatible_refl (α : TaggedArc I M) : α.Compatible α :=
  ⟨Or.inl rfl, fun h => absurd rfl h,
    fun _ => (α.arc.ends_nonempty).imp fun _ hx => ⟨hx, Iff.rfl⟩⟩

/-- Compatibility of tagged arcs is symmetric. -/
theorem TaggedArc.Compatible.symm {α β : TaggedArc I M} (h : α.Compatible β) :
    β.Compatible α := by
  refine ⟨?_, fun hne x hx hx' => (h.2.1 (Ne.symm hne) x hx' hx).symm, fun he => ?_⟩
  · rcases h.1 with h' | ⟨C, C', h1, h2, h3⟩
    · exact Or.inl h'.symm
    · exact Or.inr ⟨C', C, h2, h1, inter_comm C C' ▸ h3⟩
  · obtain ⟨x, hx, hx'⟩ := h.2.2 he.symm
    exact ⟨x, he ▸ hx, hx'.symm⟩

/-- Both ends at a boundary point are plain. -/
theorem TaggedArc.notMem_notched_of_not_puncture (α : TaggedArc I M) {x : S}
    (hx : ¬ IsPuncture I M x) : x ∉ α.notched :=
  fun h => hx (α.notched_subset h).2

/-- A loop is plain at both ends or notched at both ends. -/
theorem TaggedArc.notched_eq_of_ends_eq (α : TaggedArc I M) {x : S} (h : α.arc.ends = {x}) :
    α.notched = ∅ ∨ α.notched = {x} :=
  Set.subset_singleton_iff_eq.1 fun y hy => h ▸ (α.notched_subset hy).1

/-- Two tagged versions of a loop with different tags are not compatible. -/
theorem TaggedArc.not_compatible_of_loop {α β : TaggedArc I M} {x : S}
    (he : α.arc = β.arc) (h : α.arc.ends = {x}) (hα : x ∈ α.notched) (hβ : x ∉ β.notched) :
    ¬ α.Compatible β := by
  rintro ⟨-, -, h3⟩
  obtain ⟨y, hy, hy'⟩ := h3 he
  rw [h] at hy
  obtain rfl := hy
  exact hβ (hy'.1 hα)

/-- Without punctures tagged arcs are arcs: all ends are plain and compatibility is that of the
arcs. -/
theorem TaggedArc.compatible_iff_of_no_puncture (h : ∀ x, ¬ IsPuncture I M x)
    (α β : TaggedArc I M) :
    α.notched = ∅ ∧ (α.Compatible β ↔ α.arc.Compatible β.arc) ∧ (α = β ↔ α.arc = β.arc) := by
  have hn : ∀ γ : TaggedArc I M, γ.notched = ∅ := fun γ =>
    eq_empty_of_forall_notMem fun x => γ.notMem_notched_of_not_puncture (h x)
  refine ⟨hn α, ⟨fun hc => hc.1, fun hc => ⟨hc, fun _ x _ _ => by simp [hn], fun _ => ?_⟩⟩,
    congrArg _, fun he => TaggedArc.ext he (by rw [hn, hn])⟩
  exact α.arc.ends_nonempty.imp fun x hx => ⟨hx, by simp [hn]⟩

/-- Any set of pairwise compatible tagged arcs lies in a tagged triangulation. -/
theorem exists_isTaggedTriangulation_superset {T : Set (TaggedArc I M)}
    (hT : T.Pairwise TaggedArc.Compatible) :
    ∃ U, T ⊆ U ∧ IsTaggedTriangulation U := by
  obtain ⟨U, hTU, hU⟩ := zorn_subset_nonempty {U : Set (TaggedArc I M) | U.Pairwise
    TaggedArc.Compatible} (fun c hc hchain _ => ⟨⋃₀ c,
      (pairwise_sUnion hchain.directedOn).2 fun s hs => hc hs,
      fun s hs => subset_sUnion_of_mem hs⟩) T hT
  refine ⟨U, hTU, hU.prop, fun α hα => ?_⟩
  by_contra hn
  refine hn (hU.2 (y := insert α U) ?_ (subset_insert _ _) (mem_insert _ _))
  exact hU.prop.insert fun β hβ _ => ⟨hα β hβ, (hα β hβ).symm⟩

/-- An arc whose representatives are never the boundary circle of a disc is no monogon loop. -/
theorem Arc.CutsOutOncePuncturedMonogon.exists_puncture {a : Arc I M}
    (h : a.CutsOutOncePuncturedMonogon) : ∃ b ∈ M, b ∉ a.ends := by
  obtain ⟨C, hC, e, -, -, hcard⟩ := h
  obtain ⟨b, hb⟩ := ncard_eq_one.1 hcard
  have hb' : b ∈ (range e ∩ ↑M) \ C := hb ▸ rfl
  exact ⟨b, hb'.1.2, fun h' => hb'.2 (hC.ends_eq ▸ h').1⟩

end

namespace HalfPlaneExample

attribute [local instance] t2Space

/-- The loop around `q` cuts out a once-punctured monogon, so it carries no tagged arc. -/
theorem pp_cutsOut : pp.CutsOutOncePuncturedMonogon :=
  ⟨_, ⟨_, rfl⟩, disc, isEmbedding_disc, disc_image_circle, by rw [disc_marked, ncard_singleton]⟩

theorem no_taggedArc_pp : ∀ α : TaggedArc (𝓡∂ 2) M, α.arc ≠ pp :=
  fun α h => α.not_monogon (h ▸ pp_cutsOut)

/-- A tagged version of `p q` is notched only at `p` or `q`. -/
theorem notched_subset_pq : ∀ α : TaggedArc (𝓡∂ 2) M, α.arc = pq → α.notched ⊆ {p, q} :=
  fun α h x hx => ends_pq ▸ h ▸ (α.notched_subset hx).1

/-- An arc with two different ends cuts out no once-punctured monogon. -/
theorem not_cutsOut {a : Arc (𝓡∂ 2) M} {x y : Plane} (hxy : x ≠ y) (ha : a.ends = {x, y}) :
    ¬ a.CutsOutOncePuncturedMonogon := fun ⟨_, hC, _, he, hcirc, _⟩ =>
  no_embedded_circle hxy ha hC he hcirc

/-- The arc `p q` tagged with notches at the points of `s ⊆ {p, q}`. -/
def taggedPQ (s : Set Plane) (hs : s ⊆ {p, q}) : TaggedArc (𝓡∂ 2) M where
  arc := pq
  notched := s
  notched_subset x hx := ⟨ends_pq ▸ hs hx, isPuncture (by
    rcases hs hx with rfl | rfl <;> simp [mem_M])⟩
  not_monogon := not_cutsOut p_ne_q ends_pq

/-- The arc `p r` tagged with notches at the points of `s ⊆ {p, r}`. -/
def taggedPR (s : Set Plane) (hs : s ⊆ {p, r}) : TaggedArc (𝓡∂ 2) M where
  arc := pr
  notched := s
  notched_subset x hx := ⟨ends_pr ▸ hs hx, isPuncture (by
    rcases hs hx with rfl | rfl <;> simp [mem_M])⟩
  not_monogon := not_cutsOut p_ne_r ends_pr

/-- The four tagged versions of an arc between two punctures are different. -/
theorem taggedPQ_injective {s t : Set Plane} (hs : s ⊆ {p, q}) (ht : t ⊆ {p, q})
    (h : taggedPQ s hs = taggedPQ t ht) : s = t :=
  congrArg TaggedArc.notched h

/-- The plain version is compatible with the version notched at one end. -/
theorem compatible_plain_notched :
    (taggedPQ ∅ (empty_subset _)).Compatible (taggedPQ {q} (by simp)) :=
  ⟨Or.inl rfl, fun h => absurd rfl h,
    fun _ => ⟨p, by simp [taggedPQ, ends_pq], by simp [taggedPQ, p_ne_q]⟩⟩

/-- The plain version is not compatible with the version notched at both ends. -/
theorem not_compatible_plain_both :
    ¬ (taggedPQ ∅ (empty_subset _)).Compatible (taggedPQ {p, q} Subset.rfl) := by
  rintro ⟨-, -, h⟩
  obtain ⟨x, hx, hx'⟩ := h rfl
  simp [taggedPQ, ends_pq] at hx hx'
  tauto

/-- The versions notched at different ends only are not compatible. -/
theorem not_compatible_opposite :
    ¬ (taggedPQ {p} (by simp)).Compatible (taggedPQ {q} (by simp)) := by
  rintro ⟨-, -, h⟩
  obtain ⟨x, hx, hx'⟩ := h rfl
  simp [taggedPQ, ends_pq] at hx hx'
  rcases hx with rfl | rfl
  · exact p_ne_q (hx'.1 rfl)
  · exact p_ne_q (hx'.2 rfl).symm

/-- Different arcs sharing the end point `p` are compatible when they are tagged alike at `p`,
whatever their other tags. -/
theorem compatible_agree :
    (taggedPQ {p, q} Subset.rfl).Compatible (taggedPR {p} (by simp)) := by
  refine ⟨compatible_pq_pr, fun _ x hx hx' => ?_, fun h => absurd h pq_ne_pr⟩
  simp [taggedPQ, taggedPR, ends_pq, ends_pr] at hx hx' ⊢
  rcases hx with rfl | rfl
  · simp
  · simp [p_ne_q.symm, q_ne_r] at hx'

/-- Different arcs tagged differently at a shared end point are not compatible. -/
theorem not_compatible_disagree :
    ¬ (taggedPQ {p} (by simp)).Compatible (taggedPR ∅ (empty_subset _)) := by
  rintro ⟨-, h, -⟩
  exact (h pq_ne_pr p (by simp [taggedPQ, ends_pq]) (by simp [taggedPR, ends_pr])).1 rfl

/-- There are tagged triangulations containing both the plain arc `p q` and its version notched
at `q`, and none containing it with both the plain and the doubly notched tagging. -/
theorem taggedTriangulation_digon :
    (∃ U : Set (TaggedArc (𝓡∂ 2) M), IsTaggedTriangulation U ∧
      taggedPQ ∅ (empty_subset _) ∈ U ∧ taggedPQ {q} (by simp) ∈ U) ∧
    ¬ ∃ U : Set (TaggedArc (𝓡∂ 2) M), IsTaggedTriangulation U ∧
      taggedPQ ∅ (empty_subset _) ∈ U ∧ taggedPQ {p, q} Subset.rfl ∈ U := by
  constructor
  · obtain ⟨U, hsub, hU⟩ := exists_isTaggedTriangulation_superset (I := 𝓡∂ 2)
      (T := {taggedPQ ∅ (empty_subset _), taggedPQ {q} (by simp)})
      (pairwise_pair.2 fun _ => ⟨compatible_plain_notched, compatible_plain_notched.symm⟩)
    exact ⟨U, hU, hsub (by simp), hsub (by simp)⟩
  · rintro ⟨U, hU, h1, h2⟩
    refine not_compatible_plain_both (hU.1 h1 h2 fun h => ?_)
    exact (taggedPQ_injective _ _ h ▸ (show p ∈ ({p, q} : Set Plane) by simp) : p ∈ (∅ : Set Plane))

/-- Whatever the other tags, arcs `p q`, `p r` tagged differently at `p` are not compatible. -/
theorem not_compatible_of_disagree : ∀ α β : TaggedArc (𝓡∂ 2) M, α.arc = pq → β.arc = pr →
    p ∈ α.notched → p ∉ β.notched → ¬ α.Compatible β := fun α β hα hβ hp hp' h =>
  hp' ((h.2.1 (hα ▸ hβ ▸ pq_ne_pr) p (by simp [hα, ends_pq]) (by simp [hβ, ends_pr])).1 hp)

/-- The plain version of `p q` and its version notched at `q` alone are compatible. -/
theorem compatible_of_plain_notched : ∀ α β : TaggedArc (𝓡∂ 2) M, α.arc = pq → β.arc = pq →
    α.notched = ∅ → β.notched = {q} → α.Compatible β := fun α β hα hβ ha hb =>
  ⟨Or.inl (hα.trans hβ.symm), fun h => absurd (hα.trans hβ.symm) h,
    fun _ => ⟨p, by simp [hα, ends_pq], by simp [ha, hb, p_ne_q]⟩⟩

/-- A tagged triangulation is not a proper subset of another. -/
theorem empty_not_isTaggedTriangulation :
    ¬ IsTaggedTriangulation (∅ : Set (TaggedArc (𝓡∂ 2) M)) :=
  fun h => h.2 (taggedPQ ∅ (empty_subset _)) (by simp)

end HalfPlaneExample

namespace PlanarExample

open PlanarCrossing

/-- The segment, tagged with notches at the points of `s`. -/
def taggedSegment (s : Set ℂ) (hs : s ⊆ {-2, ((-1 / 2 : ℝ) : ℂ)}) :
    TaggedArc 𝓘(ℝ, ℂ) crossMarks where
  arc := segmentArc
  notched := s
  notched_subset x hx := ⟨ends_segmentArc ▸ hs hx, by rcases hs hx with rfl | rfl <;> simp [crossMarks],
    BoundarylessManifold.isInteriorPoint⟩
  not_monogon := fun ⟨_, hC, _, he, hcirc, _⟩ => HalfPlaneExample.no_embedded_circle
    (by simp [Complex.ext_iff]; norm_num) ends_segmentArc hC he hcirc

/-- A loop around two punctures cuts out no once-punctured monogon. -/
theorem loop_not_cutsOut : ¬ loopArc.CutsOutOncePuncturedMonogon := by
  rintro ⟨C, hC, e, he, hcirc, hcard⟩
  obtain ⟨b, hb⟩ := ncard_eq_one.1 hcard
  have h := hb ▸ two_inside hC he hcirc
  have h0 : (0 : ℂ) = b := h (Or.inl rfl)
  have h1 : ((-1 / 2 : ℝ) : ℂ) = b := h (Or.inr rfl)
  simp [← h0] at h1

/-- The loop, tagged with notches at the points of `s ⊆ {1}`. -/
def taggedLoop (s : Set ℂ) (hs : s ⊆ {1}) : TaggedArc 𝓘(ℝ, ℂ) crossMarks where
  arc := loopArc
  notched := s
  notched_subset x hx := ⟨ends_loopArc ▸ hs hx, by simp [hs hx |> mem_singleton_iff.1, crossMarks],
    BoundarylessManifold.isInteriorPoint⟩
  not_monogon := loop_not_cutsOut

/-- A loop round two punctures is a tagged arc, and may be notched at its end. -/
theorem exists_tagged_loop :
    ∃ α : TaggedArc 𝓘(ℝ, ℂ) crossMarks, α.arc = loopArc ∧ α.notched = {1} :=
  ⟨taggedLoop {1} Subset.rfl, rfl, rfl⟩

/-- Crossing arcs give tagged arcs which are not compatible, whatever their tags. -/
theorem not_compatible_of_crossing : ∀ α β : TaggedArc 𝓘(ℝ, ℂ) crossMarks,
    α.arc = loopArc → β.arc = segmentArc → ¬ α.Compatible β := fun _ _ hα hβ h =>
  PlanarCrossing.not_compatible (hα ▸ hβ ▸ h.1)

/-- The plain loop and the plain segment are tagged arcs that are not compatible. -/
theorem not_compatible_plain :
    ¬ (taggedLoop ∅ (empty_subset _)).Compatible (taggedSegment ∅ (empty_subset _)) :=
  not_compatible_of_crossing _ _ rfl rfl

/-- The plain and the notched version of the loop are not compatible. -/
theorem not_compatible_loop_versions :
    ¬ (taggedLoop {1} Subset.rfl).Compatible (taggedLoop ∅ (empty_subset _)) :=
  TaggedArc.not_compatible_of_loop rfl ends_loopArc rfl (notMem_empty _)

/-- No tagged triangulation holds the two crossing arcs. -/
theorem taggedTriangulation_crossing {U : Set (TaggedArc 𝓘(ℝ, ℂ) crossMarks)}
    (hU : IsTaggedTriangulation U) (h : taggedLoop ∅ (empty_subset _) ∈ U) :
    taggedSegment ∅ (empty_subset _) ∉ U := fun h' =>
  not_compatible_plain (hU.1 h h' fun he => PlanarCrossing.not_compatible
    (Or.inl (congrArg TaggedArc.arc he)))

/-- The segment from `0` to `1` is an arc. -/
theorem isSimpleArcCurve_unitSegment :
    IsSimpleArcCurve 𝓘(ℝ, ℂ) crossMarks (PlanarCurves.realSegment 0 1) :=
  isSimpleArcCurve_realSegment zero_lt_one (by simp [crossMarks]) (by simp [crossMarks]) fun x hx => by
    simp [crossMarks] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num

/-- Arcs with no common end point tagged plain are compatible when they do not cross. -/
theorem compatible_disjoint : ∀ α β : TaggedArc 𝓘(ℝ, ℂ) crossMarks, α.arc = segmentArc →
    β.arc = Arc.mk (PlanarCurves.realSegment 0 1) isSimpleArcCurve_unitSegment →
    α.Compatible β := by
  intro α β hα hβ
  have hd : ∀ x, x ∈ PlanarCrossing.segment → x ∉ PlanarCurves.realSegment 0 1 := fun x hx hx' => by
    obtain ⟨-, -, h1⟩ := (PlanarCurves.mem_realSegment_iff (by norm_num) x).1 hx
    obtain ⟨-, h2, -⟩ := (PlanarCurves.mem_realSegment_iff zero_lt_one x).1 hx'
    linarith
  refine ⟨Or.inr ⟨PlanarCrossing.segment, _, hα ▸ ⟨isSimpleArcCurve_segment, rfl⟩, hβ ▸ ⟨_, rfl⟩,
    fun x hx => absurd hx.2 (hd x hx.1)⟩, fun _ x hx hx' => ?_, fun he => ?_⟩
  all_goals rw [hα, hβ] at *
  · exact absurd hx'.1 (hd x hx.1)
  · obtain ⟨x, hx⟩ := segmentArc.ends_nonempty
    have hx' := he ▸ hx
    exact absurd hx'.1 (hd x hx.1)

end PlanarExample

namespace DetourExample

open PlanarCurves

/-- Different arcs with both end points in common are tagged alike at both: agreement at one
of them does not suffice. -/
theorem not_compatible_two_detours : ∀ α β : TaggedArc 𝓘(ℝ, ℂ) detourMarks,
    α.arc = Arc.mk _ (isSimpleArcCurve_detour 1 one_ne_zero) →
    β.arc = Arc.mk _ (isSimpleArcCurve_detour (-1) (by norm_num)) →
    0 ∈ α.notched → 0 ∉ β.notched → ¬ α.Compatible β := by
  intro α β hα hβ h0 h0' h
  have hne : α.arc ≠ β.arc := hα ▸ hβ ▸ mk_detour_ne _ _
  refine h0' ((h.2.1 hne 0 (α.notched_subset h0).1 ?_).1 h0)
  rw [hβ]
  exact ⟨⟨0, ⟨0, by simp [segmentPath]⟩, by simp [PlanarCurves.shear, Complex.ext_iff]⟩, by simp [detourMarks]⟩

end DetourExample

namespace SquareExample

open Manifold SquareModel ArcSanity

/-- The square has no puncture. -/
theorem not_isPuncture : ∀ x, ¬ IsPuncture (𝓡∂ 2) marked x := fun x hx =>
  (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x |>.1 hx.2 (marked_subset_boundary hx.1)

/-- No arc of the square cuts out a once-punctured monogon. -/
theorem not_cutsOut : ∀ a : Arc (𝓡∂ 2) marked, ¬ a.CutsOutOncePuncturedMonogon := by
  rintro a ⟨_, hC, _, he, hcirc, _⟩
  rcases arc_eq_diameter a with rfl | rfl
  · exact HalfPlaneExample.no_embedded_circle (fun h => by
      have := congrArg (fun y : Disc => y.val 0) h
      simp [west, east] at this
      norm_num at this) ends_horizontal hC he hcirc
  · exact HalfPlaneExample.no_embedded_circle (fun h => by
      have := congrArg (fun y : Disc => y.val 1) h
      simp [south, north] at this
      norm_num at this) ends_vertical hC he hcirc

/-- A diameter, tagged plain. -/
def taggedDiameter (k : Fin 2) : TaggedArc (𝓡∂ 2) marked where
  arc := diameterArc k
  notched := ∅
  notched_subset := empty_subset _
  not_monogon := not_cutsOut _

/-- Ends on the boundary are plain: every tagged arc of the square is plain. -/
theorem notched_eq_empty : ∀ α : TaggedArc (𝓡∂ 2) marked, α.notched = ∅ := fun α =>
  eq_empty_of_forall_notMem fun x => α.notMem_notched_of_not_puncture (not_isPuncture x)

/-- Without punctures tagged arcs are arcs. -/
theorem arc_bijective : Function.Bijective (TaggedArc.arc : TaggedArc (𝓡∂ 2) marked → _) :=
  ⟨fun α β h => TaggedArc.ext h (by rw [notched_eq_empty, notched_eq_empty]),
    fun a => ⟨⟨a, ∅, empty_subset _, not_cutsOut a⟩, rfl⟩⟩

/-- Without punctures compatibility is that of the arcs. -/
theorem compatible_iff (α β : TaggedArc (𝓡∂ 2) marked) :
    α.Compatible β ↔ α.arc.Compatible β.arc :=
  (TaggedArc.compatible_iff_of_no_puncture not_isPuncture α β).2.1

/-- The square has two tagged arcs, the plain diameters, and they are not compatible. -/
theorem tagged_arcs : (∀ α : TaggedArc (𝓡∂ 2) marked,
      α = taggedDiameter 0 ∨ α = taggedDiameter 1) ∧
    taggedDiameter 0 ≠ taggedDiameter 1 ∧
    ¬ (taggedDiameter 0).Compatible (taggedDiameter 1) :=
  ⟨fun α => (arc_eq_diameter α.arc).imp (fun h => arc_bijective.1 h) (fun h => arc_bijective.1 h),
    fun h => diameterArc_ne (congrArg TaggedArc.arc h),
    fun h => not_compatible_diameters ((compatible_iff _ _).1 h)⟩

/-- Without punctures tagged triangulations are ideal triangulations. -/
theorem isTaggedTriangulation_iff_image (T : Set (TaggedArc (𝓡∂ 2) marked)) :
    IsTaggedTriangulation T ↔ IsIdealTriangulation (TaggedArc.arc '' T) := by
  refine and_congr ?_ ?_
  · rw [arc_bijective.1.injOn.pairwise_image]
    exact forall₅_congr fun α _ β _ _ => compatible_iff α β
  · simp only [arc_bijective.2.forall, forall_mem_image, compatible_iff,
      arc_bijective.1.mem_set_image]

/-- The square has exactly two tagged triangulations, one for each diagonal. -/
theorem isTaggedTriangulation_iff (T : Set (TaggedArc (𝓡∂ 2) marked)) :
    IsTaggedTriangulation T ↔ T = {taggedDiameter 0} ∨ T = {taggedDiameter 1} := by
  rw [isTaggedTriangulation_iff_image, ArcSanity.isIdealTriangulation_iff,
    ← (image_injective.2 arc_bijective.1).eq_iff, ← (image_injective.2 arc_bijective.1).eq_iff,
    image_singleton, image_singleton]
  rfl

end SquareExample

namespace DigonTest

open Manifold DigonModel
open SquareModel (Disc west ext_coords mem_boundary_iff)

/-- The ends of the arc to the puncture. -/
theorem ends_spoke : (arcs 0).ends = {west, centre} := by
  change range spokePath ∩ ↑marked = _
  ext y
  rw [mem_inter_iff, Finset.mem_coe, mem_marked_iff', mem_range_spokePath]
  constructor
  · rintro ⟨⟨-, h0⟩, ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, -⟩⟩
    · exact Or.inr (ext_coords e0 e1)
    · exact Or.inl (ext_coords e0 e1)
    · linarith
  · rintro (rfl | rfl) <;> norm_num [west, centre]

/-- The puncture of the digon. -/
theorem isPuncture_centre : IsPuncture (𝓡∂ 2) marked centre := by
  refine ⟨centre_mem, ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h => ?_⟩
  have := (mem_boundary_iff centre).1 h
  norm_num [centre] at this

/-- The arc to the puncture bounds no monogon. -/
theorem not_cutsOut_spoke' : ¬ (arcs 0).CutsOutOncePuncturedMonogon :=
  fun ⟨_, hC, _, he, hcirc, _⟩ => HalfPlaneExample.no_embedded_circle
    (fun h => by
      have := congrArg (fun y : Disc => y.val 0) h
      norm_num [west, centre] at this) ends_spoke hC he hcirc

/-- The arc to the puncture, plain, and notched at the puncture. -/
def pair : Fin 2 → TaggedArc (𝓡∂ 2) marked :=
  ![⟨arcs 0, ∅, empty_subset _, not_cutsOut_spoke'⟩,
    ⟨arcs 0, {centre}, singleton_subset_iff.2 ⟨by simp [ends_spoke], isPuncture_centre⟩,
      not_cutsOut_spoke'⟩]

/-- The loop around the spoke encloses it and the puncture. -/
theorem isEnclosingLoop_loop : (arcs 1).IsEnclosingLoop (arcs 0) centre :=
  ⟨by simp [ends_spoke], _, _, ⟨_, rfl⟩, ⟨_, rfl⟩, innerDisc, innerDisc_spec.1,
    innerDisc_spec.2.1, innerDisc_spec.2.2.1, innerDisc_spec.2.2.2⟩

/-- In the once-punctured digon, a disc with two marked points on its circle, the spoke tagged
plain and its copy notched at the puncture form a tagged triangulation: every tagged arc
compatible with both is one of them. -/
theorem isTaggedTriangulation_pair : IsTaggedTriangulation (range pair) := by
  classical
  have hwc : west ≠ centre := fun h => by
    have := congrArg (fun y : Disc => y.val 0) h
    norm_num [west, centre] at this
  have h01 : (pair 0).Compatible (pair 1) := ⟨Or.inl rfl, fun h => absurd rfl h,
    fun _ => ⟨west, by simp [pair, ends_spoke], by simp [pair, hwc]⟩⟩
  refine ⟨?_, fun α hα => ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hne | exact h01 | exact h01.symm
  have h0 := hα _ (mem_range_self 0)
  have h1 := hα _ (mem_range_self 1)
  by_cases he : α.arc = arcs 0
  · have hsub : α.notched ⊆ {centre} := fun x hx => by
      have h := (α.notched_subset hx).1
      rw [he, ends_spoke] at h
      refine h.resolve_left fun e => ?_
      have hw := (α.notched_subset hx).2.2
      rw [e] at hw
      exact (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint west |>.1 hw
        ((mem_boundary_iff west).2 (by norm_num [west]))
    rcases subset_singleton_iff_eq.1 hsub with hn | hn
    · exact ⟨0, TaggedArc.ext he.symm hn.symm⟩
    · exact ⟨1, TaggedArc.ext he.symm hn.symm⟩
  -- any other compatible arc misses the puncture, so is compatible with the loop
  have hcentre : centre ∉ α.arc.ends := fun hc => by
    have a := h0.2.1 he centre hc (by simp [pair, ends_spoke])
    have b := h1.2.1 he centre hc (by simp [pair, ends_spoke])
    simp [pair] at a b
    exact a b
  exfalso
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, T, -, -, -⟩ := realisation.exists_isPositiveLift
  have := T.isFareyAction
  obtain ⟨q, hq, b, v, g, hbq, hg, horb, ha, hl⟩ :=
    isLoopAround_of_isEnclosingLoop T isEnclosingLoop_loop
  obtain ⟨hia, hsa⟩ := FareySet.ArcOrbit.isSimplePair_of_mk_eq ha.symm
  obtain ⟨hil, hsl⟩ := FareySet.ArcOrbit.isSimplePair_of_mk_eq hl.symm
  have ea : arcOrbit T (arcs 0) = FareySet.ArcOrbit.mk _ hia hsa := Subtype.ext ha
  have el : arcOrbit T (arcs 1) = FareySet.ArcOrbit.mk _ hil hsl := Subtype.ext hl
  obtain ⟨s, hi, hs, ec⟩ := (arcOrbit T α.arc).exists_mk
  induction s using Sym2.ind with
  | _ x y =>
    have hcl : α.arc.Compatible (arcs 1) := by
      rw [← compatible_arcOrbit_iff T, el, ← ec, FareySet.ArcOrbit.compatible_mk_iff,
        hg.pairCompatible_loop_iff hsa.2 horb hs]
      have hca : α.arc.Compatible (arcs 0) := h0.1
      rw [← compatible_arcOrbit_iff T, ea, ← ec, FareySet.ArcOrbit.compatible_mk_iff] at hca
      have hbn : q ∉ (arcOrbit T α.arc).ends := fun h => hcentre (by
        rw [ends_eq_image_markedPoint T, ← hq]
        exact mem_image_of_mem _ h)
      rw [← ec, FareySet.ArcOrbit.ends_mk, ← hbq] at hbn
      simp only [mem_insert_iff, mem_singleton_iff, FareySet.CuspOrbit.mk_eq_mk_iff, not_or,
        not_exists] at hbn
      exact Or.inr ⟨hca, fun k => ⟨fun e => hbn.1 k⁻¹ (inv_smul_eq_iff.2 e.symm),
        fun e => hbn.2 k⁻¹ (inv_smul_eq_iff.2 e.symm)⟩⟩
    obtain ⟨i, hi'⟩ := realisation.isIdealTriangulation.2.2 α.arc (by
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact h0.1
      · exact hcl)
    fin_cases i
    · exact he hi'.symm
    · exact α.not_monogon (hi' ▸ ⟨_, ⟨_, rfl⟩, innerDisc, innerDisc_spec.1, innerDisc_spec.2.1,
        by rw [innerDisc_spec.2.2.2, ncard_singleton]⟩)

end DigonTest

namespace HalfLineExample

/-- The segment cuts out no once-punctured monogon. -/
theorem not_cutsOut : ¬ segmentArc.CutsOutOncePuncturedMonogon := fun h => by
  obtain ⟨b, hb, hb'⟩ := h.exists_puncture
  rw [ends_segmentArc] at hb'
  exact hb' (mem_M.1 hb)

/-- The plain segment. -/
def plain : TaggedArc (𝓡∂ 1) M := ⟨segmentArc, ∅, empty_subset _, not_cutsOut⟩

/-- The segment notched at the puncture. -/
def atPuncture : TaggedArc (𝓡∂ 1) M :=
  ⟨segmentArc, {u}, fun _ hx => hx ▸ ⟨ends_segmentArc ▸ Or.inr rfl, isPuncture_u⟩, not_cutsOut⟩

/-- The end on the boundary is plain, so there are two tagged arcs. -/
theorem two_tagged_arcs : (∀ α : TaggedArc (𝓡∂ 1) M, o ∉ α.notched) ∧
    (∀ α, α = plain ∨ α = atPuncture) ∧ plain ≠ atPuncture := by
  refine ⟨fun α => α.notMem_notched_of_not_puncture not_isPuncture_o, fun α => ?_,
    fun h => (singleton_ne_empty u) (congrArg TaggedArc.notched h).symm⟩
  have hsub : α.notched ⊆ {u} := fun x hx => by
    have h := (α.notched_subset hx).1
    rw [arc_eq α.arc, ends_segmentArc] at h
    exact h.resolve_left fun e => α.notMem_notched_of_not_puncture not_isPuncture_o (e ▸ hx)
  exact (subset_singleton_iff_eq.1 hsub).imp (fun h => TaggedArc.ext (arc_eq _) h)
    (fun h => TaggedArc.ext (arc_eq _) h)

/-- An end on the boundary is never notched. -/
theorem boundary_end_plain : ∀ α : TaggedArc (𝓡∂ 1) M, o ∉ α.notched := two_tagged_arcs.1

/-- The plain segment and its notched copy form the only tagged triangulation. -/
theorem isTaggedTriangulation_iff (T : Set (TaggedArc (𝓡∂ 1) M)) :
    IsTaggedTriangulation T ↔ T = {plain, atPuncture} := by
  have hc : ∀ α β : TaggedArc (𝓡∂ 1) M, α.Compatible β := fun α β =>
    ⟨Or.inl ((arc_eq _).trans (arc_eq _).symm),
      fun h => absurd ((arc_eq _).trans (arc_eq _).symm) h,
      fun _ => ⟨o, by rw [arc_eq α.arc, ends_segmentArc]; exact Or.inl rfl,
        by simp [two_tagged_arcs.1 α, two_tagged_arcs.1 β]⟩⟩
  refine ⟨fun h => eq_of_subset_of_subset (fun α _ => two_tagged_arcs.2.1 α)
    fun α _ => h.2 α fun β _ => hc α β, ?_⟩
  rintro rfl
  exact ⟨fun α _ β _ _ => hc α β, fun α _ => two_tagged_arcs.2.1 α⟩

/-- Maximality counts tags: the plain segment alone, though it has the only arc, is no tagged
triangulation. -/
theorem not_isTaggedTriangulation_plain : ∀ α : TaggedArc (𝓡∂ 1) M,
    ¬ IsTaggedTriangulation {α} := fun α h =>
  two_tagged_arcs.2.2 <|
    have h' := (isTaggedTriangulation_iff _).1 h
    (mem_singleton_iff.1 (h' ▸ Or.inl rfl : plain ∈ ({α} : Set _))).trans
      (mem_singleton_iff.1 (h' ▸ Or.inr rfl : atPuncture ∈ ({α} : Set _))).symm

end HalfLineExample

end

end MarkedSurface
