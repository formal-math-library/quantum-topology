/-
The sides of a piece among the colours of a banded list.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.CodeColours
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.CodePieces
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscPieces
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.PathHom
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ListedGroup.Loops

/-!
# The sides of a piece in the banded list

The edges of the sides of a component of the list are edges of the sides of the banded list, so
they run in the colours, and what a component has of a colour lies on its sides.  So every path
between labels on the sides of a component is homotopic there to one inside a colour.

## Main definitions

* `LowDimensionalTopology.DiscDatum.pieceAt`, `LowDimensionalTopology.DiscDatum.bandedInput`: a component, and the
  banded list as an input.
* `LowDimensionalTopology.DiscDatum.pieceToBanded`: a component in the banded space.

## Main results

* `LowDimensionalTopology.DiscDatum.sameMember_bandedSides`: edges of sides stay edges of sides.
* `LowDimensionalTopology.DiscDatum.mem_sides_of_mem_bandedSides`: what is left of the sides.
* `LowDimensionalTopology.DiscDatum.exists_homotopic_in_colour`: paths of the sides in the colours.
-/

open Set Topology AbstractSimplicialComplex
open LowDimensionalTopology.ListedGroup
open Manifold3 (tetrahedraSpace IsTetrahedronList)
open NormalSurfaces (tetraList sortLabels mem_sortLabels)
open NormalSurfaces.Conjugacy (walkVal)
open NormalSurfaces.Haken (componentList memberFace mem_componentList_iff mem_of_mem_componentList
  sharesLabel_iff isTetrahedronList_componentList)

noncomputable section

namespace LowDimensionalTopology

/-- A path between labels is homotopic to one along straight steps. -/
theorem exists_homotopic_steps {c : ℕ × List (List ℕ)} {a b : ℕ} {ha : SameMember c a a}
    {hb : SameMember c b b} (γ : Path (labelVertex ha) (labelVertex hb)) :
    ∃ η : Path (labelVertex ha) (labelVertex hb), γ.Homotopic η ∧
      ∀ t, ∃ x y, ∃ h : SameMember c x y, ∃ s, η t = stepPath h s := by
  obtain ⟨l, hl, hlv⟩ := exists_walk_of_path γ
  suffices h : ∀ {a b : ℕ} {l : List ℕ} (hl : isWalk c a b l) (ha : SameMember c a a)
      (hb : SameMember c b b), ∃ η : Path (labelVertex ha) (labelVertex hb),
        (labelTransport c).toFun η = walkVal (stepVal c) l ∧
        ∀ t, ∃ x y, ∃ h : SameMember c x y, ∃ s, η t = stepPath h s by
    obtain ⟨η, hη, hs⟩ := h hl ha hb
    exact ⟨η, homotopic_iff_labelTransport.2 (hlv.trans hη.symm), hs⟩
  intro a b l hl
  induction hl using walk_induction with
  | base hb =>
    exact fun ha hb => ⟨Path.refl _, (labelTransport c).map_refl _,
      fun t => ⟨_, _, ha, 0, Subtype.ext (by simp [coe_labelVertex])⟩⟩
  | step a x r ha hax hr ih =>
    intro _ hb
    obtain ⟨η, hη, hs⟩ := ih hax.right hb
    refine ⟨(stepPath hax).trans η, ?_, fun t => ?_⟩
    · rw [(labelTransport c).map_trans, labelTransport_stepPath, hη, walkVal]
    · rw [Path.trans_apply]
      split_ifs
      exacts [⟨a, x, hax, _, rfl⟩, hs _]

namespace DiscDatum

/-- The component of a member among the tetrahedra of the list. -/
abbrev pieceAt (D : DiscDatum) (r : List ℕ) : ℕ × List (List ℕ) :=
  componentList (D.1.1, tetraList D.1) r

/-- The banded list with its signs and the colours. -/
abbrev bandedInput (D : DiscDatum) : PieceInput := (bandedList D, D.2.2.1, colours D)

variable {D : DiscDatum} (hP : IsTetrahedronList D.1) {r : List ℕ}

/-- A component in the banded space. -/
def pieceToBanded (hr : r ∈ tetraList D.1) :
    C(tetrahedraSpace (pieceAt D r), tetrahedraSpace (bandedList D)) :=
  ⟨Set.inclusion (piece_subset_bandedList hP hr), continuous_inclusion _⟩

include hP

theorem isTetrahedronList_pieceAt (hr : r ∈ tetraList D.1) : IsTetrahedronList (pieceAt D r) :=
  isTetrahedronList_componentList (isTetrahedronList_tetraList hP) hr

omit hP in
/-- A tetrahedron of the list with a label of a component is in it. -/
theorem mem_pieceAt_of_label (hr : r ∈ tetraList D.1) {l m : List ℕ}
    (hl : l ∈ (pieceAt D r).2) (hm : m ∈ tetraList D.1) {x : ℕ} (hxl : x ∈ l) (hxm : x ∈ m) :
    m ∈ (pieceAt D r).2 :=
  (mem_componentList_iff (d := (D.1.1, tetraList D.1)) hr).2
    (((mem_componentList_iff (d := (D.1.1, tetraList D.1)) hr).1 hl).tail
      ⟨hm, sharesLabel_iff.2 ⟨x, hxl, hxm⟩⟩)

variable (hB : isBands D.1 D.2.1 = true)
include hB

/-- A side of a component off the bands is a side of the banded list. -/
theorem mem_bandedSides_of_not_subset (hr : r ∈ tetraList D.1) {u : List ℕ}
    (hu : u ∈ sideList (pieceAt D r)) (hout : ∀ q ∈ D.2.1, ¬ u ⊆ q) :
    u ∈ sideList (bandedList D) := by
  obtain ⟨hinc, h3, hle, h1⟩ := (mem_sideList_iff (isTetrahedronList_pieceAt hP hr)).1 hu
  obtain ⟨k, hk, huk⟩ := exists_superset_of_mem_sideList hu
  refine (mem_sideList_iff (isTetrahedronList_bandedList hP hB)).2 ⟨hinc, h3, hle, ?_⟩
  rw [membersOver_bandedList hB hout,
    ← membersOver_piece hP hr hk huk (by rintro rfl; simp at h3)]
  exact h1

/-- Two corners of one tetrahedron of a prism are in a common side of the banded list. -/
theorem exists_side_of_prism {q : List ℕ} (hq : q ∈ D.2.1) {x y : ℕ}
    (h : ∃ t ∈ prism q, x ∈ t ∧ y ∈ t) :
    ∃ u ∈ sideList (bandedList D), x ∈ u ∧ y ∈ u := by
  have hR := isTetrahedronList_bandedList hP hB
  obtain ⟨a, b, e, a', b', e', rfl, hnd⟩ := exists_eq_of_mem_bands hB hq
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have side : ∀ (w t : List ℕ), w.Nodup → w.length = 3 → t ∈ prism [a, b, e, a', b', e'] →
      w ⊆ t → (∀ t' ∈ prism [a, b, e, a', b', e'], w ⊆ t' → t' = t) →
      (∃ z ∈ w, z ∈ [a, b, e]) → (∃ z ∈ w, z ∈ [a', b', e']) → x ∈ w → y ∈ w →
      ∃ u ∈ sideList (bandedList D), x ∈ u ∧ y ∈ u := fun w t hw h3 ht hwt honly h1 h2 hxw hyw =>
    have hm : ∀ z ∈ w, z ∈ sortLabels D.1.1 w := fun z hz => mem_sortLabels.2
      ⟨((hR t (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hq, ht⟩))).2.2 z (hwt hz)).2, hz⟩
    ⟨_, sortLabels_mem_sideList hP hB hq hw h3 ht hwt honly (by simpa using h1)
      (by simpa using h2), hm x hxw, hm y hyw⟩
  have h' : x ∈ [a, b, b'] ∧ y ∈ [a, b, b'] ∨ x ∈ [b, e, e'] ∧ y ∈ [b, e, e'] ∨
      x ∈ [a, e, e'] ∧ y ∈ [a, e, e'] ∨ x ∈ [a, a', b'] ∧ y ∈ [a, a', b'] ∨
      x ∈ [b, b', e'] ∧ y ∈ [b, b', e'] ∨ x ∈ [a, a', e'] ∧ y ∈ [a, a', e'] := by
    obtain ⟨t, ht, hxt, hyt⟩ := h
    simp [prism] at ht
    rcases ht with rfl | rfl | rfl <;> simp at hxt hyt <;>
      rcases hxt with rfl | rfl | rfl | rfl <;> rcases hyt with rfl | rfl | rfl | rfl <;> simp
  rcases h' with h | h | h | h | h | h
  · exact side [a, b, b'] [a, b, b', e'] (by simp [hnd]) rfl (by simp [prism]) (by simp)
      (by simp [prism, hnd, eq_comm]) (by simp) (by simp) h.1 h.2
  · exact side [b, e, e'] [a, b, e, e'] (by simp [hnd]) rfl (by simp [prism]) (by simp)
      (by simp [prism, hnd, eq_comm]) (by simp) (by simp) h.1 h.2
  · exact side [a, e, e'] [a, b, e, e'] (by simp [hnd]) rfl (by simp [prism]) (by simp)
      (by simp [prism, hnd, eq_comm]) (by simp) (by simp) h.1 h.2
  · exact side [a, a', b'] [a, a', b', e'] (by simp [hnd]) rfl (by simp [prism]) (by simp)
      (by simp [prism, hnd, eq_comm]) (by simp) (by simp) h.1 h.2
  · exact side [b, b', e'] [a, b, b', e'] (by simp [hnd]) rfl (by simp [prism]) (by simp)
      (by simp [prism, hnd, eq_comm]) (by simp) (by simp) h.1 h.2
  · exact side [a, a', e'] [a, a', b', e'] (by simp [hnd]) rfl (by simp [prism]) (by simp)
      (by simp [prism, hnd, eq_comm]) (by simp) (by simp) h.1 h.2

/-- **Labels in a side of a component are in a side of the banded list.** -/
theorem sameMember_bandedSides (hr : r ∈ tetraList D.1) {x y : ℕ}
    (h : SameMember (D.1.1, sideList (pieceAt D r)) x y) :
    SameMember (D.1.1, sideList (bandedList D)) x y := by
  obtain ⟨hx, hy, u, hu, hxu, hyu⟩ := h
  by_cases hq : ∃ q ∈ D.2.1, u ⊆ q
  · obtain ⟨q, hq, huq⟩ := hq
    obtain ⟨k, hk, huk⟩ := exists_superset_of_mem_sideList hu
    have hkT : k ∈ tetraList D.1 := mem_of_mem_componentList (d := (D.1.1, tetraList D.1)) hr hk
    have hend : ∀ {z}, z ∈ u → z ∈ q.take 3 ∨ z ∈ q.drop 3 := fun {z} hz => by
      rw [← List.mem_append, List.take_append_drop]
      exact huq hz
    suffices hxy : ∃ v ∈ sideList (bandedList D), x ∈ v ∧ y ∈ v from
      let ⟨v, hv, hxv, hyv⟩ := hxy
      ⟨hx, hy, v, hv, hxv, hyv⟩
    refine exists_side_of_prism hP hB hq ?_
    obtain ⟨a, b, e, a', b', e', rfl, -⟩ := exists_eq_of_mem_bands hB hq
    rcases hend hxu with h1 | h1 <;> rcases hend hyu with h2 | h2
    · exact ⟨[a, b, e, e'], by simp [prism], by aesop, by aesop⟩
    · exact (false_of_two_ends hP hB hq hkT (huk hxu) (huk hyu) h1 h2).elim
    · exact (false_of_two_ends hP hB hq hkT (huk hyu) (huk hxu) h2 h1).elim
    · exact ⟨[a, a', b', e'], by simp [prism], by aesop, by aesop⟩
  · push Not at hq
    exact ⟨hx, hy, u, mem_bandedSides_of_not_subset hP hB hr hu hq, hxu, hyu⟩

/-- **What a component has of the sides of the banded list lies on its sides.** -/
theorem mem_sides_of_mem_bandedSides (hr : r ∈ tetraList D.1) {p : Fin (D.1.1 + 1) → ℝ}
    (hp : p ∈ tetrahedraSpace (pieceAt D r))
    (hpR : p ∈ tetrahedraSpace (D.1.1, sideList (bandedList D))) :
    p ∈ tetrahedraSpace (D.1.1, sideList (pieceAt D r)) := by
  have hR := isTetrahedronList_bandedList hP hB
  obtain ⟨l, hl, -, hlsupp⟩ := exists_closedFace_of_mem hp
  obtain ⟨u, hu, hpu, husupp⟩ := exists_closedFace_of_mem hpR
  obtain ⟨v₀, hv₀⟩ := exists_ne_zero_of_mem_closedFace (d := (D.1.1, sideList (bandedList D))) hpu
  have hlT : l ∈ tetraList D.1 := mem_of_mem_componentList (d := (D.1.1, tetraList D.1)) hr hl
  obtain ⟨hinc, h3, hle, h1⟩ := (mem_sideList_iff hR).1 hu
  obtain ⟨m, hm⟩ := Finset.card_eq_one.1 h1
  obtain ⟨hmR, hum⟩ := mem_membersOver.1 (hm.ge (Finset.mem_singleton_self m))
  -- a side of the component with the labels of the point
  suffices h : ∃ u' ∈ sideList (pieceAt D r), ∀ v : Fin (D.1.1 + 1), p v ≠ 0 → (v : ℕ) ∈ u' by
    obtain ⟨u', hu', hsupp⟩ := h
    exact NormalSurfaces.Haken.mem_tetrahedraSpace_iff.2 ⟨u', hu', hpu.1, fun v hv => by
      by_contra hne
      exact hv (Finset.mem_filter.2 ⟨Finset.mem_univ _, hsupp v hne⟩)⟩
  rcases mem_tetraList_bandedList.1 hmR with hmP | ⟨q, hq, t, ht, rfl⟩
  · -- a side on a tetrahedron of the list
    have hme : m ∈ (pieceAt D r).2 :=
      mem_pieceAt_of_label hr hl hmP (hlsupp _ hv₀) (hum (husupp _ hv₀))
    refine ⟨u, (mem_sideList_iff (isTetrahedronList_pieceAt hP hr)).2 ⟨hinc, h3, hle, ?_⟩, husupp⟩
    rw [membersOver_piece hP hr hme hum (by rintro rfl; simp at h3)]
    refine Finset.card_eq_one.2 ⟨m, Finset.eq_singleton_iff_unique_mem.2
      ⟨mem_membersOver.2 ⟨hmP, hum⟩, fun x hx => ?_⟩⟩
    obtain ⟨hxP, hux⟩ := mem_membersOver.1 hx
    exact Finset.mem_singleton.1
      (hm.le (mem_membersOver.2 ⟨mem_tetraList_bandedList.2 (.inl hxP), hux⟩))
  · -- a side on a band: the labels of the point are in one end
    have hin : ∀ v : Fin (D.1.1 + 1), p v ≠ 0 → (v : ℕ) ∈ q := fun v hv =>
      subset_of_mem_prism hB hq ht (mem_sortLabels.1 (hum (husupp v hv))).2
    obtain ⟨t', ht', hsub⟩ : ∃ t' ∈ endTriangles D.2.1,
        ∀ v : Fin (D.1.1 + 1), p v ≠ 0 → (v : ℕ) ∈ t' := by
      have hcases : ∀ v : Fin (D.1.1 + 1), p v ≠ 0 → (v : ℕ) ∈ q.take 3 ∨ (v : ℕ) ∈ q.drop 3 :=
        fun v hv => by
          rw [← List.mem_append, List.take_append_drop]
          exact hin v hv
      obtain ⟨a, b, e, a', b', e', rfl, -⟩ := exists_eq_of_mem_bands hB hq
      rcases hcases v₀ hv₀ with h0 | h0
      · refine ⟨[a, b, e], List.mem_flatMap.2 ⟨_, hq, by simp⟩, fun v hv =>
          (hcases v hv).resolve_right fun h => ?_⟩
        exact false_of_two_ends hP hB hq hlT (hlsupp _ hv₀) (hlsupp v hv) h0 h
      · refine ⟨[a', b', e'], List.mem_flatMap.2 ⟨_, hq, by simp⟩, fun v hv =>
          (hcases v hv).resolve_left fun h => ?_⟩
        exact false_of_two_ends hP hB hq hlT (hlsupp v hv) (hlsupp _ hv₀) h h0
    obtain ⟨u', hu', he⟩ := exists_side_of_mem_endTriangles hP hB ht'
    obtain ⟨hinc', h3', hle', h1'⟩ := (mem_sideList_iff hP).1 hu'
    obtain ⟨m', hm'⟩ := Finset.card_eq_one.1 h1'
    obtain ⟨hm'P, hum'⟩ := mem_membersOver.1 (hm'.ge (Finset.mem_singleton_self m'))
    refine ⟨u', (mem_sideList_iff (isTetrahedronList_pieceAt hP hr)).2 ⟨hinc', h3', hle', ?_⟩,
      fun v hv => (he _).2 (hsub v hv)⟩
    rw [membersOver_piece hP hr
      (mem_pieceAt_of_label hr hl hm'P (hlsupp _ hv₀) (hum' ((he _).2 (hsub _ hv₀)))) hum'
      (by rintro rfl; simp at h3')]
    exact h1'

omit hP hB in
/-- A label on the sides of the banded list has a listed colour. -/
theorem exists_colour_of_sameMember {v : ℕ}
    (hv : SameMember (D.1.1, sideList (bandedList D)) v v) :
    ∃ b : Fin (colourComponents D).length, (colours D).getD v 0 = b := by
  obtain ⟨hle, -, u, hu, hvu, -⟩ := hv
  obtain ⟨r', hr', he⟩ := exists_componentStart_eq (d := (D.1.1, sideList (bandedList D))) hu
  obtain ⟨j, hj, hja⟩ := List.mem_iff_getElem.1 (List.mem_map_of_mem
    (f := componentList (D.1.1, sideList (bandedList D))) hr')
  refine ⟨⟨j, hj⟩, colours_getD_eq (D := D) (a := ⟨j, hj⟩) hle (u := u) ?_ hvu⟩
  refine Eq.mpr (congrArg (fun e => u ∈ Prod.snd e) (hja.trans he)) ?_
  exact (mem_componentList_iff hu).2 .refl

omit hP in
/-- Labels joined on the sides of a component have one colour. -/
theorem colours_eq_of_isWalk (hP : IsTetrahedronList D.1) (hr : r ∈ tetraList D.1) {x y : ℕ}
    {l : List ℕ} (h : isWalk (D.1.1, sideList (pieceAt D r)) x y l) :
    (colours D).getD x 0 = (colours D).getD y 0 := by
  induction h using walk_induction with
  | base hb => rfl
  | step a z w ha haz hw ih =>
    obtain ⟨-, -, u, hu, hau, hzu⟩ := haz
    exact (colours_side hP hB hr hu hau hzu).trans ih

/-- A straight step of the sides of a component runs in the colour of its labels. -/
theorem stepPath_mem_colourSet (hr : r ∈ tetraList D.1) {x y : ℕ}
    (h : SameMember (D.1.1, sideList (pieceAt D r)) x y) {b : Fin (colourComponents D).length}
    (hb : (colours D).getD x 0 = b) {p : tetrahedraSpace (bandedList D)} {s : unitInterval}
    (hp : (p.1 : Fin (D.1.1 + 1) → ℝ) = (stepPath h s).1) : p ∈ colourSet D b := by
  rw [coe_stepPath] at hp
  have hmem := (stepPath (sameMember_bandedSides hP hB hr h) s).2
  rw [coe_stepPath, ← hp] at hmem
  refine ⟨hmem, fun v hv => ?_⟩
  rw [hp] at hv
  obtain ⟨-, -, u, hu, hxu, hyu⟩ := id h
  have hxy : (colours D).getD y 0 = b := (colours_side hP hB hr hu hyu hxu).trans hb
  simp only [Pi.add_apply, Pi.smul_apply, NormalSurfaces.Conjugacy.labelPoint] at hv
  by_cases h1 : (v : ℕ) = x
  · rw [h1, hb]
  · by_cases h2 : (v : ℕ) = y
    · rw [h2, hxy]
    · simp [h1, h2] at hv

/-- **Paths on the sides of a component between labels can be taken in the colours.** -/
theorem exists_homotopic_in_colour (hr : r ∈ tetraList D.1) {x y : ℕ}
    {hx : SameMember (D.1.1, sideList (pieceAt D r)) x x}
    {hy : SameMember (D.1.1, sideList (pieceAt D r)) y y}
    {b : Fin (colourComponents D).length} (hb : (colours D).getD x 0 = b)
    (γ : Path (labelVertex hx) (labelVertex hy)) :
    ∃ η : Path (labelVertex hx) (labelVertex hy), γ.Homotopic η ∧
      ∀ (t : unitInterval) (p : tetrahedraSpace (bandedList D)),
        (p.1 : Fin (D.1.1 + 1) → ℝ) = (η t).1 → p ∈ colourSet D b := by
  obtain ⟨η, hη, hs⟩ := exists_homotopic_steps γ
  refine ⟨η, hη, fun t p hp => ?_⟩
  obtain ⟨z, w, hzw, s, hst⟩ := hs t
  refine stepPath_mem_colourSet hP hB hr hzw ?_ (hp.trans (congrArg Subtype.val hst))
  have hj : Joined (labelVertex hx) (labelVertex hzw.left) :=
    Joined.trans ⟨(η.subpath 0 t).cast η.source.symm hst.symm⟩
      ⟨((stepPath hzw).subpath s 0).cast rfl (stepPath hzw).source.symm⟩
  obtain ⟨l, hl⟩ := (joined_iff_exists_walk hx hzw.left).1 hj
  exact (colours_eq_of_isWalk hB hP hr hl).symm.trans hb

end DiscDatum

end LowDimensionalTopology

end
