import Canon.Other.Proofs.Lemmas.Knot.Flyping.Realisation.Faces

/-!
# Where two faces of one colour of a layout meet

The surfaces over two regions share no vertex over a point away from the crossings unless a drawn
side separates the regions there, and then their colours differ. So two faces of one colour meet
only in the points above and below the crossings at which both have a corner.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.whiteFace_meet`,
  `Canon.UnorientedDiagram.Layout.IsValid.blackFace_meet`.
-/

namespace Canon.UnorientedDiagram.Layout

open Finset TriangleSurface Canon.Flyping

variable {D : UnorientedDiagram} {P : D.Layout}

/-- A vertex of the surface over a region is a middle vertex or lies over a corner of a square of
the region. -/
theorem hub_or_corner_of_mem_vertices {r : ℤ × ℤ} {x : Spot D}
    (hx : x ∈ vertices (P.regionTriangles r)) : (∃ u, x = hub D u ∧ P.SameRegion u r) ∨
      ∃ q, ¬x.IsHub ∧ P.SameRegion (squareAt (P.spotFoot x) q) r := by
  obtain ⟨t, ht, hxt⟩ := mem_vertices.1 hx
  simp only [regionTriangles, mem_union, mem_image, mem_filter, mem_univ, true_and] at ht
  rcases ht with ⟨a, ⟨-, hr⟩, rfl⟩ | ⟨k, hr, rfl⟩
  · simp only [sideTriangle, mem_insert, mem_singleton] at hxt
    rcases hxt with rfl | rfl | rfl
    · exact .inl ⟨a.1, rfl, hr⟩
    · exact .inr ⟨a.2, not_isHub_spotAt _ _, by rwa [spotFoot_spotAt, squareAt_cornerPoint]⟩
    · exact .inr ⟨a.2 + 1, not_isHub_spotAt _ _, by rwa [spotFoot_spotAt, squareAt_cornerPoint]⟩
  · simp only [wallTriangle, mem_insert, mem_singleton] at hxt
    rcases hxt with rfl | rfl | rfl
    exacts [.inl ⟨_, rfl, hr⟩, .inr ⟨k.2, id, hr⟩, .inr ⟨k.2, id, hr⟩]

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- Two regions with no drawn side between them share only vertices above and below crossings at
which both have a corner. -/
theorem crossing_of_mem_vertices {s s' : ℤ × ℤ} (hne : ¬P.SameRegion s s')
    (hcol : ∀ v d, P.IsSide v d → ¬(P.SameRegion (squareAt v d) s ∧
      P.SameRegion (squareAt v (d - 1)) s'))
    {x : Spot D} (hx : x ∈ vertices (P.regionTriangles s))
    (hx' : x ∈ vertices (P.regionTriangles s')) :
    ∃ c, (x = .over c ∨ x = .under c) ∧
      (∃ q, P.SameRegion (squareAt (P.crossingPoint c) q) s) ∧
      ∃ q, P.SameRegion (squareAt (P.crossingPoint c) q) s' := by
  rcases hub_or_corner_of_mem_vertices hx with ⟨u, rfl, hu⟩ | ⟨q, hh, hq⟩ <;>
    rcases hub_or_corner_of_mem_vertices hx' with ⟨u', e, hu'⟩ | ⟨q', hh', hq'⟩
  · exact absurd (hu.symm.trans ((hP.sameRegion_of_hub_eq e).trans hu')) hne
  · exact absurd (isHub_hub u) hh'
  · exact absurd (e ▸ isHub_hub u') hh
  rcases x with v | _ | _ | c | c
  rotate_left
  · exact absurd trivial hh
  · exact absurd trivial hh
  · exact ⟨c, .inl rfl, ⟨q, hq⟩, q', hq'⟩
  · exact ⟨c, .inr rfl, ⟨q, hq⟩, q', hq'⟩
  · simp only [spotFoot] at hq hq'
    exfalso
    rcases hP.sides_cases v with hno | ⟨a, b, hab, hg⟩ | ⟨c, rfl⟩
    · exact hne (hq.symm.trans ((sameRegion_of_forall_not_isSide hno q q').trans hq'))
    · have ha := (hg a).2 (.inl rfl)
      have hb := (hg b).2 (.inr rfl)
      have tq := (sameRegion_tag (P := P) v q).symm.trans hq
      have tq' := (sameRegion_tag (P := P) v q').symm.trans hq'
      rcases (hg _).1 (isSide_tag (P := P) (q := q) ⟨a, ha⟩) with e | e <;>
        rcases (hg _).1 (isSide_tag (P := P) (q := q') ⟨a, ha⟩) with e' | e' <;>
        rw [e] at tq <;> rw [e'] at tq'
      · exact hne (tq.symm.trans tq')
      · exact hcol v a ha ⟨tq, (sameRegion_turn hab fun k hk => (hg k).1 hk).trans tq'⟩
      · exact hcol v b hb
          ⟨tq, (sameRegion_turn hab.symm fun k hk => ((hg k).1 hk).symm).trans tq'⟩
      · exact hne (tq.symm.trans tq')
    · -- the vertex over a crossing is above or below it
      rcases hub_or_corner_of_mem_vertices hx with ⟨u, e, -⟩ | -
      · exact hh (e ▸ isHub_hub u)
      obtain ⟨t, ht, hxt⟩ := mem_vertices.1 hx
      rcases mem_union.1 (regionTriangles_subset _ ht) with ht | ht
      · obtain ⟨a, -, rfl⟩ := mem_image.1 ht
        simp only [sideTriangle, mem_insert, mem_singleton] at hxt
        rcases hxt with e | e | e
        · exact hh (e ▸ isHub_hub _)
        all_goals
          have := congrArg P.spotFoot e
          rw [spotFoot_spotAt, spotFoot] at this
          rw [← this] at e
          exact hP.spotAt_ne_point c _ e.symm
      · obtain ⟨k, -, rfl⟩ := mem_image.1 ht
        simp only [wallTriangle, mem_insert, mem_singleton, reduceCtorEq, or_false] at hxt
        exact hh (hxt ▸ isHub_hub _)

variable (h : D.IsAlternating) (hsph : (Frame.ofDiagram h).IsSpherical)
include hsph

/-- **Two white faces meet only above and below crossings at which both have a corner.** -/
theorem whiteFace_meet {k l : Fin D.numCrossings × Bool} {x : Spot D}
    (hx : x ∈ vertices (P.whiteFace k)) (hx' : x ∈ vertices (P.whiteFace l)) :
    Relation.EqvGen (fun a b => (Frame.ofDiagram h).whiteNext a = b) k l ∨
      ∃ c, (x = .over c ∨ x = .under c) ∧
        (∃ b, Relation.EqvGen (fun a b => (Frame.ofDiagram h).whiteNext a = b) k (c, b)) ∧
        ∃ b, Relation.EqvGen (fun a b => (Frame.ofDiagram h).whiteNext a = b) l (c, b) := by
  by_cases hkl : P.SameRegion (P.whiteSquare k) (P.whiteSquare l)
  · exact .inl ((hP.sameRegion_whiteSquare_iff h hsph).1 hkl)
  obtain ⟨c, hxc, ⟨q, hq⟩, q', hq'⟩ := hP.crossing_of_mem_vertices hkl (fun v d hs ⟨g, g'⟩ => by
    rcases hP.hasCorners_of_isSide hs with ⟨-, m, hm⟩ | ⟨⟨m, hm⟩, -⟩
    · exact hP.not_sameRegion_white_black h hsph _ _ (g'.symm.trans hm)
    · exact hP.not_sameRegion_white_black h hsph _ _ (g.symm.trans hm)) hx hx'
  have corner : ∀ {q m}, P.SameRegion (squareAt (P.crossingPoint c) q) (P.whiteSquare m) →
      ∃ b, Relation.EqvGen (fun a b => (Frame.ofDiagram h).whiteNext a = b) m (c, b) := by
    intro q m g
    have e : squareAt (P.crossingPoint c) q = P.sectorSquare (c, q + P.first c + 2) := by
      simp only [sectorSquare, armDirection]
      rw [show q + P.first c + 2 - P.first c + 2 = q by omega]
    rw [e] at g
    generalize q + P.first c + 2 = s at g
    fin_cases s
    exacts [absurd g.symm (hP.not_sameRegion_white_black h hsph m (c, false)),
      ⟨true, (hP.sameRegion_whiteSquare_iff h hsph).1 g.symm⟩,
      absurd g.symm (hP.not_sameRegion_white_black h hsph m (c, true)),
      ⟨false, (hP.sameRegion_whiteSquare_iff h hsph).1 g.symm⟩]
  exact .inr ⟨c, hxc, corner hq, corner hq'⟩

/-- **Two black faces meet only above and below crossings at which both have a corner.** -/
theorem blackFace_meet {k l : Fin D.numCrossings × Bool} {x : Spot D}
    (hx : x ∈ vertices (P.blackFace k)) (hx' : x ∈ vertices (P.blackFace l)) :
    Relation.EqvGen (fun a b => (Frame.ofDiagram h).under a = b) k l ∨
      ∃ c, (x = .over c ∨ x = .under c) ∧
        (∃ b, Relation.EqvGen (fun a b => (Frame.ofDiagram h).under a = b) k (c, b)) ∧
        ∃ b, Relation.EqvGen (fun a b => (Frame.ofDiagram h).under a = b) l (c, b) := by
  by_cases hkl : P.SameRegion (P.blackSquare k) (P.blackSquare l)
  · exact .inl ((hP.sameRegion_blackSquare_iff h hsph).1 hkl)
  obtain ⟨c, hxc, ⟨q, hq⟩, q', hq'⟩ := hP.crossing_of_mem_vertices hkl (fun v d hs ⟨g, g'⟩ => by
    rcases hP.hasCorners_of_isSide hs with ⟨⟨m, hm⟩, -⟩ | ⟨-, m, hm⟩
    · exact hP.not_sameRegion_white_black h hsph _ _ (hm.symm.trans g)
    · exact hP.not_sameRegion_white_black h hsph _ _ (hm.symm.trans g')) hx hx'
  have corner : ∀ {q m}, P.SameRegion (squareAt (P.crossingPoint c) q) (P.blackSquare m) →
      ∃ b, Relation.EqvGen (fun a b => (Frame.ofDiagram h).under a = b) m (c, b) := by
    intro q m g
    have e : squareAt (P.crossingPoint c) q = P.sectorSquare (c, q + P.first c + 2) := by
      simp only [sectorSquare, armDirection]
      rw [show q + P.first c + 2 - P.first c + 2 = q by omega]
    rw [e] at g
    generalize q + P.first c + 2 = s at g
    fin_cases s
    exacts [⟨false, (hP.sameRegion_blackSquare_iff h hsph).1 g.symm⟩,
      absurd g (hP.not_sameRegion_white_black h hsph (c, true) m),
      ⟨true, (hP.sameRegion_blackSquare_iff h hsph).1 g.symm⟩,
      absurd g (hP.not_sameRegion_white_black h hsph (c, false) m)]
  exact .inr ⟨c, hxc, corner hq, corner hq'⟩

end IsValid

end Canon.UnorientedDiagram.Layout
