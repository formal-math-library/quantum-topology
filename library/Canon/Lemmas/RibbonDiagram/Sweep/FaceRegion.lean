import Canon.Lemmas.RibbonDiagram.Sweep.SidesDart
import Canon.Lemmas.RibbonDiagram.Sweep.Circles

/-!
# Faces lie in regions

In a finished picture the region seen by a dart is the region seen by the next dart around its
face, the two darts of an arc see the regions on its two sides, and every region is seen.
-/

universe u

namespace RibbonDiagramB

open LinkPicture SweepEvent

variable {C : Type u}

/-- In a finished picture the darts `e` and `d` of one arc with opposite directions: the dart
`e` sees the region seen by the dart after `d`, and the dart after `e` sees the region seen by
`d`. -/
theorem Reach.kappa_of_arcAt_eq {s : LinkState C} {r : RegionState} (h : Reach ([], s) r)
    {d e : Fin s.crossings.length × ZMod 4} (h1 : s.arcAt e = s.arcAt d)
    (h2 : s.out e = !s.out d) :
    r.kappa e = r.kappa (d.1, d.2 + 1) ∧ r.kappa (e.1, e.2 + 1) = r.kappa d := by
  have hd := h.side_dart d
  have he := h.side_dart e
  have hn := h.side_name (h.rawArc_lt e) (h.rawArc_lt d) h1
  simp only at hd he hn
  rw [he.1, he.2, hd.1, hd.2, h2]
  cases s.out d
  · exact ⟨hn.2, hn.1⟩
  · exact ⟨hn.1, hn.2⟩

/-- The other end of an arc sees the region on the other side of the arc. -/
theorem Reach.kappa_edge {s : LinkState C} {r : RegionState} (h : Reach ([], s) r)
    (d : Fin s.crossings.length × ZMod 4) : r.kappa (s.edge d) = r.kappa (d.1, d.2 + 1) := by
  have hp : Paired s 0 := h.paired
  exact (h.kappa_of_arcAt_eq (edge_spec hp d).2.1 (edge_spec hp d).2.2).1

/-- The faces of a finished picture lie in regions. -/
theorem Reach.kappa_rot_edge {s : LinkState C} {r : RegionState} (h : Reach ([], s) r)
    (d : Fin s.crossings.length × ZMod 4) :
    r.kappa ((s.edge d).1, (s.edge d).2 + 1) = r.kappa d := by
  have hp : Paired s 0 := h.paired
  exact (h.kappa_of_arcAt_eq (edge_spec hp d).2.1 (edge_spec hp d).2.2).2

/-- Every region of a finished picture with a crossing is seen by a dart. -/
theorem Reach.exists_kappa_eq {s : LinkState C} {r : RegionState} (h : Reach ([], s) r)
    (hs : s.crossings ≠ []) {a : ℕ} (ha : a < r.fresh) :
    ∃ d : Fin s.crossings.length × ZMod 4, r.kappa d = r.name a := by
  rcases h.exists_side ha with ⟨h0, -⟩ | ⟨b, hb, hab⟩
  · have d0 : Fin s.crossings.length × ZMod 4 := (⟨0, List.length_pos_iff.mpr hs⟩, 0)
    have hlt := h.rawArc_lt d0
    simp only at h0 hlt
    omega
  · rcases h.exists_end hb with ⟨c, hc, -⟩ | ⟨d, hd⟩
    · simp at hc
    · have hn := h.side_name (h.rawArc_lt d) hb hd
      have hd' := h.side_dart d
      simp only at hn hd'
      cases ho : s.out d
      · rw [ho] at hd'
        rcases hab with hab | hab
        · exact ⟨d, by rw [hd'.1, hab]; exact hn.1⟩
        · exact ⟨(d.1, d.2 + 1), by rw [hd'.2, hab]; exact hn.2⟩
      · rw [ho] at hd'
        rcases hab with hab | hab
        · exact ⟨(d.1, d.2 + 1), by rw [hd'.2, hab]; exact hn.1⟩
        · exact ⟨d, by rw [hd'.1, hab]; exact hn.2⟩

/-- The regions next to an open strand are, in the finished picture, the regions seen by the
two darts of its arc. -/
theorem Reach.kappa_of_strand {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) (es : List (SweepEvent C)) (hes : AllFit es x) {s : LinkState C}
    (hs : drawAll es x = ([], s)) {j : ℕ} (hj : j < x.1.length)
    (b : Fin s.crossings.length × ZMod 4) (hb : s.arcAt b = s.name (x.1[j]).1) :
    ((regionRun es x r).kappa b = (regionRun es x r).name (r.row.getD j 0) ∧
        (regionRun es x r).kappa (s.edge b) = (regionRun es x r).name (r.row.getD (j + 1) 0)) ∨
      ((regionRun es x r).kappa b = (regionRun es x r).name (r.row.getD (j + 1) 0) ∧
        (regionRun es x r).kappa (s.edge b) = (regionRun es x r).name (r.row.getD j 0)) := by
  have h' : Reach ([], s) (regionRun es x r) := hs ▸ reach_drawAll h es hes
  have hA : (x.1[j]).1 < x.2.fresh := h.strand_lt (List.getElem_mem hj)
  have hA' : (x.1[j]).1 < s.fresh := by
    have hle := fresh_le_drawAll es x
    rw [hs] at hle
    exact lt_of_lt_of_le hA hle
  have hside : (regionRun es x r).side (x.1[j]).1 = r.side (x.1[j]).1 :=
    side_regionRun_eq es x r hA
  have hrow := h.side_row hj
  have hn := h'.side_name (h'.rawArc_lt b) hA' hb
  have hd := h'.side_dart b
  have he := h'.kappa_edge b
  simp only at hn hd
  rw [hside] at hn
  rw [he, hd.1, hd.2]
  cases hup : (x.1[j]).2.2
  · rw [hup] at hrow
    have h1 := name_regionRun_eq es x r (congrArg Prod.fst hrow)
    have h2 := name_regionRun_eq es x r (congrArg Prod.snd hrow)
    cases s.out b
    · exact Or.inr ⟨hn.1.trans h1, hn.2.trans h2⟩
    · exact Or.inl ⟨hn.2.trans h2, hn.1.trans h1⟩
  · rw [hup] at hrow
    have h1 := name_regionRun_eq es x r (congrArg Prod.fst hrow)
    have h2 := name_regionRun_eq es x r (congrArg Prod.snd hrow)
    cases s.out b
    · exact Or.inl ⟨hn.1.trans h1, hn.2.trans h2⟩
    · exact Or.inr ⟨hn.2.trans h2, hn.1.trans h1⟩

end RibbonDiagramB
