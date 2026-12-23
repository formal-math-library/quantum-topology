import Canon.Lemmas.Links3.Surface.FlagCells
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.DiscCounts

/-!
# The surface of an arc pattern

A pattern of arcs on the triangles of a complex of tetrahedra stands for a surface: every closed
curve that it leaves on the boundary of a tetrahedron is filled by a disc.  The flags of this
surface are the points of the pattern, each seen from a triangle and from a tetrahedron.  Its
official Euler characteristic is that of the pattern, and so the test of the search for discs says
that the surface with the listed normal coordinates has Euler characteristic one.

## Main results

* `Published3.Links.PatternFlags.surface`: the surface of a pattern.
* `Published3.Links.PatternFlags.eulerChar_surface`: its Euler characteristic.
* `Published3.Links.PatternFlags.isEulerOne_iff`: the test of the search.
-/

open Canon Canon.TetraComplex Canon.TetraComplex.Pattern NormalSurfaces.Haken

namespace Published3.Links.PatternFlags

variable {V : Type*} [LinearOrder V] {K : TetraComplex V}

/-- The other triangle of the tetrahedron `t` at the edge `e` of the triangle `F`. -/
def otherFace (t F e : Finset V) : Finset V := e ∪ t \ F

/-- The other triangle of the other triangle. -/
theorem otherFace_otherFace {t F e : Finset V} (hF : F ⊆ t) (he : e ⊆ F) :
    otherFace t (otherFace t F e) e = F := by
  ext v
  have := @hF v
  have := @he v
  simp only [otherFace, Finset.mem_union, Finset.mem_sdiff]
  tauto

/-- The other triangle is another triangle of the tetrahedron at the edge. -/
theorem otherFace_spec {t F e : Finset V} (ht : t ∈ K.tets) (hF : F ⊆ t) (hF3 : F.card = 3)
    (he : e ⊆ F) (he2 : e.card = 2) :
    otherFace t F e ⊆ t ∧ otherFace t F e ∈ K.trianglesAt e ∧ otherFace t F e ≠ F := by
  have hsub : otherFace t F e ⊆ t := Finset.union_subset (he.trans hF) Finset.sdiff_subset
  have hcard : (t \ F).card = 1 := by
    rw [Finset.card_sdiff_of_subset hF, K.card_of_mem t ht, hF3]
  refine ⟨hsub, Finset.mem_filter.2 ⟨K.mem_triangles.2 ⟨t, ht, hsub, ?_⟩,
    Finset.subset_union_left⟩, fun h => ?_⟩
  · rw [otherFace, Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_left he Finset.disjoint_sdiff), he2, hcard]
  · obtain ⟨v, hv⟩ := Finset.card_pos.1 (hcard.symm ▸ Nat.one_pos)
    exact (Finset.mem_sdiff.1 hv).2 (h ▸ Finset.mem_union_right _ hv)

open Classical in
/-- The tetrahedron on the other side of a triangle, and on the boundary the same. -/
noncomputable def mate (K : TetraComplex V) (F t : Finset V) : Finset V :=
  if h : ∃ s ∈ K.tetsAt F, s ≠ t then h.choose else t

/-- The tetrahedron on the other side contains the triangle. -/
theorem mate_mem {F t : Finset V} (ht : t ∈ K.tetsAt F) : mate K F t ∈ K.tetsAt F := by
  unfold mate
  split_ifs with h
  exacts [h.choose_spec.1, ht]

variable (hK : K.IsPseudoManifold)

include hK in
/-- The tetrahedra at a triangle. -/
theorem eq_or_eq_mate {F s t : Finset V} (hF : F ∈ K.triangles) (hs : s ∈ K.tetsAt F)
    (ht : t ∈ K.tetsAt F) : s = t ∨ s = mate K F t := by
  by_contra! hne
  have h : ∃ s ∈ K.tetsAt F, s ≠ t := ⟨s, hs, hne.1⟩
  have hm : mate K F t ≠ t := by
    rw [mate, dif_pos h]
    exact h.choose_spec.2
  exact (hK.card_tetsAt_le F hF).not_gt (Finset.two_lt_card.2
    ⟨s, hs, t, ht, _, mate_mem ht, hne.1, hne.2, hm.symm⟩)

include hK in
/-- The other side of the other side. -/
theorem mate_mate {F t : Finset V} (hF : F ∈ K.triangles) (ht : t ∈ K.tetsAt F) :
    mate K F (mate K F t) = t := by
  rcases eq_or_eq_mate hK hF ht (mate_mem ht) with h | h
  · rw [← h, ← h]
  · exact h.symm

variable (P : K.Pattern)

/-- The flags of a pattern: a tetrahedron, a triangle of it and a point on the rim of the
triangle. -/
abbrev Flag : Type _ := {q : Finset V × Finset V × (Finset V × ℤ) //
  q.1 ∈ K.tetsAt q.2.1 ∧ P.IsIncidence q.2.1 q.2.2}

instance : Finite (Flag P) :=
  ((K.tets ×ˢ K.triangles ×ˢ P.pts).finite_toSet.subset fun q hq => by
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
    exact ⟨(Finset.mem_filter.1 hq.1).1, hq.2.1, hq.2.2.1⟩).to_subtype

variable {P}

/-- A flag at the other end of an arc. -/
def switchPoint (q : Flag P) : Flag P :=
  ⟨(q.1.1, q.1.2.1, P.partner q.1.2.1 q.1.2.2), q.2.1, q.2.2.partner⟩

/-- The flag at the same point in the other triangle. -/
def switchFace (q : Flag P) : Flag P :=
  ⟨(q.1.1, otherFace q.1.1 q.1.2.1 q.1.2.2.1, q.1.2.2), by
    obtain ⟨⟨t, F, x⟩, ht, hF⟩ := q
    obtain ⟨ht, hFt⟩ := Finset.mem_filter.1 ht
    have h := otherFace_spec ht hFt (card_of_mem_triangles hF.1) hF.2.2 (P.card_fst hF.2.1)
    exact ⟨Finset.mem_filter.2 ⟨ht, h.1⟩, isIncidence_of_mem_trianglesAt hF.2.1 h.2.1⟩⟩

/-- The flag on the other side of the triangle. -/
noncomputable def switchTet (q : Flag P) : Flag P :=
  ⟨(mate K q.1.2.1 q.1.1, q.1.2), mate_mem q.2.1, q.2.2⟩

/-- The switch of points is an involution. -/
theorem switchPoint_switchPoint (q : Flag P) : switchPoint (switchPoint q) = q :=
  Subtype.ext (Prod.ext rfl (Prod.ext rfl q.2.2.partner_partner))

/-- The switch of triangles is an involution. -/
theorem switchFace_switchFace (q : Flag P) : switchFace (switchFace q) = q :=
  Subtype.ext (Prod.ext rfl
    (Prod.ext (otherFace_otherFace (Finset.mem_filter.1 q.2.1).2 q.2.2.2.2) rfl))

include hK in
/-- The switch of tetrahedra is an involution. -/
theorem switchTet_switchTet (q : Flag P) : switchTet (switchTet q) = q :=
  Subtype.ext (Prod.ext (mate_mate hK q.2.2.1 q.2.1) rfl)

variable (P)

/-- **The surface of a pattern.**  One switch passes to the other end of an arc, one to the other
triangle of a tetrahedron at a point, and one to the other side of a triangle. -/
noncomputable def surface : FlagSurface (Flag P) where
  switch := ![(Function.Involutive.toPerm _ switchPoint_switchPoint),
    (Function.Involutive.toPerm _ switchFace_switchFace),
    (Function.Involutive.toPerm _ (switchTet_switchTet hK))]
  switch_switch k q := by
    fin_cases k
    exacts [switchPoint_switchPoint q, switchFace_switchFace q, switchTet_switchTet hK q]
  switch_comm _ := rfl
  switch_zero_ne q h := q.2.2.partner_ne (congrArg (fun r : Flag P => r.1.2.2) h)
  switch_one_ne q h :=
    have ⟨ht, hFt⟩ := Finset.mem_filter.1 q.2.1
    (otherFace_spec ht hFt (card_of_mem_triangles q.2.2.1) q.2.2.2.2 (P.card_fst q.2.2.2.1)).2.2
      (congrArg (fun r : Flag P => r.1.2.1) h)
  switch_two_ne q h := q.2.2.partner_ne (congrArg (fun r : Flag P => r.1.2.2) h).symm

variable {P}

/-- The tetrahedron of a flag. -/
theorem mem_tets (q : Flag P) : q.1.1 ∈ K.tets := (Finset.mem_filter.1 q.2.1).1

/-- The point of a flag is on its tetrahedron. -/
theorem mem_ptsIn (q : Flag P) : q.1.2.2 ∈ P.ptsIn q.1.1 :=
  Finset.mem_filter.2 ⟨q.2.2.2.1, q.2.2.2.2.trans (Finset.mem_filter.1 q.2.1).2⟩

/-- Flags at one point in one tetrahedron have the same vertex and the same face. -/
theorem cellOf_eq_of_tet_eq {q r : Flag P} (ht : q.1.1 = r.1.1) (hx : q.1.2.2 = r.1.2.2)
    {k : Fin 3} (hk : 1 ≠ k) : (surface hK P).cellOf k q = (surface hK P).cellOf k r := by
  obtain ⟨⟨t, F, x⟩, htF, hF⟩ := q
  obtain ⟨⟨t', G, x'⟩, htG, hG⟩ := r
  obtain rfl : t = t' := ht
  obtain rfl : x = x' := hx
  obtain ⟨ht, hFt⟩ := Finset.mem_filter.1 htF
  have hx2 := P.card_fst hF.2.1
  have hF3 := card_of_mem_triangles hF.1
  have h := otherFace_spec ht hFt hF3 hF.2.2 hx2
  have hH := Finset.mem_filter.1 h.2.1
  rcases eq_or_eq_of_card (K.card_of_mem t ht) hx2 (hF.2.2.trans hFt) ⟨hF.2.2, hFt, hF3⟩
    ⟨hH.2, h.1, card_of_mem_triangles hH.1⟩
    ⟨hG.2.2, (Finset.mem_filter.1 htG).2, card_of_mem_triangles hG.1⟩ h.2.2.symm with rfl | rfl
  · rfl
  · exact (FlagSurface.cellOf_switch (S := surface hK P) hk ⟨(t, F, x), htF, hF⟩).symm

/-- Flags at one point on one triangle have the same edge. -/
theorem cellOf_eq_of_face_eq {q r : Flag P} (h : q.1.2 = r.1.2) :
    (surface hK P).cellOf 1 q = (surface hK P).cellOf 1 r := by
  obtain ⟨⟨t, F, x⟩, htF, hF⟩ := q
  obtain ⟨⟨t', G, x'⟩, htG, hG⟩ := r
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  rcases eq_or_eq_mate hK hF.1 htG htF with rfl | rfl
  · rfl
  · exact (FlagSurface.cellOf_switch (S := surface hK P) (j := 2) (by decide)
      ⟨(t, F, x), htF, hF⟩).symm

/-- A flag at a given point in a given tetrahedron. -/
theorem exists_flag {t : Finset V} {x : Finset V × ℤ} (ht : t ∈ K.tets) (hx : x ∈ P.ptsIn t) :
    ∃ q : Flag P, q.1.1 = t ∧ q.1.2.2 = x := by
  obtain ⟨hx, hxt⟩ := Finset.mem_filter.1 hx
  obtain ⟨F, -, -, hF, hFt, -⟩ := exists_two_trianglesAt ht hxt (P.card_fst hx)
  exact ⟨⟨(t, F, x), Finset.mem_filter.2 ⟨ht, hFt⟩, isIncidence_of_mem_trianglesAt hx hF⟩, rfl, rfl⟩

variable (P)

/-- The vertices are the points of the pattern. -/
theorem card_vertices : Nat.card ((surface hK P).Cell 0) = P.pts.card := by
  classical
  refine (FlagSurface.card_cell_of_name (V := P.pts) (fun q : Flag P => ⟨q.1.2.2, q.2.2.2.1⟩)
    (fun ⟨x, hx⟩ => ?_) (fun j hj q => ?_) fun q r h => ?_).trans (by simp)
  · obtain ⟨t, ht, hxt, -⟩ := K.mem_edges.1 (P.mem_edges x hx)
    obtain ⟨q, -, hq⟩ := exists_flag ht (Finset.mem_filter.2 ⟨hx, hxt⟩)
    exact ⟨q, Subtype.ext hq⟩
  · fin_cases j
    exacts [absurd rfl hj, rfl, rfl]
  · have hx : q.1.2.2 = r.1.2.2 := congrArg Subtype.val h
    let A (s : Finset V) : Prop := ∃ p : Flag P, p.1.1 = s ∧ p.1.2.2 = q.1.2.2 ∧
      (surface hK P).cellOf 0 p = (surface hK P).cellOf 0 q
    have step : ∀ F ∈ K.trianglesAt q.1.2.2.1, ∀ s ∈ K.tetsAt F, ∀ t ∈ K.tetsAt F, A s → A t := by
      rintro F hF s hs t ht ⟨p, rfl, hpx, hp⟩
      have hF' := isIncidence_of_mem_trianglesAt q.2.2.2.1 hF
      let p' : Flag P := ⟨(p.1.1, F, q.1.2.2), hs, hF'⟩
      have hp' : (surface hK P).cellOf 0 p' = (surface hK P).cellOf 0 q :=
        (cellOf_eq_of_tet_eq hK (q := p') (r := p) rfl hpx.symm (by decide)).trans hp
      rcases eq_or_eq_mate hK hF'.1 ht hs with rfl | rfl
      · exact ⟨p', rfl, rfl, hp'⟩
      · exact ⟨switchTet p', rfl, rfl,
          (FlagSurface.cellOf_switch (S := surface hK P) (j := 2) (by decide) p').trans hp'⟩
    have hd := hK.star_connected _ (P.mem_edges _ q.2.2.2.1) (fun s => if A s then 1 else 0)
      (fun F hF s hs t ht => if_congr ⟨step F hF s hs t ht, step F hF t ht s hs⟩ rfl rfl)
      q.1.1 (Finset.mem_filter.2 ⟨mem_tets q, (Finset.mem_filter.1 (mem_ptsIn q)).2⟩)
      r.1.1 (Finset.mem_filter.2 ⟨mem_tets r, hx ▸ (Finset.mem_filter.1 (mem_ptsIn r)).2⟩)
    have hr : A r.1.1 := by
      by_contra hr
      rw [if_pos ⟨q, rfl, rfl, rfl⟩, if_neg hr] at hd
      exact one_ne_zero hd
    obtain ⟨p, hpt, hpx, hp⟩ := hr
    exact hp.symm.trans (cellOf_eq_of_tet_eq hK hpt (hpx.trans hx) (by decide))

/-- The edges are the arcs of the pattern. -/
theorem card_edges : Nat.card ((surface hK P).Cell 1) = P.arcs.card := by
  classical
  let f (q : Flag P) : Finset V × (Finset V × ℤ) :=
    if q.1.2 ∈ P.arcs then q.1.2 else (switchPoint q).1.2
  have hf : ∀ q, f q ∈ P.arcs := fun q => by
    unfold f
    split_ifs with h
    exacts [h, (mem_arcs_partner_iff q.2.2).2 h]
  refine (FlagSurface.card_cell_of_name (V := P.arcs) (fun q : Flag P => ⟨f q, hf q⟩)
    (fun ⟨q, hq⟩ => ?_) (fun j hj q => Subtype.ext ?_) fun q r h => ?_).trans (by simp)
  · have hi := mem_incidences.1 (Finset.mem_filter.1 hq).1
    obtain ⟨t, ht⟩ := tetsAt_nonempty hi.1
    exact ⟨⟨(t, q), ht, hi⟩, Subtype.ext (if_pos hq)⟩
  · fin_cases j
    · have hiff : (switchPoint q).1.2 ∈ P.arcs ↔ q.1.2 ∉ P.arcs := mem_arcs_partner_iff q.2.2
      show f (switchPoint q) = f q
      by_cases h : q.1.2 ∈ P.arcs
      · rw [show f q = q.1.2 from if_pos h, show f (switchPoint q) = _ from
          if_neg fun h' => hiff.1 h' h, switchPoint_switchPoint]
      · rw [show f q = _ from if_neg h, show f (switchPoint q) = _ from if_pos (hiff.2 h)]
    · exact absurd rfl hj
    · rfl
  · have hcell : ∀ q : Flag P, ∃ p : Flag P, p.1.2 = f q ∧
        (surface hK P).cellOf 1 p = (surface hK P).cellOf 1 q := fun q => by
      by_cases h : q.1.2 ∈ P.arcs
      · exact ⟨q, (if_pos h).symm, rfl⟩
      · exact ⟨switchPoint q, (if_neg h).symm,
          FlagSurface.cellOf_switch (S := surface hK P) (j := 0) (by decide) q⟩
    obtain ⟨p, hp, hpq⟩ := hcell q
    obtain ⟨p', hp', hpr⟩ := hcell r
    exact hpq.symm.trans ((cellOf_eq_of_face_eq hK
      (hp.trans ((congrArg Subtype.val h).trans hp'.symm))).trans hpr)

/-- The faces are the closed curves of the pattern. -/
theorem card_faces : Nat.card ((surface hK P).Cell 2) = P.allCurves.card := by
  classical
  refine (FlagSurface.card_cell_of_name (V := P.allCurves)
    (fun q : Flag P => ⟨⟨q.1.1, P.curve (mem_tets q) ⟨q.1.2.2, mem_ptsIn q⟩⟩,
      Finset.mem_sigma.2 ⟨mem_tets q, (mem_curvesIn _).2 ⟨_, rfl⟩⟩⟩)
    (fun ⟨⟨t, C⟩, h⟩ => ?_) (fun j hj q => Subtype.ext ?_) fun q r h => ?_).trans (by simp)
  · obtain ⟨ht, hC⟩ := Finset.mem_sigma.1 h
    obtain ⟨x, hx⟩ := (mem_curvesIn ht).1 hC
    obtain ⟨q, rfl, hq⟩ := exists_flag ht x.2
    exact ⟨q, Subtype.ext (congrArg (Sigma.mk q.1.1)
      ((congrArg (P.curve ht) (Subtype.ext hq)).trans hx))⟩
  · fin_cases j
    · obtain ⟨_, h⟩ := curve_eq_of_mem (mem_tets q) ((isClosedIn_curve (mem_tets q) _).partner_mem _
        (self_mem_curve (mem_tets q) ⟨q.1.2.2, mem_ptsIn q⟩) q.1.2.1
        (Finset.mem_filter.2 ⟨q.2.2.1, q.2.2.2.2⟩) (Finset.mem_filter.1 q.2.1).2)
      exact congrArg (Sigma.mk q.1.1) h
    · rfl
    · exact absurd rfl hj
  · have ht : q.1.1 = r.1.1 := congrArg (fun z => z.1.1) h
    have hC : P.curve (mem_tets q) ⟨q.1.2.2, mem_ptsIn q⟩ =
        P.curve (mem_tets r) ⟨r.1.2.2, mem_ptsIn r⟩ := congrArg (fun z => z.1.2) h
    let C : Finset (Finset V × ℤ) := {y ∈ P.ptsIn q.1.1 | ∃ p : Flag P, p.1.1 = q.1.1 ∧
      p.1.2.2 = y ∧ (surface hK P).cellOf 2 p = (surface hK P).cellOf 2 q}
    have hclosed : P.IsClosedIn q.1.1 C := by
      refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy F hF hFt => ?_⟩
      · exact isClosedIn_ptsIn.mem_pts y (Finset.mem_filter.1 hy).1
      · exact isClosedIn_ptsIn.subset y (Finset.mem_filter.1 hy).1
      · obtain ⟨hy, p, hpt, rfl, hp⟩ := Finset.mem_filter.1 hy
        let p' : Flag P := ⟨(q.1.1, F, p.1.2.2), Finset.mem_filter.2 ⟨mem_tets q, hFt⟩,
          isIncidence_of_mem_trianglesAt p.2.2.2.1 hF⟩
        refine Finset.mem_filter.2 ⟨isClosedIn_ptsIn.partner_mem _ hy F hF hFt, switchPoint p', rfl,
          rfl, (FlagSurface.cellOf_switch (S := surface hK P) (j := 0) (by decide) p').trans
            ((cellOf_eq_of_tet_eq hK (q := p') (r := p) hpt.symm rfl (by decide)).trans hp)⟩
    have hmem : r.1.2.2 ∈ P.curve (mem_tets q) ⟨q.1.2.2, mem_ptsIn q⟩ := by
      rw [hC]
      exact self_mem_curve (mem_tets r) ⟨r.1.2.2, mem_ptsIn r⟩
    have hr := hclosed.curve_subset (mem_tets q) (x := ⟨q.1.2.2, mem_ptsIn q⟩)
      (Finset.mem_filter.2 ⟨mem_ptsIn q, q, rfl, rfl, rfl⟩) hmem
    obtain ⟨-, p, hpt, hpx, hp⟩ := Finset.mem_filter.1 hr
    exact hp.symm.trans (cellOf_eq_of_tet_eq hK (hpt.trans ht) hpx (by decide))

/-- **The Euler characteristic** of a pattern is that of its surface. -/
theorem eulerChar_surface : (surface hK P).eulerChar = P.eulerChar := by
  rw [FlagSurface.eulerChar, card_vertices, card_edges, card_faces, Pattern.eulerChar, allCurves,
    Finset.card_sigma, Nat.cast_sum]

/-- **The test of the search.**  Listed normal coordinates pass the test exactly when the surface
that they describe has Euler characteristic one. -/
theorem isEulerOne_iff {N : ℕ} {ts : List (List ℕ)} {l : List ℕ} {K : TetraComplex (Fin N)}
    (h : IsMemberList ts K) (hK : K.IsPseudoManifold) (hv : K.IsAdmissible (vectorOfList N ts l)) :
    isEulerOne N ts l = true ↔ (surface hK (ofVector hK hv)).eulerChar = 1 := by
  rw [eulerChar_surface, h.isEulerOne_iff hK hv]

end Published3.Links.PatternFlags
