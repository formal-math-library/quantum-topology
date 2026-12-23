import Canon.Bridge.Proofs.Export.Knot.PatternCurves
import Canon.Lemmas.Links3.Proofs.NormalSurface.DiscFaces
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Normal

/-!
# The normal coordinates of a surface are those of its pattern

A normal surface in a triangulated space leaves a pattern on the triangles: points on the edges and
arcs between them. `TriangulationB.normalCoord` counts the elementary discs of the surface in a
tetrahedron by their type, `Canon.TetraComplex.Pattern.coord` the closed curves of the pattern on
the boundary of the tetrahedron by the vertices that they cut off. The two numbers agree, as the
curves are the rims of the discs.

## Main results

* `Published3.Links.PatternCoordinates.IsTrace`: a pattern is the trace of a set.
* `Published3.Links.PatternCoordinates.coord_eq_normalCoord`: the coordinates agree.
-/

open Set NormalSurface Canon Canon.TetraComplex

namespace Published3.Links.PatternCoordinates

variable {X : Type*} [TopologicalSpace X]

/-- The tetrahedra of a triangulation. -/
noncomputable def tetrahedra (T : TriangulationB X) : TetraComplex (Fin T.numVertices) where
  tets := (toFinite {s | s ∈ T.complex ∧ s.card = 4}).toFinset
  card_of_mem _ hs := ((toFinite {s | s ∈ T.complex ∧ s.card = 4}).mem_toFinset.1 hs).2

/-- The tetrahedra are the faces with four vertices. -/
theorem mem_tetrahedra {T : TriangulationB X} {s : Finset (Fin T.numVertices)} :
    s ∈ (tetrahedra T).tets ↔ s ∈ T.complex ∧ s.card = 4 :=
  (toFinite {s | s ∈ T.complex ∧ s.card = 4}).mem_toFinset

/-- The pattern `P` is the **trace** of the set `S` on the triangles of a triangulation: its points,
placed by `pos`, are the points of `S` on the edges, in order along each edge, and its arcs join
points that a connected part of `S` joins within the triangle. -/
structure IsTrace (T : TriangulationB X) (S : Set X) (P : (tetrahedra T).Pattern)
    (pos : Finset (Fin T.numVertices) × ℤ → X) : Prop where
  /-- The points of the pattern on an edge are the points of the set there. -/
  image_eq : ∀ e ∈ (tetrahedra T).edges, pos '' {x | x ∈ P.pts ∧ x.1 = e} = S ∩ T.simplex e
  /-- Places on an edge grow towards its greater end. -/
  lt_of_lt : ∀ x ∈ P.pts, ∀ y ∈ P.pts, x.1 = y.1 → x.2 < y.2 → ∀ u ∈ x.1, ∀ v ∈ x.1, u < v →
    (T.toHomeomorph.symm (pos x)).1 v < (T.toHomeomorph.symm (pos y)).1 v
  /-- The ends of an arc are joined by the set within the triangle. -/
  joined : ∀ F x, P.IsIncidence F x →
    pos (P.partner F x) ∈ connectedComponentIn (S ∩ T.simplex F) (pos x)

variable {T : TriangulationB X} {S : Set X} {P : (tetrahedra T).Pattern}
  {pos : Finset (Fin T.numVertices) × ℤ → X} {x y : Finset (Fin T.numVertices) × ℤ}

/-- Simplices grow with their vertices. -/
theorem simplex_mono {s t : Finset (Fin T.numVertices)} (h : s ⊆ t) :
    T.simplex s ⊆ T.simplex t :=
  image_mono (preimage_mono (AbstractSimplicialComplex.closedFace_mono h))

namespace IsTrace

variable (h : IsTrace T S P pos)
include h

/-- A point of the pattern is placed in the set, on its edge. -/
theorem mem (hx : x ∈ P.pts) : pos x ∈ S ∩ T.simplex x.1 :=
  h.image_eq x.1 (P.mem_edges x hx) ▸ mem_image_of_mem pos ⟨hx, rfl⟩

/-- Different points of an edge have different places. -/
theorem eq_of_pos_eq (hx : x ∈ P.pts) (hy : y ∈ P.pts) (he : x.1 = y.1) (hp : pos x = pos y) :
    x = y := by
  obtain ⟨u, v, huv, hxe⟩ : ∃ u v, u < v ∧ x.1 = {u, v} := by
    obtain ⟨u, v, huv, hxe⟩ := Finset.card_eq_two.1 (P.card_fst hx)
    rcases huv.lt_or_gt with h | h
    exacts [⟨u, v, h, hxe⟩, ⟨v, u, h, hxe.trans (Finset.pair_comm u v)⟩]
  rcases lt_trichotomy x.2 y.2 with hlt | heq | hlt
  · have := h.lt_of_lt x hx y hy he hlt u (by simp [hxe]) v (by simp [hxe]) huv
    exact absurd this (by rw [hp]; exact lt_irrefl _)
  · exact Prod.ext he heq
  · have := h.lt_of_lt y hy x hx he.symm hlt u (by simp [← he, hxe]) v (by simp [← he, hxe]) huv
    exact absurd this (by rw [hp]; exact lt_irrefl _)

end IsTrace

/-- The piece of a set in a tetrahedron at the place of a point of a pattern. -/
def pieceAt (T : TriangulationB X) (S : Set X) (pos : Finset (Fin T.numVertices) × ℤ → X)
    (s : Finset (Fin T.numVertices)) (x : Finset (Fin T.numVertices) × ℤ) : Set X :=
  connectedComponentIn (S ∩ T.simplex s) (pos x)

namespace IsTrace

variable (h : IsTrace T S P pos) {s : Finset (Fin T.numVertices)}
include h

/-- A point of a tetrahedron is placed on its piece. -/
theorem mem_pieceAt (hx : x ∈ P.ptsIn s) : pos x ∈ pieceAt T S pos s x :=
  have hx := Finset.mem_filter.1 hx
  have hp := h.mem hx.1
  mem_connectedComponentIn ⟨hp.1, simplex_mono hx.2 hp.2⟩

/-- The piece at a point is one of the pieces of the set in the tetrahedron. -/
theorem pieceAt_mem (hx : x ∈ P.ptsIn s) :
    pieceAt T S pos s x ∈ TriangulationB.pieces (S ∩ T.simplex s) :=
  ⟨pos x, connectedComponentIn_subset _ _ (h.mem_pieceAt hx), rfl⟩

/-- The two ends of an arc are on one piece. -/
theorem pieceAt_partner {F : Finset (Fin T.numVertices)} (hi : P.IsIncidence F x) (hFs : F ⊆ s) :
    pieceAt T S pos s (P.partner F x) = pieceAt T S pos s x :=
  (connectedComponentIn_eq (connectedComponentIn_mono _
    (inter_subset_inter_right S (simplex_mono hFs)) (h.joined F x hi))).symm

variable (hs : s ∈ T.complex ∧ s.card = 4) {δ : Set X} {k : Fin 7}
  (hδ : T.IsElementaryDisc ⟨s, hs⟩ k δ)
include hδ

/-- A point on a disc lies on an edge that the disc separates. -/
theorem separated (hx : x ∈ P.ptsIn s) (hxδ : pieceAt T S pos s x = δ) {u v : Fin T.numVertices}
    (huv : u ≠ v) (he : x.1 = {u, v}) : ¬ (u ∈ discCut s k ↔ v ∈ discCut s k) := by
  have hx' := Finset.mem_filter.1 hx
  have hu : u ∈ s := hx'.2 (by simp [he])
  have hv : v ∈ s := hx'.2 (by simp [he])
  refine (Disc.edge hδ hu hv huv).1.1 ⟨pos x, hxδ ▸ h.mem_pieceAt hx, ?_⟩
  exact he ▸ (h.mem hx'.1).2

/-- A disc has at most one point on an edge. -/
theorem eq_of_edge_eq (hx : x ∈ P.ptsIn s) (hy : y ∈ P.ptsIn s) (hxδ : pieceAt T S pos s x = δ)
    (hyδ : pieceAt T S pos s y = δ) (he : x.1 = y.1) : x = y := by
  have hx' := Finset.mem_filter.1 hx
  have hy' := Finset.mem_filter.1 hy
  obtain ⟨u, v, huv, hxe⟩ := Finset.card_eq_two.1 (P.card_fst hx'.1)
  have hu : u ∈ s := hx'.2 (by simp [hxe])
  have hv : v ∈ s := hx'.2 (by simp [hxe])
  exact h.eq_of_pos_eq hx'.1 hy'.1 he ((Disc.edge hδ hu hv huv).2
    ⟨hxδ ▸ h.mem_pieceAt hx, hxe ▸ (h.mem hx'.1).2⟩
    ⟨hyδ ▸ h.mem_pieceAt hy, hxe ▸ he ▸ (h.mem hy'.1).2⟩)

/-- A disc has a point of the pattern on each edge that it separates. -/
theorem exists_mem (hδS : δ ∈ TriangulationB.pieces (S ∩ T.simplex s)) {u v : Fin T.numVertices}
    (hu : u ∈ s) (hv : v ∈ s) (huv : ¬ (u ∈ discCut s k ↔ v ∈ discCut s k)) :
    ∃ x ∈ P.ptsIn s, x.1 = {u, v} ∧ pieceAt T S pos s x = δ := by
  have hne : u ≠ v := fun e => huv (by rw [e])
  have hsub : ({u, v} : Finset (Fin T.numVertices)) ⊆ s := by
    simp [Finset.insert_subset_iff, hu, hv]
  obtain ⟨p, hpδ, hpe⟩ := (Disc.edge hδ hu hv hne).1.2 huv
  obtain ⟨q, -, rfl⟩ := hδS
  have hpS := connectedComponentIn_subset _ _ hpδ
  have he : ({u, v} : Finset (Fin T.numVertices)) ∈ (tetrahedra T).edges :=
    (tetrahedra T).mem_edges.2 ⟨s, mem_tetrahedra.2 hs, hsub, Finset.card_pair hne⟩
  obtain ⟨x, ⟨hx, hxe⟩, rfl⟩ := (h.image_eq _ he).symm.subset ⟨hpS.1, hpe⟩
  exact ⟨x, Finset.mem_filter.2 ⟨hx, hxe ▸ hsub⟩, hxe, (connectedComponentIn_eq hpδ).symm⟩

/-- Two points of a disc on edges with a common end are the ends of an arc. -/
theorem partner_eq (hx : x ∈ P.ptsIn s) (hy : y ∈ P.ptsIn s) (hxδ : pieceAt T S pos s x = δ)
    (hyδ : pieceAt T S pos s y = δ) (hxy : x ≠ y) {a b c : Fin T.numVertices} (hxe : x.1 = {a, b})
    (hye : y.1 = {a, c}) : ∃ F, P.IsIncidence F x ∧ F ⊆ s ∧ P.partner F x = y := by
  have hx' := Finset.mem_filter.1 hx
  have hy' := Finset.mem_filter.1 hy
  have hab : a ≠ b := fun e => by simpa [hxe, e] using P.card_fst hx'.1
  have hac : a ≠ c := fun e => by simpa [hye, e] using P.card_fst hy'.1
  have hbc : b ≠ c := fun e =>
    hxy (h.eq_of_edge_eq hs hδ hx hy hxδ hyδ (by rw [hxe, hye, e]))
  have ha : a ∈ s := hx'.2 (by simp [hxe])
  have hb : b ∈ s := hx'.2 (by simp [hxe])
  have hc : c ∈ s := hy'.2 (by simp [hye])
  have hFs : ({a, b, c} : Finset (Fin T.numVertices)) ⊆ s := by
    simp [Finset.insert_subset_iff, ha, hb, hc]
  have hi : P.IsIncidence {a, b, c} x := ⟨(tetrahedra T).mem_triangles.2
    ⟨s, mem_tetrahedra.2 hs, hFs, by simp [hab, hac, hbc]⟩, hx'.1, by simp [hxe]⟩
  refine ⟨_, hi, hFs, ?_⟩
  have hz : P.partner {a, b, c} x ∈ P.ptsIn s :=
    Finset.mem_filter.2 ⟨hi.partner.2.1, hi.partner.2.2.trans hFs⟩
  have hzδ := (h.pieceAt_partner hi hFs).trans hxδ
  have hxb := h.separated hs hδ hx hxδ hab hxe
  have hyc := h.separated hs hδ hy hyδ hac hye
  obtain ⟨p, q, hpq, hze⟩ := Finset.card_eq_two.1 (P.card_fst hi.partner.2.1)
  have hzs := h.separated hs hδ hz hzδ hpq hze
  have hp : p ∈ ({a, b, c} : Finset (Fin T.numVertices)) := hi.partner.2.2 (by simp [hze])
  have hq : q ∈ ({a, b, c} : Finset (Fin T.numVertices)) := hi.partner.2.2 (by simp [hze])
  have hzx : (P.partner {a, b, c} x).1 ≠ x.1 := fun e =>
    hi.partner_ne (h.eq_of_edge_eq hs hδ hz hx hzδ hxδ e)
  refine h.eq_of_edge_eq hs hδ hz hy hzδ hyδ ?_
  rw [hze, hxe] at hzx
  rw [hze, hye]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    first
    | rfl
    | exact absurd rfl hpq
    | exact absurd rfl hzx
    | exact absurd (Finset.pair_comm _ _) hzx
    | exact Finset.pair_comm _ _
    | exact absurd hzs (by tauto)

/-- The ends of an edge at a point of a disc, the one on the marked side first. -/
theorem exists_ends (hx : x ∈ P.ptsIn s) (hxδ : pieceAt T S pos s x = δ) :
    ∃ u ∈ discCut s k, ∃ v ∈ s, v ∉ discCut s k ∧ x.1 = {u, v} := by
  have hx' := Finset.mem_filter.1 hx
  obtain ⟨u, v, huv, hxe⟩ := Finset.card_eq_two.1 (P.card_fst hx'.1)
  have hu : u ∈ s := hx'.2 (by simp [hxe])
  have hv : v ∈ s := hx'.2 (by simp [hxe])
  have hsep := h.separated hs hδ hx hxδ huv hxe
  by_cases hud : u ∈ discCut s k
  · exact ⟨u, hud, v, hv, fun hvd => hsep (iff_of_true hud hvd), hxe⟩
  · exact ⟨v, by_contra fun hvd => hsep (iff_of_false hud hvd), u, hu, hud,
      hxe.trans (Finset.pair_comm u v)⟩

/-- The points of a disc are on one curve of the pattern. -/
theorem onSameCurve_of_eq (hδS : δ ∈ TriangulationB.pieces (S ∩ T.simplex s)) (x y : P.ptsIn s)
    (hxδ : pieceAt T S pos s x = δ) (hyδ : pieceAt T S pos s y = δ) :
    P.OnSameCurve (mem_tetrahedra.2 hs) x y := by
  have arc : ∀ (x y : P.ptsIn s), pieceAt T S pos s x = δ → pieceAt T S pos s y = δ →
      ∀ a b c, x.1.1 = {a, b} → y.1.1 = {a, c} → P.OnSameCurve (mem_tetrahedra.2 hs) x y := by
    intro x y hxδ hyδ a b c hxe hye
    by_cases hxy : x = y
    · exact hxy ▸ Equiv.Perm.SameCycle.refl _ _
    obtain ⟨F, hi, hFs, hF⟩ := h.partner_eq hs hδ x.2 y.2 hxδ hyδ (fun e => hxy (Subtype.ext e))
      hxe hye
    obtain ⟨z, hz, hxz⟩ := Pattern.onSameCurve_partner (mem_tetrahedra.2 hs) x
      (Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩) hFs
    rwa [show z = y from Subtype.ext (hz.trans hF)] at hxz
  obtain ⟨u, hu, v, hv, hvd, hxe⟩ := h.exists_ends hs hδ x.2 hxδ
  obtain ⟨u', hu', v', hv', hvd', hye⟩ := h.exists_ends hs hδ y.2 hyδ
  obtain ⟨z, hz, hze, hzδ⟩ := h.exists_mem hs hδ hδS (discCut_subset s k hu) hv'
    fun e => hvd' (e.1 hu)
  exact Equiv.Perm.SameCycle.trans (arc x ⟨z, hz⟩ hxδ hzδ u v v' hxe hze)
    (arc ⟨z, hz⟩ y hzδ hyδ v' u u' (hze.trans (Finset.pair_comm _ _))
      (hye.trans (Finset.pair_comm _ _)))

omit hδ in
/-- The points of one curve of the pattern are on one piece. -/
theorem pieceAt_eq_of_onSameCurve {x y : P.ptsIn s}
    (hxy : P.OnSameCurve (mem_tetrahedra.2 hs) x y) :
    pieceAt T S pos s x = pieceAt T S pos s y := by
  refine Relation.EqvGen.rec (motive := fun a b _ => pieceAt T S pos s a = pieceAt T S pos s b)
    ?_ (fun _ => rfl) (fun _ _ _ e => e.symm) (fun _ _ _ _ _ e e' => e.trans e')
    ((Pattern.onSameCurve_iff_eqvGen (mem_tetrahedra.2 hs) x y).1 hxy)
  rintro a _ ⟨ha, F, hF, hFs, haF, rfl⟩
  exact (h.pieceAt_partner ⟨hF, ha, haF⟩ hFs).symm

end IsTrace

/-- Every piece of a normal surface in a tetrahedron at a point of its trace is an elementary
disc. -/
theorem IsTrace.exists_type (h : IsTrace T S P pos) (hS : T.IsNormalSurface S)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex ∧ s.card = 4) (hx : x ∈ P.ptsIn s) :
    ∃ k, T.IsElementaryDisc ⟨s, hs⟩ k (pieceAt T S pos s x) :=
  (hS.2.2 ⟨s, hs⟩).2 _ (h.pieceAt_mem hx)

/-- The trace of a normal surface is reduced: its curves meet every edge at most once. -/
theorem IsTrace.isReduced (h : IsTrace T S P pos) (hS : T.IsNormalSurface S) : P.IsReduced :=
  fun _ hs x y hxy he =>
    have hs := mem_tetrahedra.1 hs
    have ⟨_, hk⟩ := h.exists_type hS hs x.2
    Subtype.ext (h.eq_of_edge_eq hs hk x.2 y.2 rfl (h.pieceAt_eq_of_onSameCurve hs hxy).symm he)

/-- The curve of the trace at a point of a disc cuts off the vertices on the marked side of the
disc. -/
theorem IsTrace.curvePart_eq (h : IsTrace T S P pos) (hS : T.IsNormalSurface S)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex ∧ s.card = 4) {k : Fin 7} (x : P.ptsIn s)
    (hk : T.IsElementaryDisc ⟨s, hs⟩ k (pieceAt T S pos s x)) :
    Pattern.curvePart s (P.curve (mem_tetrahedra.2 hs) x) = discCut s k := by
  have hR := h.isReduced hS
  have hmem := hR.curvePart_mem (mem_tetrahedra.2 hs) x
  simp only [discParts, Finset.mem_filter, Finset.mem_powerset] at hmem
  obtain ⟨k', hk'⟩ := exists_discCut_eq hs.2 hmem.1 hmem.2
  rw [← hk']
  refine congrArg (discCut s) (eq_of_separates_iff hs.2 fun u hu v hv => ?_)
  by_cases huv : u = v
  · simp [huv]
  rw [← not_iff_not, ← card_inter_pair_eq_one huv, hk', Pattern.separates_curvePart_iff _ hu hv huv,
    ← hR.exists_mem_curve_iff (mem_tetrahedra.2 hs) x hu hv huv]
  constructor
  · rintro ⟨y, hy, hye⟩
    obtain ⟨hys, hxy⟩ := Pattern.mem_curve.1 hy
    exact h.separated hs hk hys (h.pieceAt_eq_of_onSameCurve hs hxy).symm huv hye
  · intro hsep
    obtain ⟨y, hy, hye, hyδ⟩ := h.exists_mem hs hk (h.pieceAt_mem x.2) hu hv hsep
    exact ⟨y, Pattern.mem_curve.2 ⟨hy, h.onSameCurve_of_eq hs hk (h.pieceAt_mem x.2) x ⟨y, hy⟩ rfl
      hyδ⟩, hye⟩

/-- **The normal coordinates of a normal surface are those of its trace.** The elementary discs of
one type in a tetrahedron are as many as the curves of the pattern that cut off the vertices on the
marked side of that type. -/
theorem coord_eq_normalCoord (hS : T.IsNormalSurface S) (h : IsTrace T S P pos)
    (s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}) (k : Fin 7) :
    P.coord s.1 (discCut s.1 k) = T.normalCoord S (s, k) := by
  classical
  obtain ⟨s, hs⟩ := s
  have hs' := mem_tetrahedra.2 hs
  show _ = {δ | δ ∈ TriangulationB.pieces (S ∩ T.simplex s) ∧ T.IsElementaryDisc ⟨s, hs⟩ k δ}.ncard
  have hpt : ∀ C ∈ P.curvesIn s, ∃ x, P.curve hs' x = C := fun C hC =>
    (Pattern.mem_curvesIn hs').1 hC
  rw [Pattern.coord, ← ncard_coe_finset]
  refine ncard_congr (fun C hC => pieceAt T S pos s
    ((hpt C (Finset.mem_filter.1 hC).1).choose : P.ptsIn s)) (fun C hC => ?_)
    (fun C D hC hD he => ?_) fun δ hδ => ?_
  · have hx := (hpt C (Finset.mem_filter.1 hC).1).choose_spec
    have hU := (Finset.mem_filter.1 hC).2
    generalize (hpt C (Finset.mem_filter.1 hC).1).choose = x at hx
    obtain ⟨k', hk'⟩ := h.exists_type hS hs x.2
    have e : k' = k := discCut_injective hs.2
      ((h.curvePart_eq hS hs x hk').symm.trans ((congrArg _ hx).trans hU))
    exact ⟨h.pieceAt_mem x.2, e ▸ hk'⟩
  · have hx := (hpt C (Finset.mem_filter.1 hC).1).choose_spec
    have hy := (hpt D (Finset.mem_filter.1 hD).1).choose_spec
    generalize (hpt C (Finset.mem_filter.1 hC).1).choose = x at hx he
    generalize (hpt D (Finset.mem_filter.1 hD).1).choose = y at hy he
    obtain ⟨k', hk'⟩ := h.exists_type hS hs x.2
    have hxy := h.onSameCurve_of_eq hs hk' (h.pieceAt_mem x.2) x y rfl he.symm
    rw [← hx, ← hy]
    exact (Pattern.curve_eq_of_mem hs' (Pattern.mem_curve.2 ⟨y.2, hxy⟩)).2.symm
  · obtain ⟨u, hu, hud⟩ := exists_mem_discCut hs.2 k
    obtain ⟨v, hv, hvd⟩ := exists_notMem_discCut hs.2 k
    obtain ⟨x, hx, -, hxδ⟩ := h.exists_mem hs hδ.2 hδ.1 hu hv fun e => hvd (e.1 hud)
    have hC : P.curve hs' ⟨x, hx⟩ ∈ P.curvesIn s := (Pattern.mem_curvesIn hs').2 ⟨_, rfl⟩
    have hC' : P.curve hs' ⟨x, hx⟩ ∈ ((P.curvesIn s).filter fun C =>
        Pattern.curvePart s C = discCut s k : Set (Finset (Finset (Fin T.numVertices) × ℤ))) :=
      Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨hC, h.curvePart_eq hS hs ⟨x, hx⟩ (hxδ.symm ▸ hδ.2)⟩)
    refine ⟨_, hC', ?_⟩
    have hy := (hpt _ hC).choose_spec
    generalize (hpt _ hC).choose = y at hy
    have hyx := (Pattern.mem_curve.1 (hy.symm.subset
      (Pattern.self_mem_curve hs' ⟨x, hx⟩))).2
    exact (h.pieceAt_eq_of_onSameCurve hs hyx).trans hxδ

end Published3.Links.PatternCoordinates
