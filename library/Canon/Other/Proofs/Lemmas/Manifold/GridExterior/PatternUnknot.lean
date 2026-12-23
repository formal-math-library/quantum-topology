import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.SpanningDisc
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.TubeBoxes
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.TubeSquares
import Canon.Other.Proofs.Lemmas.Manifold.PatternDisc.Surface

/-!
# A spanning pattern of the exterior unknots the lattice polygon

The disc of a reduced connected acyclic pattern on the exterior of a lattice polygon with one
point on each meridian is placed with its rim on the tube: every boundary arc lies on the outside
of one corner and the two arcs at a point of a meridian go to its two sides.

## Main results

* `Canon.IsLatticePolygon.rimOnTube`: how the rim lies.
* `Canon.IsLatticePolygon.isUnknot_of_isSpanning`: the polygon is unknotted.
-/

noncomputable section

open Finset

-- the instances on nested products of the vertices need a longer search
set_option synthInstance.maxSize 500

namespace Canon

open GridPoint LatticePolygon GridExterior TriangleSurface

private abbrev E := EuclideanSpace ℝ (Fin 3)

namespace GridPoint

/-- A vertex of a cell is placed in its box. -/
theorem place_mem_cellBox {θ ε : ℝ} (hmono : StrictMono (plane θ ε)) {a c : GridPoint}
    (h : InCell a c) : GridPoint.place θ ε a ∈ cellBox θ ε c := fun i => by
  have hle := (hmono (lt_add_one (coord c i))).le
  rcases h i with e | e <;> simp [GridPoint.place, e, hle]

/-- The vertices of positive weight of a point of a box are vertices of its cell. -/
theorem inCell_of_mem_cellBox {θ ε : ℝ} (hmono : StrictMono (plane θ ε)) {s : Finset GridPoint}
    (hs : IsGridFace coord s) {w : GridPoint → ℝ} (hw : PLDisc.IsWeight s w) {c : GridPoint}
    (hp : ∑ a ∈ s, w a • GridPoint.place θ ε a ∈ cellBox θ ε c) {a : GridPoint} (ha : 0 < w a) :
    InCell a c := by
  intro i
  have has : a ∈ s := by_contra fun hn => ha.ne' (hw.eq_zero a hn)
  obtain ⟨h₁, h₂⟩ := hp i
  simp only [GridPoint.place, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul] at h₁ h₂
  have near : ∀ b ∈ s, coord b i ≤ coord a i + 1 ∧ coord a i ≤ coord b i + 1 := fun b hb => by
    have u := (hs b hb a has).2 i
    have u' := (hs a has b hb).2 i
    simp only [Pi.add_apply, Pi.one_apply] at u u'
    exact ⟨u, u'⟩
  by_contra hne
  push Not at hne
  obtain hlt | hgt : coord a i < coord c i ∨ coord c i + 1 < coord a i := by omega
  · have := sum_lt_sum (f := fun b => w b * plane θ ε (coord b i))
      (g := fun b => w b * plane θ ε (coord c i)) (fun b hb => mul_le_mul_of_nonneg_left
        (hmono.monotone (by have := near b hb; omega)) (hw.nonneg b))
      ⟨a, has, mul_lt_mul_of_pos_left (hmono hlt) ha⟩
    rw [← sum_mul, hw.sum_eq, one_mul] at this
    linarith
  · have := sum_lt_sum (f := fun b => w b * plane θ ε (coord c i + 1))
      (g := fun b => w b * plane θ ε (coord b i)) (fun b hb => mul_le_mul_of_nonneg_left
        (hmono.monotone (by have := near b hb; omega)) (hw.nonneg b))
      ⟨a, has, mul_lt_mul_of_pos_left (hmono hgt) ha⟩
    rw [← sum_mul, hw.sum_eq, one_mul] at this
    linarith

end GridPoint

/-- A property that goes along given edges holds along a path of them from a vertex that has it. -/
private theorem forall_of_pathEdges {α : Type*} [DecidableEq α] {B : Finset (Finset α)}
    {R : α → Prop} (hstep : ∀ a b, ({a, b} : Finset α) ∈ B → R a → R b) :
    ∀ (l : List α) (a : α), (∀ e ∈ pathEdges (a :: l), e ∈ B) → R a → ∀ z ∈ a :: l, R z := by
  intro l
  induction l with
  | nil => intro a _ ha z hz; rw [List.mem_singleton.1 hz]; exact ha
  | cons b l ih =>
    intro a hB ha z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ha
    · exact ih b (fun e he => hB e (List.mem_cons_of_mem _ he))
        (hstep a b (hB _ (by simp [pathEdges])) ha) z hz

namespace IsLatticePolygon

variable {L : List (ℤ × ℤ × ℤ)} {θ ε : ℝ} {P : (exterior L).Pattern}

/-- The place in space of a point of a pattern. -/
private abbrev pos (L : List (ℤ × ℤ × ℤ)) (θ ε : ℝ) (y : Finset GridPoint × ℤ) : E :=
  (exterior L).realize (GridPoint.place θ ε) (TetraComplex.place y)

/-- The tetrahedra of the exterior are grid faces. -/
private theorem isGridFace_of_mem_tets {s : Finset GridPoint} (hs : s ∈ (exterior L).tets) :
    IsGridFace coord s := by
  obtain ⟨c, -, σ, rfl⟩ := mem_kuhnComplex.1 hs
  exact isGridFace_kuhnTet c σ

/-- The weights of a point of a pattern on a tetrahedron at its edge. -/
private theorem pos_weight {y : Finset GridPoint × ℤ} (hy : y ∈ P.pts) {s : Finset GridPoint}
    (hs : s ∈ (exterior L).tets) (hys : y.1 ⊆ s) :
    PLDisc.IsWeight s (TetraComplex.place y) ∧
      ∑ v ∈ s, TetraComplex.place y v • GridPoint.place θ ε v = pos L θ ε y := by
  have hw := TetraComplex.isWeight_place (P.card_fst hy)
  obtain ⟨hws, e⟩ := hw.mono (x := GridPoint.place θ ε) hys
  exact ⟨hws, ((hws.mono (x := GridPoint.place θ ε) (u := (exterior L).tets.biUnion id)
    fun v hv => mem_biUnion.2 ⟨s, hs, hv⟩).2).symm⟩

/-- A point of a pattern is in the box of a cell with the ends of its edge, and conversely. -/
private theorem pos_mem_cellBox_iff (hmono : StrictMono (plane θ ε)) {y : Finset GridPoint × ℤ}
    (hy : y ∈ P.pts) {c : GridPoint} :
    pos L θ ε y ∈ cellBox θ ε c ↔ ∀ v ∈ y.1, InCell v c := by
  obtain ⟨s, hs, hys, -⟩ := (exterior L).mem_edges.1 (P.mem_edges y hy)
  obtain ⟨hw, e⟩ := pos_weight (θ := θ) (ε := ε) hy hs hys
  refine ⟨fun h v hv => inCell_of_mem_cellBox hmono (isGridFace_of_mem_tets hs) hw (e.symm ▸ h)
    (TetraComplex.place_pos hv), fun h => ?_⟩
  have hw' := TetraComplex.isWeight_place (P.card_fst hy)
  rw [← e, (hw'.mono (x := GridPoint.place θ ε) hys).2]
  refine (convex_cellBox θ ε c).sum_mem (fun v _ => hw'.nonneg v) hw'.sum_eq fun v hv => ?_
  exact place_mem_cellBox hmono (h v hv)

variable (h : IsLatticePolygon L)
include h

/-- The points of the meridian `k` are the points on the two middle cells of its step. -/
private theorem exists_side {y : Finset GridPoint × ℤ} (hy : y ∈ P.pts) {c : GridPoint}
    (hc : c ∈ exteriorCells L) (hyc : ∀ v ∈ y.1, InCell v c) {k : ℕ}
    (hA : ∀ v ∈ y.1, InCell v (tubeCell L (3 * k + 1)))
    (hB : ∀ v ∈ y.1, InCell v (tubeCell L (3 * k + 2))) :
    ∃ p q, y.1 = {p, q} ∧ p ≠ q ∧ (∀ i, coord p i ≤ coord q i) ∧ y.1 ∈ meridian L k := by
  obtain ⟨p, q, hpq, e⟩ := card_eq_two.1 (P.card_fst hy)
  obtain ⟨s, hs, hys, -⟩ := (exterior L).mem_edges.1 (P.mem_edges y hy)
  have hp : p ∈ y.1 := by simp [e]
  have hq : q ∈ y.1 := by simp [e]
  rcases ((isGridFace_of_mem_tets hs) p (hys hp) q (hys hq)).1 with hle | hle
  · exact ⟨p, q, e, hpq, hle, e ▸ h.mem_meridian hpq hle (hA p hp) (hA q hq) (hB p hp) (hB q hq)
      (hyc p hp) (hyc q hq) hc⟩
  · exact ⟨q, p, e.trans (Finset.pair_comm p q), hpq.symm, hle, (e.trans (Finset.pair_comm p q)) ▸
      h.mem_meridian hpq.symm hle (hA q hq) (hA p hp) (hB q hq) (hB p hp)
        (hyc q hq) (hyc p hp) hc⟩

/-- The data of a boundary arc: its triangle, on the square between a cell of the exterior and a
cell of the tube. -/
private def IsArcOnTube (P : (exterior L).Pattern) (e : Finset (Finset GridPoint × ℤ)) : Prop :=
  ∃ F y c m l, P.IsIncidence F y ∧ e = {y, P.partner F y} ∧ F.card = 3 ∧ IsGridFace coord F ∧
    c ∈ exteriorCells L ∧ 2 ≤ m ∧ |coord (tubeCell L m) l - coord c l| = 1 ∧
    (∀ i, i ≠ l → coord (tubeCell L m) i = coord c i) ∧
    ∀ v ∈ F, InCell v c ∧ InCell v (tubeCell L m)

/-- All the boundary arcs of a spanning pattern lie on the tube. -/
private theorem forall_isArcOnTube (hR : P.IsReduced) (hdisc : IsDisc P.disc)
    {y₀ : Finset GridPoint × ℤ} (hy₀ : y₀ ∈ vertices (boundary P.disc))
    (hy₀T : ∃ v ∈ y₀.1, ∃ m, InCell v (tubeCell L m)) :
    ∀ e ∈ boundary P.disc, IsArcOnTube P e := by
  have hn := h.length_pos
  let R : Finset GridPoint × ℤ → Prop := fun y => ∃ v ∈ y.1, ∃ m, InCell v (tubeCell L m)
  have arc : ∀ e ∈ boundary P.disc, (∃ a ∈ e, R a) → IsArcOnTube P e := by
    rintro e he ⟨a, hae, v, hv, m, hvm⟩
    obtain ⟨F, y, hi, hF, rfl⟩ := hR.mem_boundary_disc.1 he
    obtain ⟨h3, hgf, c, hc, x, hx, l, hl, hne, hin⟩ := exists_square hF
    have hvF : v ∈ F := by
      simp only [mem_insert, mem_singleton] at hae
      rcases hae with rfl | rfl
      exacts [hi.2.2 hv, hi.partner.2.2 hv]
    obtain ⟨m', -, hm'⟩ := mem_image.1 (h.mem_tubeCells_of_inCell hvm (hin v hvF).2 hx)
    refine ⟨F, y, c, m' + 3 * L.length, l, hi, rfl, h3, hgf, hc, by omega, ?_, ?_, ?_⟩ <;>
      rw [tubeCell_congr L (show m' + 3 * L.length ≡ m' [MOD 3 * L.length] from
        Nat.add_mod_right _ _), hm']
    exacts [hl, hne, hin]
  have hstep : ∀ a b, ({a, b} : Finset (Finset GridPoint × ℤ)) ∈ boundary P.disc → R a → R b := by
    intro a b hab ha
    obtain ⟨F, y, c, m, l, hi, he, -, -, -, -, -, -, hin⟩ := arc _ hab ⟨a, by simp, ha⟩
    have hb : b ∈ ({y, P.partner F y} : Finset (Finset GridPoint × ℤ)) := he ▸ by simp
    simp only [mem_insert, mem_singleton] at hb
    have hbF : b.1 ⊆ F ∧ b ∈ P.pts := by
      rcases hb with rfl | rfl
      exacts [⟨hi.2.2, hi.2.1⟩, ⟨hi.partner.2.2, hi.partner.2.1⟩]
    obtain ⟨v, hv⟩ := card_pos.1 (show 0 < b.1.card by rw [P.card_fst hbF.2]; norm_num)
    exact ⟨v, hv, m, (hin v (hbF.1 hv)).2⟩
  obtain ⟨l, hl⟩ := hdisc.exists_rim
  obtain ⟨t, ht, hte, -⟩ := hl.exists_start hy₀
  have hall := forall_of_pathEdges hstep (t ++ [y₀]) y₀
    (fun e he => hte ▸ List.mem_toFinset.2 he) hy₀T
  intro e he
  have he' := he
  rw [← hte, List.mem_toFinset] at he'
  obtain ⟨a, ha⟩ := card_pos.1 (show 0 < e.card by
    rw [(TriangleSurface.mem_edges.1 (boundary_subset_edges he)).1]; norm_num)
  exact arc e he ⟨a, ha, hall a (mem_of_mem_pathEdges he' ha)⟩

/-- The corner that holds a boundary arc, by the tube cell beside its triangle. -/
private theorem hull_subset_corner (hmono : StrictMono (plane θ ε)) (h0 : 0 < ε)
    (h1 : 2 * ε < θ) (h2 : θ < 1 - 2 * ε) {F : Finset GridPoint} {y : Finset GridPoint × ℤ}
    (hi : P.IsIncidence F y) {c : GridPoint} (hc : c ∈ exteriorCells L) {m a k : ℕ}
    (hin : ∀ v ∈ F, InCell v c ∧ InCell v (tubeCell L m))
    (ha : tubeCell L a = tubeCell L m) (hka : 3 * k + 2 ≤ a) (hak : a ≤ 3 * k + 4) :
    convexHull ℝ (pos L θ ε '' (({y, P.partner F y} : Finset _) : Set (Finset GridPoint × ℤ))) ⊆
      GridExterior.corner (fun k => coord (point L k)) ε (cut L θ) (k % L.length) := by
  rw [(h.isTubeData h0 h1 h2).corner_mod]
  refine subset_trans ?_ (h.cellBox_inter_subset_corner h0 (by linarith) (by linarith) hc hka hak)
  rw [ha]
  refine convexHull_min ?_ ((convex_cellBox θ ε c).inter (convex_cellBox θ ε _))
  rintro _ ⟨z, hz, rfl⟩
  have hz' : z ∈ P.pts ∧ z.1 ⊆ F := by
    simp only [coe_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    exacts [hi.2, hi.partner.2]
  exact ⟨(pos_mem_cellBox_iff hmono hz'.1).2 fun v hv => (hin v (hz'.2 hv)).1,
    (pos_mem_cellBox_iff hmono hz'.1).2 fun v hv => (hin v (hz'.2 hv)).2⟩

/-- An arc meets a meridian section only at its ends. -/
private theorem inter_section (hmono : StrictMono (plane θ ε)) (h0 : 0 < ε)
    (h1 : 2 * ε < θ) (h2 : θ < 1 - 2 * ε) (hR : P.IsReduced)
    {e : Finset (Finset GridPoint × ℤ)} (he : IsArcOnTube P e) (k : ℕ) :
    convexHull ℝ (pos L θ ε '' (e : Set _)) ∩
      meridianSection (fun k => coord (point L k)) ε (cut L θ) k ⊆ pos L θ ε '' (e : Set _) := by
  obtain ⟨F, y, c, m, l, hi, rfl, h3, hgf, hc, -, hl, hne, hin⟩ := he
  rw [← h.cellBox_inter_eq_meridianSection (by linarith) (by linarith)]
  rintro p ⟨hp, hpA, hpB⟩
  rw [coe_pair, Set.image_pair] at hp ⊢
  rw [convexHull_pair] at hp
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  rcases ha.lt_or_eq with ha | rfl
  swap; · simp [show b = 1 by linarith]
  rcases hb.lt_or_eq with hb | rfl
  swap; · simp [show a = 1 by linarith]
  exfalso
  obtain ⟨s, hs, hFs, -⟩ := (exterior L).mem_triangles.1 hi.1
  obtain ⟨hw₁, e₁⟩ := pos_weight (θ := θ) (ε := ε) hi.2.1 hs (hi.2.2.trans hFs)
  obtain ⟨hw₂, e₂⟩ := pos_weight (θ := θ) (ε := ε) hi.partner.2.1 hs (hi.partner.2.2.trans hFs)
  -- a point strictly between has all the vertices of the triangle
  let w : GridPoint → ℝ := fun v =>
    a * TetraComplex.place y v + b * TetraComplex.place (P.partner F y) v
  have hw : PLDisc.IsWeight s w := ⟨fun v => add_nonneg (mul_nonneg ha.le (hw₁.nonneg v))
      (mul_nonneg hb.le (hw₂.nonneg v)),
    fun v hv => by simp [w, hw₁.eq_zero v hv, hw₂.eq_zero v hv],
    by simp only [w, sum_add_distrib, ← mul_sum, hw₁.sum_eq, hw₂.sum_eq, mul_one, hab]⟩
  have ew : ∑ v ∈ s, w v • GridPoint.place θ ε v =
      a • pos L θ ε y + b • pos L θ ε (P.partner F y) := by
    simp only [w, add_smul, mul_smul, sum_add_distrib, ← smul_sum, e₁, e₂]
  have hFw : ∀ v ∈ F, 0 < w v := fun v hv => by
    rw [← (hR.union_partner hi).1, mem_union] at hv
    rcases hv with hv | hv
    · exact add_pos_of_pos_of_nonneg (mul_pos ha (TetraComplex.place_pos hv))
        (mul_nonneg hb.le (hw₂.nonneg v))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (hw₁.nonneg v))
        (mul_pos hb (TetraComplex.place_pos hv))
  have eqcell : ∀ {j}, a • pos L θ ε y + b • pos L θ ε (P.partner F y) ∈
      cellBox θ ε (tubeCell L j) → tubeCell L j = tubeCell L m := fun {j} hj => by
    refine (eq_or_eq_of_inCell h3 (fun v hv => (hin v hv).1) (fun v hv => (hin v hv).2) hl hne
      fun v hv => inCell_of_mem_cellBox hmono (isGridFace_of_mem_tets hs) hw (ew.symm ▸ hj)
        (hFw v hv)).resolve_left fun e => ?_
    exact (mem_sdiff.1 hc).2 (e ▸ tubeCell_mem L h.length_pos)
  obtain ⟨i, s', hs', hd⟩ := h.exists_direction k
  have e := congrArg (coord · i) ((eqcell hpA).trans (eqcell hpB).symm)
  simp only [(coord_middle k i).1, (coord_middle k i).2, hd, if_pos] at e
  rcases (abs_eq zero_le_one).1 hs' with rfl | rfl <;> omega

/-- The disc of a spanning pattern has its rim on the tube, crossing each meridian once. -/
theorem rimOnTube (h0 : 0 < ε) (h1 : 2 * ε < θ) (h2 : θ < 1 - 2 * ε) (hR : P.IsReduced)
    (hc : P.IsConnected) (hS : P.IsSpanning (meridians L)) :
    RimOnTube L.length (fun k => coord (point L k)) ε (cut L θ) P.disc
      ((exterior L).realize (GridPoint.place θ ε) ∘ TetraComplex.place) := by
  show RimOnTube L.length (fun k => coord (point L k)) ε (cut L θ) P.disc (pos L θ ε)
  have hn := h.length_pos
  have hmono : StrictMono (plane θ ε) := plane_strictMono h0 (by linarith) (by linarith)
  have hD := h.isTubeData h0 h1 h2
  have hM := h.hasEqualParity_meridians
  have hK := h.isPseudoManifold_exterior
  have hx : PLDisc.IsEmbedded P.disc (pos L θ ε) :=
    hR.isEmbedded_disc (isEmbeddedAt_kuhnComplex hmono _)
  have hsec : ∀ k, meridianSection (fun k => coord (point L k)) ε (cut L θ) k =
      cellBox θ ε (tubeCell L (3 * k + 1)) ∩ cellBox θ ε (tubeCell L (3 * k + 2)) :=
    fun k => (h.cellBox_inter_eq_meridianSection (by linarith) (by linarith) k).symm
  -- the point on a meridian
  have hone : ∀ k < L.length, ∃ y ∈ vertices (boundary P.disc),
      pos L θ ε y ∈ meridianSection (fun k => coord (point L k)) ε (cut L θ) k ∧
      (∀ v ∈ y.1, InCell v (tubeCell L (3 * k + 1))) ∧
      ∀ z ∈ P.pts, z.1 ∈ meridian L k → z = y := by
    intro k hk
    have hμ : meridian L k ∈ meridians L := mem_image_of_mem _ (mem_range.2 hk)
    obtain ⟨y, hy⟩ := card_eq_one.1 (hS.2 _ hμ)
    obtain ⟨hyp, hyμ⟩ := mem_filter.1 (hy.symm ▸ mem_singleton_self y)
    obtain ⟨F, hF, hF1⟩ := hM.isBoundaryEdge _ hμ _ hyμ
    have hi : P.IsIncidence F y := P.isIncidence_of_mem_trianglesAt hyp hF
    refine ⟨y, mem_vertices.2 ⟨_, hR.mem_boundary_disc.2 ⟨F, y, hi, ⟨hi.1, hF1⟩, rfl⟩,
      mem_insert_self _ _⟩, ?_, fun v hv => (h.inCell_of_mem_meridian hyμ hv).1,
      fun z hz hzμ => mem_singleton.1 (hy ▸ mem_filter.2 ⟨hz, hzμ⟩)⟩
    rw [hsec]
    exact ⟨(pos_mem_cellBox_iff hmono hyp).2 fun v hv => (h.inCell_of_mem_meridian hyμ hv).1,
      (pos_mem_cellBox_iff hmono hyp).2 fun v hv => (h.inCell_of_mem_meridian hyμ hv).2⟩
  obtain ⟨y₀, hy₀, -, hy₀A, -⟩ := hone 0 hn
  have hne : (boundary P.disc).Nonempty := by
    obtain ⟨e, he, -⟩ := mem_vertices.1 hy₀
    exact ⟨e, he⟩
  have hdisc : IsDisc P.disc := isDisc_of_eulerChar_eq_one hx.card_eq
    (fun e he => hR.degree_disc_le hK he) (hR.isConnected_disc hK hc) hne
    ((isAcyclic_iff_eulerChar_eq_one hx.card_eq (fun e he => hR.degree_disc_le hK he)
      (hR.isConnected_disc hK hc) hne).1 (hR.isAcyclic_disc hS.1))
  have hmem : ∀ {y}, y ∈ vertices (boundary P.disc) → y ∈ P.pts := fun {y} hy => by
    obtain ⟨e, he, hye⟩ := mem_vertices.1 hy
    obtain ⟨F, z, hi, -, rfl⟩ := hR.mem_boundary_disc.1 he
    simp only [mem_insert, mem_singleton] at hye
    rcases hye with rfl | rfl
    exacts [hi.2.1, hi.partner.2.1]
  have htube := h.forall_isArcOnTube hR hdisc hy₀ (by
    obtain ⟨v, hv⟩ := card_pos.1 (show 0 < y₀.1.card by rw [P.card_fst (hmem hy₀)]; norm_num)
    exact ⟨v, hv, _, hy₀A v hv⟩)
  -- a point on a section is on the side of the meridian
  have hside : ∀ {a}, a ∈ vertices (boundary P.disc) → ∀ {k},
      pos L θ ε a ∈ meridianSection (fun k => coord (point L k)) ε (cut L θ) k →
      ∃ p q c, a.1 = {p, q} ∧ p ≠ q ∧ (∀ i, coord p i ≤ coord q i) ∧ a.1 ∈ meridian L k ∧
        c ∈ exteriorCells L ∧ ∀ v ∈ a.1, InCell v c := by
    intro a ha k hk
    obtain ⟨e, he, hae⟩ := mem_vertices.1 ha
    obtain ⟨F, y, c, m, l, hi, rfl, -, -, hc, -, -, -, hin⟩ := htube e he
    have haF : a.1 ⊆ F := by
      simp only [mem_insert, mem_singleton] at hae
      rcases hae with rfl | rfl
      exacts [hi.2.2, hi.partner.2.2]
    rw [hsec] at hk
    obtain ⟨p, q, e', hpq, hle, hμ⟩ := h.exists_side (hmem ha) hc (fun v hv => (hin v (haF hv)).1)
      ((pos_mem_cellBox_iff hmono (hmem ha)).1 hk.1) ((pos_mem_cellBox_iff hmono (hmem ha)).1 hk.2)
    exact ⟨p, q, c, e', hpq, hle, hμ, hc, fun v hv => (hin v (haF hv)).1⟩
  have hmeet : ∀ e ∈ boundary P.disc, ∀ k < L.length, convexHull ℝ (pos L θ ε '' (e : Set _)) ∩
      meridianSection (fun k => coord (point L k)) ε (cut L θ) k ⊆ pos L θ ε '' (e : Set _) :=
    fun e he k _ => h.inter_section hmono h0 h1 h2 hR (htube e he) k
  refine ⟨fun e he => ?_, hmeet, fun k hk => ?_, fun a ha k hk heq => ?_, ?_⟩
  · obtain ⟨F, y, c, m, l, hi, rfl, -, -, hc, hm, -, -, hin⟩ := htube e he
    exact ⟨(m - 2) / 3 % L.length, Nat.mod_lt _ hn,
      h.hull_subset_corner hmono h0 h1 h2 hi hc hin rfl (by omega) (by omega)⟩
  · obtain ⟨y, hy, hys, -, huniq⟩ := hone k hk
    refine ⟨y, ⟨hy, hys⟩, fun a ⟨ha, has⟩ => ?_⟩
    obtain ⟨-, -, -, -, -, -, hμ, -⟩ := hside ha has
    exact huniq a (hmem ha) hμ
  · -- the centre is on no side
    have has : pos L θ ε a ∈ meridianSection (fun k => coord (point L k)) ε (cut L θ) k := by
      rw [show pos L θ ε a = _ from heq]
      exact stepPoint_mem h0.le
    obtain ⟨p, q, c, e, hpq, hle, hμ, hc, hin⟩ := hside ha has
    obtain ⟨hpA, hpB⟩ := h.inCell_of_mem_meridian hμ (show p ∈ a.1 by simp [e])
    obtain ⟨hqA, hqB⟩ := h.inCell_of_mem_meridian hμ (show q ∈ a.1 by simp [e])
    obtain ⟨j, hj0, -, -, hjne⟩ := h.exists_meridian_side hpq hle hpA hqA hpB hqB
      (hin p (by simp [e])) (hin q (by simp [e])) hc
    obtain ⟨i, s, hs, hd⟩ := h.exists_direction k
    obtain ⟨r, hrj, hri⟩ := exists_axis_ne j i
    obtain ⟨t, ht, hat, -⟩ := (exterior L).mem_edges.1 (P.mem_edges a (hmem ha))
    obtain ⟨-, ew⟩ := pos_weight (θ := θ) (ε := ε) (hmem ha) ht hat
    have hw' := TetraComplex.isWeight_place (P.card_fst (hmem ha))
    rw [(hw'.mono (x := GridPoint.place θ ε) hat).2, e] at ew
    have hsum : TetraComplex.place a p + TetraComplex.place a q = 1 := by
      rw [← sum_pair hpq, ← e]; exact hw'.sum_eq
    have hcoord : pos L θ ε a r = plane θ ε (coord p r) := by
      rw [← ew, sum_pair hpq]
      simp only [GridPoint.place, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hjne r hrj]
      rw [← add_mul, hsum, one_mul]
    rw [show pos L θ ε a = _ from heq] at hcoord
    have hr0 : direction L k r = 0 := by rw [hd, if_neg hri]
    simp only [direction] at hr0
    simp only [stepPoint, Pi.sub_apply, hr0, Int.cast_zero, mul_zero, add_zero] at hcoord
    have hpr := hpA r
    rw [(coord_middle k r).1, show direction L k r = 0 from hr0, add_zero] at hpr
    obtain ⟨f₀, f₁, -, -⟩ := plane_about θ ε (coord (point L k) r)
    rcases hpr with e' | e' <;> rw [e'] at hcoord <;> linarith
  · -- the two arcs at a point of a section go to its two sides
    intro e he f hf hef a hae haf k hk hak j hj hje hjf
    have ha : a ∈ vertices (boundary P.disc) := mem_vertices.2 ⟨e, he, hae⟩
    obtain ⟨p, q, -, epq, hpq, hle, hμ, -, -⟩ := hside ha hak
    obtain ⟨hpA, hpB⟩ := h.inCell_of_mem_meridian hμ (show p ∈ a.1 by simp [epq])
    obtain ⟨hqA, hqB⟩ := h.inCell_of_mem_meridian hμ (show q ∈ a.1 by simp [epq])
    have prev_ne : (k + L.length - 1) % L.length ≠ k % L.length := fun e' => by
      have h1' : (L.length - 1) % L.length = 0 % L.length := Nat.ModEq.add_left_cancel' k
        (show k + (L.length - 1) ≡ k + 0 [MOD L.length] by
          rwa [← Nat.add_sub_assoc (by omega)])
      have := h.four_le
      rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h1'
      omega
    have hA : tubeCell L (3 * k + 1 + 3 * L.length) = tubeCell L (3 * k + 1) :=
      tubeCell_congr L (Nat.add_mod_right _ _)
    -- the tube cell of an arc at `a` tells its corner
    have side : ∀ {g}, g ∈ boundary P.disc → a ∈ g →
        convexHull ℝ (pos L θ ε '' (g : Set _)) ⊆
          GridExterior.corner (fun k => coord (point L k)) ε (cut L θ) j →
        ∃ F y c l Z, g = {y, P.partner F y} ∧ P.IsIncidence F y ∧ a.1 ⊆ F ∧ F.card = 3 ∧
          IsGridFace coord F ∧ c ∈ exteriorCells L ∧
          (Z = tubeCell L (3 * k + 1) ∧ j = (k + L.length - 1) % L.length ∨
            Z = tubeCell L (3 * k + 2) ∧ j = k % L.length) ∧
          |coord Z l - coord c l| = 1 ∧ (∀ i, i ≠ l → coord Z i = coord c i) ∧
          ∀ v ∈ F, InCell v c ∧ InCell v Z := by
      intro g hg hag hgj
      obtain ⟨F, y, c, m, l, hi, rfl, h3, hgf, hc, -, hl, hne, hin⟩ := htube g hg
      have haF : a.1 ⊆ F := by
        simp only [mem_insert, mem_singleton] at hag
        rcases hag with rfl | rfl
        exacts [hi.2.2, hi.partner.2.2]
      refine ⟨F, y, c, l, tubeCell L m, rfl, hi, haF, h3, hgf, hc, ?_, hl, hne, hin⟩
      refine (h.eq_middle hpA hpB (hin p (haF (by simp [epq]))).2).imp (fun e' => ⟨e', ?_⟩)
        fun e' => ⟨e', ?_⟩
      · refine hD.corner_unique hx hg (hmeet _ hg) hj (Nat.mod_lt _ hn) hgj
          (h.hull_subset_corner hmono h0 h1 h2 hi hc hin
            (a := 3 * k + 1 + 3 * L.length) ?_ (by omega) (by omega))
        rw [hA, e']
      · exact hD.corner_unique hx hg (hmeet _ hg) hj (Nat.mod_lt _ hn) hgj
          (h.hull_subset_corner hmono h0 h1 h2 hi hc hin e'.symm (by omega) (by omega))
    obtain ⟨F, y, c, l, Z, rfl, hi, haF, h3, hgf, hc, hZ, hl, hne, hin⟩ := side he hae hje
    obtain ⟨F', y', c', l', Z', rfl, hi', haF', h3', hgf', hc', hZ', hl', hne', hin'⟩ :=
      side hf haf hjf
    obtain rfl : Z' = Z := by
      rcases hZ with ⟨rfl, e₁⟩ | ⟨rfl, e₁⟩ <;> rcases hZ' with ⟨rfl, e₂⟩ | ⟨rfl, e₂⟩
      exacts [rfl, absurd (e₁.symm.trans e₂) prev_ne, absurd (e₂.symm.trans e₁) prev_ne, rfl]
    have hFF := h.triangle_unique (hZ.imp And.left And.left) hpq hle hpA hqA hpB hqB hc hc' hl hne
      hl' hne' h3 h3' hgf hgf' hin hin' (haF (by simp [epq])) (haF (by simp [epq]))
      (haF' (by simp [epq])) (haF' (by simp [epq]))
    subst hFF
    refine hef ?_
    simp only [mem_insert, mem_singleton] at hae haf
    rcases hae with rfl | rfl <;> rcases haf with e' | e'
    · rw [e']
    · rw [e', hi'.partner_partner, Finset.pair_comm]
    · rw [← e', hi.partner_partner, Finset.pair_comm]
    · rw [hi.partner_inj hi' e']

/-- The vertices of a lattice polygon make an embedded polygon. -/
theorem isEmbedded_polygon :
    Polygon.IsEmbedded L.length fun k => latticePoint (coord (point L k)) := by
  have hD := h.isTubeData (ε := 1 / 16) (θ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨h.length_pos, by rw [point_congr L (Nat.modEq_zero_iff_dvd.2 dvd_rfl)],
    fun i hi j hj a ha b hb e => ?_⟩
  have key : ∀ l,
      |(coord (point L i) l + a * ((coord (point L (i + 1)) - coord (point L i)) l : ℤ) : ℝ) -
        (coord (point L j) l + b * ((coord (point L (j + 1)) - coord (point L j)) l : ℤ))| ≤ 0 :=
    fun l => by
      have := congrArg (fun w : E => w l) e
      simp only [latticePoint, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at this
      rw [Pi.sub_apply, Pi.sub_apply]
      push_cast
      rw [this, sub_self, abs_zero]
  by_cases hij : i = j
  · subst hij
    refine ⟨rfl, ?_⟩
    obtain ⟨c, hc, -⟩ := hD.isUnitStep i
    have := abs_nonpos_iff.1 (key c)
    rcases hc with hc | hc <;> rw [hc] at this <;> push_cast at this <;> linarith
  exfalso
  obtain ⟨e₁, e₂⟩ := eq_add_of_near (by norm_num) (hD.isUnitStep i) (hD.isUnitStep j) ha.1
    (by linarith [ha.2]) hb.1 (by linarith [hb.2]) key
    fun e' => hij (hD.injOn hi hj e')
  refine h.not_modEq_add_two i ?_
  have h₁ : j ≡ i + 1 [MOD L.length] :=
    h.modEq_of_point_eq (coord_injective (by rw [e₁]; abel))
  have h₂ : j + 1 ≡ i [MOD L.length] :=
    h.modEq_of_point_eq (coord_injective (by
      rw [e₁] at e₂; linear_combination (norm := abel) e₂))
  exact ((h₁.add_right 1).symm.trans h₂)

/-- A lattice polygon with a spanning pattern in its exterior is unknotted. -/
theorem isUnknot_of_isSpanning (hR : P.IsReduced) (hc : P.IsConnected)
    (hS : P.IsSpanning (meridians L)) {K : Knot}
    (hK : K.type = Polygon.type _ h.isEmbedded_polygon) : K.1.IsUnknot := by
  have hP := h.isPseudoManifold_exterior
  exact (h.isTubeData (ε := 1 / 16) (θ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)).isUnknot
    (hR.isEmbedded_disc (isEmbeddedAt_kuhnComplex
      (plane_strictMono (by norm_num) (by norm_num) (by norm_num)) _))
    (fun e he => hR.degree_disc_le hP he) (hR.isConnected_disc hP hc) (hR.isAcyclic_disc hS.1)
    (h.rimOnTube (by norm_num) (by norm_num) (by norm_num) hR hc hS) h.isEmbedded_polygon hK

end IsLatticePolygon

end Canon
