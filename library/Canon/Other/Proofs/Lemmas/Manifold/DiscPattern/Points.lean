import Canon.Other.Proofs.Lemmas.Manifold.DiscPattern.Arcs

/-!
# The points of a cut disc on the edges of a placed complex

The vertices of a cut disc on an edge are numbered by their distance from its lesser end.
The order is that of the barycentric coordinate at the greater end.

## Main definitions

* `Canon.DiscPattern.edgePoints`: the points with their edges and numbers.
* `Canon.DiscPattern.pointOf`: the point of space of a numbered point.

## Main results

* `Canon.DiscPattern.rank_lt_iff`: the order along an edge.
* `Canon.DiscPattern.IsCutDisc.edge_unique`: a vertex lies on one edge at most.
-/

noncomputable section

namespace Canon.DiscPattern

open Finset TriangleSurface TetraComplex

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {x : V → E} [DecidableEq E]
  {T T' : Finset (Finset E)}

/-- The place of the least vertex of a set. -/
def origin (x : V → E) (e : Finset V) : E :=
  if h : e.Nonempty then x (e.min' h) else 0

/-- The number of a vertex along an edge: how many are nearer the lesser end. -/
def rank (x : V → E) (T' : Finset (Finset E)) (e : Finset V) (v : E) : ℤ :=
  ((faceVerts x T' e).filter fun u => dist (origin x e) u < dist (origin x e) v).card

/-- The points of a set of triangles on the edges, numbered along them. -/
def edgePoints (K : TetraComplex V) (x : V → E) (T' : Finset (Finset E)) :
    Finset (Finset V × ℤ) :=
  K.edges.biUnion fun e => (faceVerts x T' e).image fun v => (e, rank x T' e v)

open scoped Classical in
/-- The point of space of a numbered point. -/
def pointOf (x : V → E) (T' : Finset (Finset E)) (y : Finset V × ℤ) : E :=
  if h : ∃ v ∈ faceVerts x T' y.1, rank x T' y.1 v = y.2 then h.choose else 0

theorem mem_edgePoints {y : Finset V × ℤ} : y ∈ edgePoints K x T' ↔
    y.1 ∈ K.edges ∧ ∃ v ∈ faceVerts x T' y.1, rank x T' y.1 v = y.2 := by
  simp only [edgePoints, mem_biUnion, mem_image]
  constructor
  · rintro ⟨e, he, v, hv, rfl⟩
    exact ⟨he, v, hv, rfl⟩
  · rintro ⟨he, v, hv, hr⟩
    exact ⟨y.1, he, v, hv, Prod.ext rfl hr⟩

omit [DecidableEq E] in
private theorem sum_pair_coord (hK : K.IsEmbeddedAt x) {s : Finset V}
    (hs : s ∈ K.tets) {p q : V} (hpq : p ≠ q) (hes : ({p, q} : Finset V) ⊆ s) {v : E}
    (hv : v ∈ convexHull ℝ (x '' (({p, q} : Finset V) : Set V))) :
    hK.coord hs p v + hK.coord hs q v = 1 ∧ v = hK.coord hs p v • x p + hK.coord hs q v • x q := by
  have h0 := ((hK.mem_convexHull_iff hs hes).1 hv).2
  constructor
  · rw [← sum_pair hpq (f := fun c => hK.coord hs c v)]
    exact (sum_subset hes fun c hc hce => h0 c hc hce).trans (hK.sum_coord hs v)
  · rw [← sum_pair hpq (f := fun c => hK.coord hs c v • x c)]
    exact ((sum_subset hes fun c hc hce => by rw [h0 c hc hce, zero_smul]).trans
      (hK.sum_coord_smul hs v)).symm

/-- The numbers along an edge follow the coordinate at its greater end. -/
theorem rank_lt_iff (hK : K.IsEmbeddedAt x) {s : Finset V} (hs : s ∈ K.tets) {p q : V} (hpq : p < q)
    (hes : ({p, q} : Finset V) ⊆ s) {u v : E} (hu : u ∈ faceVerts x T' {p, q})
    (hv : v ∈ faceVerts x T' {p, q}) :
    rank x T' {p, q} u < rank x T' {p, q} v ↔ hK.coord hs q u < hK.coord hs q v := by
  have hp : p ∈ s := hes (by simp)
  have hq : q ∈ s := hes (by simp)
  have hne : x q ≠ x p := fun e => by
    have := congrArg (hK.coord hs q) e
    simp [hK.coord_vertex hs hq hq, hK.coord_vertex hs hp hq, hpq.ne'] at this
  have hor : origin x {p, q} = x p := by
    rw [origin, dif_pos (insert_nonempty _ _)]
    congr 1
    exact le_antisymm (min'_le _ _ (by simp)) (le_min' _ _ _ (by simp [hpq.le]))
  have hd : ∀ w ∈ faceVerts x T' {p, q}, dist (origin x {p, q}) w =
      hK.coord hs q w * ‖x q - x p‖ := fun w hw => by
    obtain ⟨h1, h2⟩ := sum_pair_coord hK hs hpq.ne hes (mem_faceVerts.1 hw).2
    have hn := ((hK.mem_convexHull_iff hs hes).1 (mem_faceVerts.1 hw).2).1 q hq
    conv_lhs => rw [hor, h2, eq_sub_of_add_eq h1]
    rw [dist_eq_norm, show x p - ((1 - hK.coord hs q w) • x p + hK.coord hs q w • x q) =
      -(hK.coord hs q w • (x q - x p)) by module, norm_neg, norm_smul, Real.norm_of_nonneg hn]
  have hlt : ∀ w ∈ faceVerts x T' {p, q}, ∀ w' ∈ faceVerts x T' {p, q},
      (dist (origin x {p, q}) w < dist (origin x {p, q}) w' ↔
        hK.coord hs q w < hK.coord hs q w') := fun w hw w' hw' => by
    rw [hd w hw, hd w' hw']
    exact mul_lt_mul_iff_left₀ (norm_pos_iff.2 (sub_ne_zero.2 hne))
  simp only [rank, Nat.cast_lt]
  refine ⟨fun h => ?_, fun h => card_lt_card ((Finset.ssubset_iff_of_subset fun w hw => ?_).2
    ⟨u, mem_filter.2 ⟨hu, (hlt u hu v hv).2 h⟩, fun hu' => lt_irrefl _ (mem_filter.1 hu').2⟩)⟩
  · by_contra hle
    refine h.not_ge (card_le_card fun w hw => ?_)
    obtain ⟨hw, hwv⟩ := mem_filter.1 hw
    exact mem_filter.2 ⟨hw, (hlt w hw u hu).2 (((hlt w hw v hv).1 hwv).trans_le (not_lt.1 hle))⟩
  · obtain ⟨hw, hwu⟩ := mem_filter.1 hw
    exact mem_filter.2 ⟨hw, (hlt w hw v hv).2 (((hlt w hw u hu).1 hwu).trans h)⟩

/-- Different vertices on an edge have different numbers. -/
theorem rank_injOn (hK : K.IsEmbeddedAt x) {e : Finset V} (he : e ∈ K.edges) :
    Set.InjOn (rank x T' e) (faceVerts x T' e : Set E) := fun u hu v hv h => by
  obtain ⟨s, hs, hes, he2⟩ := K.mem_edges.1 he
  obtain ⟨p, q, hne, rfl⟩ := card_eq_two.1 he2
  wlog hpq : p < q generalizing p q
  · rw [pair_comm] at hu hv h hes he he2
    exact this q p hne.symm he hu hv h hes he2 ((not_lt.1 hpq).lt_of_ne hne.symm)
  have hq : hK.coord hs q u = hK.coord hs q v := by
    rcases lt_trichotomy (hK.coord hs q u) (hK.coord hs q v) with hc | hc | hc
    · exact absurd h ((rank_lt_iff hK hs hpq hes hu hv).2 hc).ne
    · exact hc
    · exact absurd h ((rank_lt_iff hK hs hpq hes hv hu).2 hc).ne'
  obtain ⟨u1, u2⟩ := sum_pair_coord hK hs hne hes (mem_faceVerts.1 hu).2
  obtain ⟨v1, v2⟩ := sum_pair_coord hK hs hne hes (mem_faceVerts.1 hv).2
  rw [u2, v2, hq, show hK.coord hs p u = hK.coord hs p v by linarith]

theorem pointOf_mk (hK : K.IsEmbeddedAt x) {e : Finset V} (he : e ∈ K.edges) {v : E}
    (hv : v ∈ faceVerts x T' e) : pointOf x T' (e, rank x T' e v) = v := by
  classical
  have h : ∃ u ∈ faceVerts x T' e, rank x T' e u = rank x T' e v := ⟨v, hv, rfl⟩
  rw [pointOf, dif_pos h]
  exact rank_injOn hK he (mem_coe.2 h.choose_spec.1) (mem_coe.2 hv) h.choose_spec.2

/-- A numbered point is the number of its point of space. -/
theorem pointOf_spec {y : Finset V × ℤ} (hy : y ∈ edgePoints K x T') :
    pointOf x T' y ∈ faceVerts x T' y.1 ∧ rank x T' y.1 (pointOf x T' y) = y.2 := by
  classical
  obtain ⟨-, h⟩ := mem_edgePoints.1 hy
  rw [pointOf, dif_pos h]
  exact h.choose_spec

namespace IsCutDisc

variable {hK : K.IsEmbeddedAt x} (h : IsCutDisc hK T T')
include h

/-- A vertex lies on one edge at most. -/
theorem edge_unique {e e' : Finset V} (he : e ∈ K.edges) (he' : e' ∈ K.edges) {v : E}
    (hv : v ∈ vertices T') (hve : v ∈ convexHull ℝ (x '' (e : Set V)))
    (hve' : v ∈ convexHull ℝ (x '' (e' : Set V))) : e = e' := by
  by_contra hne
  obtain ⟨s, hs, hes, he2⟩ := K.mem_edges.1 he
  obtain ⟨t, ht, het, he2'⟩ := K.mem_edges.1 he'
  have hmem := hK.convexHull_inter hs ht hes het ⟨hve, hve'⟩
  obtain ⟨c, hc⟩ : ∃ c, (e ∩ e').card ≤ 1 ∧ c ∈ e ∩ e' := by
    obtain ⟨c, hc⟩ : (e ∩ e').Nonempty := by
      by_contra h0
      simp [not_nonempty_iff_eq_empty.1 h0] at hmem
    refine ⟨c, Nat.le_of_lt_succ ((card_lt_card ((Finset.ssubset_iff_of_subset
      inter_subset_left).2 (not_subset.1 fun hsub => hne ?_))).trans_eq he2), hc⟩
    exact eq_of_subset_of_card_le (fun z hz => (mem_inter.1 (hsub hz)).2) (by omega)
  refine h.ne_vertex hs (hes (mem_inter.1 hc.2).1) hv ?_
  rw [eq_singleton_iff_unique_mem.2 ⟨hc.2, fun d hd => card_le_one.1 hc.1 d hd c hc.2⟩] at hmem
  simpa using hmem

/-- The coordinates of a vertex at the ends of its edge are positive. -/
theorem coord_pos {e s : Finset V} (hs : s ∈ K.tets) (hes : e ⊆ s) (he2 : e.card = 2) {v : E}
    (hv : v ∈ faceVerts x T' e) {c : V} (hc : c ∈ e) : 0 < hK.coord hs c v := by
  obtain ⟨hvV, hve⟩ := mem_faceVerts.1 hv
  obtain ⟨hn, h0⟩ := (hK.mem_convexHull_iff hs hes).1 hve
  refine (hn c (hes hc)).lt_of_ne fun e0 => ?_
  obtain ⟨d, hd⟩ : ∃ d, e.erase c = {d} := card_eq_one.1 (by simp [hc, he2])
  refine h.ne_vertex hs (hes (mem_of_mem_erase (hd ▸ mem_singleton_self d))) hvV ?_
  have hmem : v ∈ convexHull ℝ (x '' (({d} : Finset V) : Set V)) := by
    rw [← hd]
    refine (hK.mem_convexHull_iff hs ((erase_subset _ _).trans hes)).2 ⟨hn, fun g hg hge => ?_⟩
    rcases eq_or_ne g c with rfl | hgc
    exacts [e0.symm, h0 g hg fun hge' => hge (mem_erase.2 ⟨hgc, hge'⟩)]
  simpa using hmem

end IsCutDisc

end Canon.DiscPattern
