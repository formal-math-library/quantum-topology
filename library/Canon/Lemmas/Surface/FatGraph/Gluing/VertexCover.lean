/-
The covers of the collars of the vertices in the thickening of a blown up fat graph.
-/
import Canon.Lemmas.Surface.FatGraph.DartPaths
import Canon.Lemmas.Surface.FatGraph.Gluing.Band
import Canon.Lemmas.Surface.FatGraph.Junction

/-!
# Collars of vertices

The band round a vertex, without infinity, is a map of a convex set of places and levels to the
thickening of the blown up graph.  It carries the points `(1 + 2k, root)` to the vertices of the
blown up graph at the vertex, the segments up from them to the halves of the edges and the
segments between them to the arcs of the circle.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

## Main definitions

* `Surface.FatGraph.coverSet`, `Surface.FatGraph.cover`: the places and their map.
* `Surface.FatGraph.coverPath`: the image of a segment.
* `Surface.FatGraph.rootPt`, `Surface.FatGraph.rootPath`, `Surface.FatGraph.halfEdge`.

## Main results

* `Surface.FatGraph.sameClass_coverPath`: paths in the places have the class of the segment.
* `Surface.FatGraph.sameClass_edge`, `Surface.FatGraph.sameClass_circleArc`.
-/

noncomputable section

open Classical Set OnePoint unitInterval
open scoped Topology

namespace Surface

namespace FatGraph

variable {G : FatGraph}

theorem toThickening_mk_eq (d : G.Dart) (t : I) :
    G.toThickening (Space.mk d t) = G.stripPt d t 0 := by
  rw [stripPt, projIcc_val, Real.toNNReal_zero]
  rfl

/-- The places of the collar of a vertex. -/
def coverSet (G : FatGraph) (d : G.Dart) : Set (ℝ × ℝ) :=
  univ ×ˢ if d ∈ G.marked then Ioc (0 : ℝ) 1 else Icc 0 1

theorem mem_coverSet_iff {d : G.Dart} {p : ℝ × ℝ} :
    p ∈ G.coverSet d ↔ p.2 ∈ Icc (0 : ℝ) 1 ∧ (d ∈ G.marked → 0 < p.2) := by
  by_cases h : d ∈ G.marked <;> simp [coverSet, h]
  exact ⟨fun a => ⟨⟨a.1.le, a.2⟩, a.1⟩, fun a => ⟨a.2, a.1.2⟩⟩

theorem convex_coverSet (d : G.Dart) : Convex ℝ (G.coverSet d) := by
  refine convex_univ.prod ?_
  split_ifs
  exacts [convex_Ioc _ _, convex_Icc _ _]

instance (d : G.Dart) : ContractibleSpace (G.coverSet d) :=
  (convex_coverSet d).contractibleSpace
    ⟨((0 : ℝ), 1), mem_coverSet_iff.2 ⟨⟨zero_le_one, le_rfl⟩, fun _ => one_pos⟩⟩

theorem vertexBand_ne_infty {d : G.Dart} (p : G.coverSet d) :
    G.vertexBand d p.1.1 p.1.2 ≠ ∞ := by
  obtain ⟨h1, h2⟩ := mem_coverSet_iff.1 p.2
  rw [Ne, vertexBand_eq_infty_iff h1.1]
  exact fun h => (h2 h.2).ne' h.1

/-- The point of the collar at a place. -/
def coverFun (G : FatGraph) (d : G.Dart) (p : G.coverSet d) : G.blowUp.Thickening :=
  (ne_infty_iff_exists.1 (vertexBand_ne_infty p)).choose

theorem coe_coverFun (d : G.Dart) (p : G.coverSet d) :
    (↑(G.coverFun d p) : OnePoint G.blowUp.Thickening) = G.vertexBand d p.1.1 p.1.2 :=
  (ne_infty_iff_exists.1 (vertexBand_ne_infty p)).choose_spec

/-- The collar of a vertex. -/
def cover (G : FatGraph) (d : G.Dart) : C(G.coverSet d, G.blowUp.Thickening) where
  toFun := G.coverFun d
  continuous_toFun := by
    refine (isOpenEmbedding_coe (X := G.blowUp.Thickening)).isInducing.continuous_iff.2 ?_
    refine ((continuousOn_vertexBand d).comp_continuous continuous_subtype_val fun p =>
      ⟨trivial, (mem_coverSet_iff.1 p.2).1⟩).congr fun p => (coe_coverFun d p).symm

theorem coe_cover (d : G.Dart) (p : G.coverSet d) :
    (↑(G.cover d p) : OnePoint G.blowUp.Thickening) = G.vertexBand d p.1.1 p.1.2 :=
  coe_coverFun d p

/-- The segment between two places. -/
def coverSegment {d : G.Dart} (p q : G.coverSet d) : Path p q where
  toFun t := ⟨AffineMap.lineMap p.1 q.1 (t : ℝ), (convex_coverSet d).lineMap_mem p.2 q.2 t.2⟩
  continuous_toFun := (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _
  source' := by simp
  target' := by simp

/-- The image of a segment of places. -/
def coverPath {d : G.Dart} (p q : G.coverSet d) : Path (G.cover d p) (G.cover d q) :=
  (coverSegment p q).map (G.cover d).continuous

theorem coe_coverPath {d : G.Dart} (p q : G.coverSet d) (t : I) :
    (↑(coverPath p q t) : OnePoint G.blowUp.Thickening) =
      G.vertexBand d ((1 - (t : ℝ)) * p.1.1 + t * q.1.1) ((1 - (t : ℝ)) * p.1.2 + t * q.1.2) := by
  refine (coe_cover d _).trans ?_
  show G.vertexBand d (AffineMap.lineMap p.1 q.1 (t : ℝ)).1
    (AffineMap.lineMap p.1 q.1 (t : ℝ)).2 = _
  simp [AffineMap.lineMap_apply_module]

/-- A path in the places has the class of the segment. -/
theorem sameClass_coverPath {d : G.Dart} {p q : G.coverSet d} (γ : Path p q)
    {x y : G.blowUp.Thickening} {γ' : Path x y} (h : ∀ t, γ' t = G.cover d (γ t)) :
    γ'.SameClass (coverPath p q) :=
  Path.sameClass_of_factor (G.cover d) γ (coverSegment p q) h fun _ => rfl

theorem coverPath_trans {d : G.Dart} (p q r : G.coverSet d) :
    ((coverPath p q).trans (coverPath q r)).SameClass (coverPath p r) :=
  sameClass_coverPath ((coverSegment p q).trans (coverSegment q r))
    (trans_factor (G.cover d) (fun _ => rfl) fun _ => rfl)

theorem coverPath_symm {d : G.Dart} (p q : G.coverSet d) :
    (coverPath p q).symm.SameClass (coverPath q p) :=
  sameClass_coverPath (coverSegment p q).symm fun _ => rfl

theorem coverPath_self {d : G.Dart} (p : G.coverSet d) :
    (coverPath p p).SameClass (Path.refl (G.cover d p)) :=
  (sameClass_coverPath (Path.refl p) fun _ => rfl).symm

/-- The collar read from another dart of the vertex. -/
theorem cover_zpow {d e : G.Dart} {n : ℤ} (he : (G.σ ^ n) d = e) (p : G.coverSet e)
    (q : G.coverSet d) (h1 : q.1.1 = p.1.1 + 2 * n) (h2 : q.1.2 = p.1.2) :
    G.cover e p = G.cover d q := by
  subst he
  apply OnePoint.coe_injective
  rw [coe_cover, coe_cover, vertexBand_zpow, h1, h2]

theorem coverPath_zpow {d e : G.Dart} {n : ℤ} (he : (G.σ ^ n) d = e) {p q : G.coverSet e}
    {p' q' : G.coverSet d} (hp : p'.1 = (p.1.1 + 2 * n, p.1.2))
    (hq : q'.1 = (q.1.1 + 2 * n, q.1.2)) :
    (coverPath p q).SameClass (coverPath p' q') := by
  refine Path.sameClass_of_forall fun t => cover_zpow he _ _ ?_ ?_ <;>
    simp [coverSegment, AffineMap.lineMap_apply_module, hp, hq]
  ring

/-! ### Roots, halves of edges and circles -/

/-- The level of the graph in the collar: the vertex or the circle. -/
def rootLevel (G : FatGraph) (d : G.Dart) : ℝ :=
  if d ∈ G.marked then 1 / 2 else 0

theorem rootLevel_mem (d : G.Dart) (x : ℝ) : (x, G.rootLevel d) ∈ G.coverSet d := by
  by_cases h : d ∈ G.marked <;> simp [mem_coverSet_iff, rootLevel, h]
  norm_num

theorem marked_zpow (d : G.Dart) (k : ℤ) : (G.σ ^ k) d ∈ G.marked ↔ d ∈ G.marked :=
  (SameVertex.mem_marked (a := d) ⟨k, rfl⟩).symm

theorem rootLevel_zpow (d : G.Dart) (k : ℤ) : G.rootLevel ((G.σ ^ k) d) = G.rootLevel d := by
  simp [rootLevel, marked_zpow]

/-- The place of the vertex at the dart `k` steps on. -/
def rootPt (d : G.Dart) (k : ℤ) : G.coverSet d :=
  ⟨(1 + 2 * k, G.rootLevel d), G.rootLevel_mem d _⟩

theorem cover_rootPt_zero (d : G.Dart) :
    G.cover d (rootPt d 0) = G.blowUp.toThickening (Space.mk (.inl d) 0) := by
  apply OnePoint.coe_injective
  rw [coe_cover]
  simp only [rootPt, Int.cast_zero, mul_zero, add_zero]
  rw [vertexBand_of_mem d ⟨by norm_num, le_rfl⟩, vertexSector]
  by_cases h : d ∈ G.marked
  · rw [dif_pos h, if_neg (by simp [rootLevel, h]), if_neg (by simp [rootLevel, h]), vertexPt_one,
      if_pos h]
    simp [rootLevel, h, outerDepth, stripPt, edgeDart, toThickening, Space.mk, Thickening.mk]
    rfl
  · rw [dif_neg h, vertexPt_one, if_neg h]
    simp [rootLevel, h, stripPt, edgeDart, toThickening, Space.mk, Thickening.mk]
    rfl

theorem cover_rootPt (d : G.Dart) (k : ℤ) :
    G.cover d (rootPt d k) =
      G.blowUp.toThickening (Space.mk (.inl ((G.σ ^ k) d)) 0) := by
  rw [← cover_rootPt_zero]
  refine (cover_zpow (n := k) rfl _ _ ?_ ?_).symm <;> simp [rootPt, rootLevel_zpow]

/-- The path between two vertices along the collar. -/
def rootPath (d : G.Dart) (n m : ℤ) :
    Path (G.cover d (rootPt d n)) (G.cover d (rootPt d m)) :=
  coverPath (rootPt d n) (rootPt d m)

theorem rootPath_zpow (d : G.Dart) (k n m : ℤ) :
    (rootPath ((G.σ ^ k) d) n m).SameClass (rootPath d (n + k) (m + k)) := by
  refine coverPath_zpow (n := k) rfl ?_ ?_ <;>
    simp [rootPt, rootLevel_zpow, mul_add, add_assoc]

/-- At an unmarked vertex the root is one point. -/
theorem rootPath_of_notMem {d : G.Dart} (hd : d ∉ G.marked) (n m : ℤ) :
    (rootPath d n m).SameClass (Path.refl (G.cover d (rootPt d n))) := by
  refine Path.sameClass_of_forall fun t => OnePoint.coe_injective ?_
  show _ = ((G.cover d (rootPt d n) : G.blowUp.Thickening) : OnePoint G.blowUp.Thickening)
  simp only [rootPath, coe_coverPath, coe_cover]
  simp [rootPt, rootLevel, hd, vertexBand_zero_eq hd]

/-- The middle of an edge. -/
def midPt (d : G.Dart) : G.coverSet d :=
  ⟨(1, 1), mem_coverSet_iff.2 ⟨⟨zero_le_one, le_rfl⟩, fun _ => one_pos⟩⟩

theorem cover_midPt (d : G.Dart) :
    G.cover d (midPt d) = G.blowUp.stripPt (G.edgeDart d) (1 / 2) 0 := by
  apply OnePoint.coe_injective
  rw [coe_cover, show (midPt d).1 = ((1 : ℝ), (1 : ℝ)) from rfl,
    vertexBand_of_mem d ⟨by norm_num, le_rfl⟩, vertexSector_one, vertexPt_one]
  by_cases h : d ∈ G.marked <;> norm_num [h, outerDepth]

theorem cover_midPt_τ (d : G.Dart) : G.cover (G.τ d) (midPt (G.τ d)) = G.cover d (midPt d) := by
  rw [cover_midPt, cover_midPt, stripPt_bottom (G := G.blowUp) (G.edgeDart d) _ le_rfl,
    τ_edgeDart]
  norm_num

/-- The half of an edge from the root to the middle. -/
def halfEdge (d : G.Dart) : Path (G.cover d (rootPt d 0)) (G.cover d (midPt d)) :=
  coverPath (rootPt d 0) (midPt d)

theorem halfEdge_apply (d : G.Dart) (t : I) :
    halfEdge d t = G.blowUp.stripPt (G.edgeDart d) ((t : ℝ) / 2) 0 := by
  apply OnePoint.coe_injective
  rw [halfEdge, coe_coverPath]
  simp only [rootPt, midPt, Int.cast_zero, mul_zero, add_zero, mul_one]
  rw [show 1 - (t : ℝ) + t = 1 by ring, vertexBand_of_mem d ⟨by norm_num, le_rfl⟩, vertexSector]
  have h0 := t.2.1
  have h1 := t.2.2
  by_cases h : d ∈ G.marked
  · rw [dif_pos h, if_neg (by simp only [rootLevel, h, if_true]; linarith),
      if_neg (by simp only [rootLevel, h, if_true]; linarith), vertexPt_one, if_pos h]
    congr 2
    rw [outerDepth, rootLevel, if_pos h, min_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · rw [dif_neg h, vertexPt_one, if_neg h]
    congr 2
    simp [rootLevel, h]

/-- An edge is its two halves. -/
theorem sameClass_edge (d : G.Dart) :
    ((isWalk_singleton (G := G.blowUp) (.inl d)).toPath.map
      G.blowUp.toThickening.continuous).SameClass
      ((halfEdge d).trans ((halfEdge (G.τ d)).symm.cast (cover_midPt_τ d).symm rfl)) := by
  let f : C(ℝ, G.blowUp.Thickening) := ⟨fun x => G.blowUp.stripPt (G.edgeDart d) x 0,
    (G.blowUp.continuous_stripPt _).comp₂ continuous_id continuous_const⟩
  refine Path.sameClass_of_factor f (Path.segment (0 : ℝ) 1)
    ((Path.segment (0 : ℝ) (1 / 2)).trans (Path.segment (1 / 2 : ℝ) 1)) (fun t => ?_)
    (trans_factor f (fun t => ?_) fun t => ?_)
  · refine (congrArg G.blowUp.toThickening (toPath_singleton _ t)).trans
      ((toThickening_mk_eq _ t).trans ?_)
    simp [f, Path.segment_apply, AffineMap.lineMap_apply_module]
    rfl
  · rw [halfEdge_apply]
    simp [f, Path.segment_apply, AffineMap.lineMap_apply_module, div_eq_mul_inv, mul_comm]
  · rw [Path.cast_coe, Path.symm_apply, Function.comp_apply, halfEdge_apply,
      stripPt_bottom (G := G.blowUp) _ _ le_rfl, τ_edgeDart, G.τ_τ]
    simp [f, Path.segment_apply, AffineMap.lineMap_apply_module]
    congr 1
    ring

/-- A dart of a circle, from one vertex to the next. -/
theorem sameClass_circle {d : G.Dart} (h : d ∈ G.marked) :
    ((isWalk_singleton (G := G.blowUp) (.inr (⟨d, h⟩, true))).toPath.map
      G.blowUp.toThickening.continuous).SameClass (rootPath d 0 1) := by
  have hσ : G.σ d ∈ G.marked := (G.σ_mem_marked d).2 h
  refine Path.sameClass_of_forall fun t => OnePoint.coe_injective ?_
  rw [rootPath, coe_coverPath]
  refine (congrArg (fun z => (↑(G.blowUp.toThickening z) : OnePoint G.blowUp.Thickening))
    (toPath_singleton _ t)).trans ((congrArg _ (toThickening_mk_eq _ t)).trans ?_)
  have hv : 2 * (t : ℝ) - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  simp only [rootPt, rootLevel, h, if_true, Int.cast_zero, Int.cast_one]
  rw [show (1 - (t : ℝ)) * (1 + 2 * 0) + t * (1 + 2 * 1) = 2 * ((1 : ℤ) : ℝ) + (2 * t - 1) by
      push_cast; ring,
    show (1 - (t : ℝ)) * (1 / 2) + t * (1 / 2) = 1 / 2 by ring, vertexBand_eq hv, zpow_one,
    vertexSector, dif_pos hσ, if_neg (by norm_num), if_neg (by norm_num), vertexPt, dif_pos hσ,
    show outerDepth (1 / 2) = 0 by norm_num [outerDepth],
    if_pos (by linarith [abs_le.2 hv])]
  simp only [circleDart, Equiv.symm_apply_apply, sub_zero]
  rw [show 1 / 2 + (2 * (t : ℝ) - 1) / 2 = t by ring]

/-- An empty walk stays at its vertex. -/
theorem sameClass_nil {d : G.Dart} {v : G.blowUp.Dart} {l : List G.blowUp.Dart}
    (h : G.blowUp.IsWalk (G.edgeDart d) l v) (hl : l = []) :
    (h.toPath.map G.blowUp.toThickening.continuous).SameClass
      (Path.refl (G.cover d (rootPt d 0))) := by
  subst hl
  refine Path.sameClass_of_forall fun t => ?_
  exact (congrArg G.blowUp.toThickening (IsWalk.toPath_nil h t)).trans (cover_rootPt_zero d).symm

/-- The arc of a circle. -/
theorem sameClass_circleArc (k : ℕ) (d : G.Dart) :
    ((isWalk_circleArc (H := G) k d).toPath.map G.blowUp.toThickening.continuous).SameClass
      (rootPath d 0 k) := by
  by_cases hd : d ∈ G.marked
  swap
  · exact (sameClass_nil _ (circleArc_of_notMem hd k)).trans (rootPath_of_notMem hd 0 k).symm
  induction k generalizing d with
  | zero => exact (sameClass_nil _ rfl).trans (coverPath_self (rootPt d 0)).symm
  | succ k ih =>
    have h1 := isWalk_singleton (G := G.blowUp) (.inr (⟨d, hd⟩, true))
    have h2 : G.blowUp.IsWalk (G.blowUp.τ (.inr (⟨d, hd⟩, true))) (G.circleArc k (G.σ d))
        (G.edgeDart ((G.σ ^ k) (G.σ d))) :=
      (isWalk_circleArc (H := G) k (G.σ d)).congr_start (blowUp_sameVertex_inr_inl ⟨d, hd⟩)
    have e : G.circleArc (k + 1) d =
        ([.inr (⟨d, hd⟩, true)] : List G.blowUp.Dart) ++ G.circleArc k (G.σ d) := by
      rw [circleArc, dif_pos hd]
      rfl
    have s0 : ((isWalk_circleArc (H := G) (k + 1) d).toPath.map
        G.blowUp.toThickening.continuous).SameClass
        ((h1.append h2).toPath.map G.blowUp.toThickening.continuous) := by
      refine Path.sameClass_of_forall fun t => ?_
      show G.blowUp.toThickening (G.blowUp.pathPoint _ (G.circleArc (k + 1) d) _) = _
      rw [e]
      exact congrArg G.blowUp.toThickening
        (IsWalk.pathPoint_congr (h1.append h2) (blowUp_sameVertex_inl_inr hd) _)
    have s1 : (h2.toPath.map G.blowUp.toThickening.continuous).SameClass
        (rootPath (G.σ d) 0 k) :=
      (Path.sameClass_of_forall fun t =>
        congrArg G.blowUp.toThickening (IsWalk.toPath_congr_start
            (isWalk_circleArc (H := G) k (G.σ d))
          (blowUp_sameVertex_inr_inl ⟨d, hd⟩) t)).trans
        (ih (G.σ d) ((G.σ_mem_marked d).2 hd))
    have s2 : (rootPath (G.σ d) 0 k).SameClass (rootPath d 1 ((k + 1 : ℕ) : ℤ)) := by
      have := rootPath_zpow d 1 0 k
      rwa [zpow_one, zero_add, ← Nat.cast_succ] at this
    refine s0.trans (Path.SameClass.trans ?_
      (((sameClass_circle hd).comp (s1.trans s2)).trans (coverPath_trans _ _ _)))
    rw [← Path.map_trans]
    exact (Path.sameClass_of_homotopic (h1.homotopic_toPath_append h2)).image _

end FatGraph

end Surface

end
