/-
The compressed surface is tracked by the surface.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.Push
import Canon.Lemmas.NormalSurfaces.Knottedness.LiftGaps

/-!
# Compression is tracked

The points of a compressed surface come from the points of the surface, which stay where they
are, and from the points of the disc, which go to the start of its rim along its shadow. A run of
edges beside the pushed regions goes along the surface, and a segment of an edge between two
points goes along a segment or back along the shadow. So the compressed surface is tracked within
a bound read off the numbers of darts and points.

## Main results

* `PatternedComplex.Pattern.IsCompressor.isShortcut_surfaceStep`: steps go along the surface.
* `PatternedComplex.Pattern.IsShadow.isShortcut_gap`: gaps are walked in the split graph.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv LowDimensionalTopology.Tower StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {D : (C.cut P).Pattern}

variable (s : Point P.count → Bool) (b : Bool) (p₀ : Point P.count)

/-- The point of the surface at a node, the start of the rim at a vertex. -/
def nodeBase (p₀ : Point P.count) : P.SplitNode → Point P.count :=
  Sum.elim (fun u => u.1) fun _ => p₀

/-- The point of the surface at the tail of a dart of the complex cut twice. -/
noncomputable def cornerPoint : D.CutDart → Point P.count
  | .seg y => if y.2.1 = 0 then nodeBase p₀ (anchor s ((cutEquiv P).symm y.1)) else p₀
  | _ => p₀

variable (τ : Point D.count → List C.Vertex)

/-- The track at the tail of a dart of the complex cut twice. -/
noncomputable def cornerTrack : D.CutDart → List C.Vertex
  | .seg y =>
    if h : y.2.1 = 0 then [pointVertex (nodeBase p₀ (anchor s ((cutEquiv P).symm y.1)))]
    else τ ⟨y.1, ⟨y.2.1 - 1, by omega⟩⟩
  | .along q => τ q
  | .beside q => τ q

/-- The last vertex of the track at the tail of a dart. -/
noncomputable def cornerEnd : D.CutDart → C.Vertex
  | .seg y =>
    if y.2.1 = 0 then pointVertex (nodeBase p₀ (anchor s ((cutEquiv P).symm y.1)))
    else C.vertexOf (P.origin ((cutEquiv P).symm y.1))
  | .along q => C.vertexOf (P.origin (cutDart q))
  | .beside q => C.vertexOf (P.origin (cutDart q))

/-- The old dart in whose cell a dart of the complex cut twice lies. -/
noncomputable def oldDart (u : D.CutDart) : Fin C.size :=
  P.origin ((cutEquiv P).symm (D.origin u))

variable {s b p₀ τ} {B₀ : ℕ}

/-- Along a rim off the lakes beside the disc the old cell stays. -/
theorem cellSetoid_oldDart_cutNext {u : D.CutDart} (hu : ∀ q, u ≠ .beside q) :
    C.cellSetoid (oldDart u) (oldDart (D.cutNext u)) := by
  refine (SameCutCell.cellSetoid_origin ?_ : _)
  rw [SameCutCell, apply_symm_apply, apply_symm_apply]
  exact cellSetoid_of_sameRegion (D.sameRegion_origin_cutNext hu).1

/-- The first segment after a point of the surface starts at its copy on the side of the segment. -/
theorem segTail_place (p : Point P.count) : segTail s p.place = .inl (p, s p) := by
  rw [segTail, dif_neg (by simp [Point.place])]
  have : (⟨p.place.1, ⟨p.place.2.1 - 1, by
      have := p.2.2
      show p.2.1 + 1 - 1 < P.count p.1
      omega⟩⟩ : Point P.count) = p :=
    Point.ext_val rfl (show p.2.1 + 1 - 1 = p.2.1 by omega)
  simp only [this]

variable (s b p₀ τ) in
/-- The node at the start of a gap, with its track. -/
noncomputable def gapTail (x : Place P.count) (y : Place D.count) :
    P.SplitNode × List C.Vertex :=
  if h : y.2.1 = 0 then (segTail s x, [C.vertexOf x.1])
  else (.inl (p₀, b), τ ⟨y.1, ⟨y.2.1 - 1, by omega⟩⟩)

variable (s b p₀ τ) in
/-- The node at the end of a gap, with its track. -/
noncomputable def gapHead (x : Place P.count) (y : Place D.count) :
    P.SplitNode × List C.Vertex :=
  if h : y.2.1 < D.count y.1 then (.inl (p₀, b), τ ⟨y.1, ⟨y.2.1, h⟩⟩)
  else (segHead s x, [P.nodeVertex (segHead s x)])

namespace IsShadow

variable (hp : IsShadow B₀ s b p₀ τ) (hB : 1 ≤ B₀)
include hp hB

/-- Every corner has a track. -/
theorem isTrack_corner (u : D.CutDart) :
    IsTrack C.CellFill B₀ (cornerTrack s p₀ τ u) (pointVertex (cornerPoint s p₀ u))
      (cornerEnd s p₀ u) := by
  rcases u with y | q | q
  · by_cases h : y.2.1 = 0
    · simp only [cornerTrack, cornerPoint, cornerEnd, dif_pos h, if_pos h]
      exact (IsTrack.refl _).mono hB
    · simp only [cornerTrack, cornerPoint, cornerEnd, dif_neg h, if_neg h]
      exact hp.track ⟨y.1, ⟨y.2.1 - 1, by omega⟩⟩
  · exact hp.track q
  · exact hp.track q

/-- Two points of the disc one step apart are joined standing still. -/
theorem isShortcut_step {q q' : Point D.count} (h : D.SurfaceStep q q') :
    IsShortcut C.CellFill P.SurfaceStep pointVertex B₀ (τ q ++ (τ q').reverse) p₀ p₀ :=
  ⟨[p₀], rfl, rfl, List.isChain_singleton _, by simpa using hB, (hp.loop q q' h).symm⟩

/-- From a corner on the side of a cut to the point at the cut. -/
theorem isShortcut_toCut {y : Place D.count} {p : Point P.count}
    (hy : y.1 = cutEquiv P (.along p)) :
    IsShortcut C.CellFill P.SurfaceStep pointVertex B₀
        (cornerTrack s p₀ τ (.seg y) ++ [pointVertex p]) (cornerPoint s p₀ (.seg y)) p ∧
      cornerEnd s p₀ (D := D) (.seg y) = pointVertex p := by
  have e : (cutEquiv P).symm y.1 = .along p := by rw [hy, symm_apply_apply]
  by_cases h0 : y.2.1 = 0
  · simp only [cornerTrack, cornerPoint, cornerEnd, dif_pos h0, if_pos h0, e]
    refine ⟨⟨[p], rfl, rfl, List.isChain_singleton _, hB, ?_⟩, rfl⟩
    exact (MovesWithin.of_move (PathMove.repeated (F := C.CellFill) [] [] (pointVertex p))).symm
      |>.mono hB
  · simp only [cornerTrack, cornerPoint, cornerEnd, dif_neg h0, if_neg h0, e]
    exact ⟨hp.rim ⟨y.1, ⟨y.2.1 - 1, by omega⟩⟩ p (Or.inl e), rfl⟩

/-- A step along the edges beside the pushed regions. -/
theorem isShortcut_band {u : D.CutDart} (hu : ¬ InPushSet D s b u)
    (hf : InPushSet D s b (D.cutFlip u)) :
    IsShortcut C.CellFill P.SurfaceStep pointVertex (2 * B₀ + 5)
        (cornerTrack s p₀ τ u ++ (cornerTrack s p₀ τ (D.cutNext u)).reverse)
        (cornerPoint s p₀ u) (cornerPoint s p₀ (D.cutNext u)) ∧
      cornerEnd s p₀ u ∈ C.cellVertices (oldDart u) ∧
      cornerEnd s p₀ (D.cutNext u) ∈ C.cellVertices (oldDart u) := by
  rcases u with y | q | q
  rotate_left
  · have hne : (D.arc q).place.2.1 ≠ 0 := by simp [Point.place]
    have hq : (⟨(D.arc q).place.1, ⟨(D.arc q).place.2.1 - 1, by
        have := (D.arc q).2.2
        show (D.arc q).2.1 + 1 - 1 < D.count (D.arc q).1
        omega⟩⟩ : Point D.count) = D.arc q :=
      Point.ext_val rfl (show (D.arc q).2.1 + 1 - 1 = (D.arc q).2.1 by omega)
    have hv : ∀ v : D.CutDart, v = .seg (D.arc q).place →
        cornerTrack s p₀ τ v = τ (D.arc q) ∧ cornerPoint s p₀ v = p₀ ∧
          cornerEnd s p₀ v = C.vertexOf (oldDart v) := by
      rintro _ rfl
      simp only [cornerTrack, cornerPoint, cornerEnd, dif_neg hne, if_neg hne, hq]
      exact ⟨trivial, trivial, rfl⟩
    obtain ⟨e₁, e₂, e₃⟩ := hv (D.cutNext (.along q)) rfl
    rw [e₁, e₂, e₃]
    exact ⟨(hp.isShortcut_step hB (Or.inl rfl)).mono (by omega),
      vertexOf_mem_cellVertices (Setoid.refl' _ _),
      vertexOf_mem_cellVertices (cellSetoid_oldDart_cutNext fun _ => by simp)⟩
  · exact absurd trivial hu
  obtain ⟨v, hv⟩ := (cutEquiv P).surjective y.1
  change OnSide s b ((cutEquiv P).symm ((C.cut P).flip y.1)) at hf
  change ¬ OnSide s b ((cutEquiv P).symm y.1) at hu
  rw [← hv, cut_flip, symm_apply_apply] at hf
  rcases v with x | p | p
  · exact hf.elim
  rotate_left
  · exact hf.elim
  obtain ⟨hto, hend⟩ := hp.isShortcut_toCut hB (y := y) hv.symm
  have hold : oldDart (D := D) (.seg y) = p.1 := by
    simp only [oldDart, origin, ← hv, symm_apply_apply]
  have hlast : (cornerTrack s p₀ τ (.seg y)).getLast? = some (pointVertex p) :=
    (hp.isTrack_corner hB (.seg y)).last.trans (congrArg some hend)
  refine (?_ : _ ∧ _).imp id fun hnext => ⟨hend ▸ hold ▸ pointVertex_mem_cellVertices p, hnext⟩
  by_cases hlt : y.2.1 < D.count y.1
  · rw [cutNext, dif_pos hlt]
    have hq : cutDart (⟨y.1, ⟨y.2.1, hlt⟩⟩ : Point D.count) = .along p := by
      rw [cutDart, ← hv, symm_apply_apply]
    have hr := (hp.rim _ p (Or.inl hq)).reverse (fun _ _ e => e.symm) fun _ _ _ e => e.symm
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at hr
    refine ⟨(hto.join hr hlast).mono (by omega), ?_⟩
    show C.vertexOf (P.origin (cutDart _)) ∈ _
    rw [hq, hold]
    exact pointVertex_mem_cellVertices p
  · rw [cutNext, dif_neg hlt]
    have e : (cutEquiv P).symm ((C.cut P).next y.1) = .seg (P.arc p).place := by
      rw [← hv, cut_next, symm_apply_apply]
      rfl
    simp only [cornerTrack, cornerPoint, cornerEnd, Fin.val_zero, if_true, dite_true, e,
      nodeBase]
    refine ⟨(hto.join (w' := [pointVertex (P.arc p)]) (B' := 2) ?_ hlast).mono (by omega), ?_⟩
    · exact ⟨[p, P.arc p], rfl, rfl, List.isChain_pair.2 (Or.inl rfl),
        show 2 ≤ 2 from le_rfl, .refl _ _⟩
    · rw [hold]
      exact vertexOf_mem_cellVertices (cellSetoid_of_sameRegion (P.sameRegion_arc p))

/-- **A gap is walked in the split graph.** -/
theorem isShortcut_gap {x : Place P.count} {y : Place D.count}
    (hy : y.1 = cutEquiv P (.seg x)) :
    IsShortcut C.CellFill (P.SplitStep s) P.nodeVertex (2 * B₀ + 5)
      ((gapTail s b p₀ τ x y).2 ++ (gapHead s b p₀ τ x y).2.reverse)
      (gapTail s b p₀ τ x y).1 (gapHead s b p₀ τ x y).1 := by
  have hq : ∀ i : Fin (D.count y.1), cutDart (⟨y.1, i⟩ : Point D.count) = .seg x := fun i => by
    rw [cutDart, hy, symm_apply_apply]
  have hx : P.nodeVertex (segTail s x) = C.vertexOf x.1 := nodeVertex_anchor_seg x
  obtain ⟨hl, hlast⟩ : IsShortcut C.CellFill (P.SplitStep s) P.nodeVertex B₀
      ((gapTail s b p₀ τ x y).2 ++ [C.vertexOf x.1]) (gapTail s b p₀ τ x y).1 (segTail s x) ∧
      (gapTail s b p₀ τ x y).2.getLast? = some (C.vertexOf x.1) := by
    unfold gapTail
    split_ifs with h0
    · refine ⟨⟨[segTail s x], rfl, rfl, List.isChain_singleton _, hB, ?_⟩, rfl⟩
      simp only [List.map_cons, List.map_nil, hx]
      exact ((MovesWithin.of_move (PathMove.repeated (F := C.CellFill) [] []
        (C.vertexOf x.1))).symm).mono hB
    · have := hp.anchor ⟨y.1, ⟨y.2.1 - 1, by omega⟩⟩
      rw [hq, nodeVertex_anchor_seg] at this
      refine ⟨this, ?_⟩
      rw [(hp.track _).last, hq]
      rfl
  obtain ⟨w', hr, hw'⟩ : ∃ w', IsShortcut C.CellFill (P.SplitStep s) P.nodeVertex (B₀ + 2)
      (C.vertexOf x.1 :: w') (segTail s x) (gapHead s b p₀ τ x y).1 ∧
        w' = (gapHead s b p₀ τ x y).2.reverse := by
    refine ⟨_, ?_, rfl⟩
    unfold gapHead
    split_ifs with h0
    · have := (hp.anchor ⟨y.1, ⟨y.2.1, h0⟩⟩).reverse (fun _ _ e => e.symm) fun _ _ _ e => e.symm
      rw [hq, nodeVertex_anchor_seg, List.reverse_append, List.reverse_singleton,
        List.singleton_append] at this
      exact this.mono (Nat.le_add_right _ _)
    · refine ⟨[segTail s x, segHead s x], rfl, rfl,
        List.isChain_pair.2 (Or.inr ⟨x, Or.inl ⟨rfl, rfl⟩⟩), by simp, ?_⟩
      simp only [List.map_cons, List.map_nil, hx, List.reverse_singleton]
      exact .refl _ _
  exact hw' ▸ (hl.join hr hlast).mono (by omega)

end IsShadow

namespace IsCompressor

variable (h : IsCompressor D s b)

/-- The dart after a point of the pushoff, seen from the side of the pushed regions. -/
noncomputable def markDart (z : Point (pushoff h.isPushable).count) : D.CutDart :=
  if markSide z then (cutEquiv D).symm z.1 else D.cutNext ((cutEquiv D).symm z.1)

/-- The point of the surface followed by a point of the compressed surface. -/
noncomputable def followed (p₀ : Point P.count) (u : Point h.compressed.count) : Point P.count :=
  cornerPoint s p₀ (h.markDart (h.compressedPoint.symm u))

/-- The track of a point of the compressed surface. -/
noncomputable def followTrack (p₀ : Point P.count) (τ : Point D.count → List C.Vertex)
    (u : Point h.compressed.count) : List C.Vertex :=
  cornerTrack s p₀ τ (h.markDart (h.compressedPoint.symm u))

/-- The old dart of a point of the compressed surface. -/
theorem fst_compressedPoint {z : Point (pushoff h.isPushable).count} {x : Place P.count}
    {y : Place D.count} (hz : z.1 = cutEquiv D (.seg y)) (hy : y.1 = cutEquiv P (.seg x)) :
    (h.compressedPoint z).1 = x.1 ∧ (h.compressedPoint z).2.1 =
      segOffset (Pattern.lift h.isOnSegments) x + (segOffset (pushoff h.isPushable) y + z.2.1) := by
  obtain ⟨⟨y', i⟩, rfl⟩ := h.isOnSegments.segPoint_surjective z
  obtain rfl : y' = y := by simpa [segPoint] using (cutEquiv D).injective hz
  obtain ⟨⟨x', j⟩, hw⟩ := h.isOnSegments_lift.segPoint_surjective
    (liftPoint h.isOnSegments (segPoint ⟨y', i⟩))
  have e₁ := congrArg Sigma.fst hw
  rw [fst_liftPoint_segPoint, hy] at e₁
  obtain rfl : x' = x := by simpa [segPoint] using (cutEquiv P).injective e₁
  have e₂ : j.1 = segOffset (pushoff h.isPushable) y' + i.1 := by
    rw [← val_liftPoint_segPoint h.isOnSegments ⟨y', i⟩, ← hw]
    rfl
  have e₃ : h.compressedPoint (segPoint ⟨y', i⟩) =
      liftPoint h.isOnSegments_lift (segPoint ⟨x', j⟩) :=
    (congrArg (liftPoint h.isOnSegments_lift) hw).symm
  rw [e₃]
  refine ⟨fst_liftPoint_segPoint _ _, (val_liftPoint_segPoint _ _).trans ?_⟩
  rw [e₂]
  rfl

/-- The side of a point of the compressed surface. -/
theorem compressedSide_apply (z : Point (pushoff h.isPushable).count) :
    h.compressedSide (h.compressedPoint z) = (markSide z == b) := by
  rw [compressedSide, symm_apply_apply]

/-- The dart after a point near a tail. -/
theorem markDart_tailPoint {u : D.CutDart}
    (ht : IsTailMark (pushSet D s b) (cutEquiv D u)) :
    h.markDart (tailPoint ht) = u := by
  show (if _ then _ else _) = _
  rw [if_pos (markSide_tailPoint ht)]
  exact (cutEquiv D).symm_apply_apply u

/-- The dart after a point near a head. -/
theorem markDart_headPoint {u : D.CutDart}
    (hh : IsHeadMark (pushSet D s b) (cutEquiv D u)) :
    h.markDart (headPoint hh) = D.cutNext u := by
  show (if _ then _ else _) = _
  rw [if_neg (by rw [markSide_headPoint]; decide)]
  exact congrArg D.cutNext ((cutEquiv D).symm_apply_apply u)

/-- The track of a point of the pushoff ends at its vertex. -/
theorem cornerEnd_markDart (z : Point (pushoff h.isPushable).count) :
    cornerEnd s p₀ (h.markDart z) = pointVertex (h.compressedPoint z) := by
  rcases eq_tailPoint_or_headPoint z with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ <;>
    obtain ⟨u, rfl⟩ := (cutEquiv D).surjective e
  · rw [h.markDart_tailPoint]
    obtain ⟨x, y, rfl, hy, hor⟩ := (h.isTailMark_iff u).1 he
    rw [pointVertex, (h.fst_compressedPoint (z := tailPoint he) rfl hy).1]
    by_cases h0 : y.2.1 = 0
    · obtain ⟨q, rfl, -⟩ := hor.resolve_left (by omega)
      simp only [cornerEnd, if_pos h0, hy, symm_apply_apply, anchor, segTail_place, nodeBase,
        Sum.elim_inl]
      rfl
    · simp only [cornerEnd, if_neg h0, hy, symm_apply_apply, origin]
  · rw [h.markDart_headPoint]
    obtain ⟨x, y, rfl, hy, hor⟩ := (h.isHeadMark_iff u).1 he
    rw [pointVertex, (h.fst_compressedPoint (z := headPoint he) rfl hy).1]
    by_cases h0 : y.2.1 < D.count y.1
    · rw [cutNext, dif_pos h0]
      simp only [cornerEnd, cutDart, hy, symm_apply_apply, origin]
    · obtain ⟨hx, -⟩ := hor.resolve_left h0
      have e : (cutEquiv P).symm ((C.cut P).next y.1) = .along ⟨x.1, ⟨x.2.1, hx⟩⟩ := by
        rw [hy, cut_next, symm_apply_apply, cutNext, dif_pos hx]
      rw [cutNext, dif_neg h0]
      simp only [cornerEnd, Fin.val_zero, if_true, e, anchor, nodeBase, Sum.elim_inl]
      rfl

variable (hp : IsShadow B₀ s b p₀ τ) (hB : 1 ≤ B₀)
include h hp hB

/-- **An arc runs along the surface.** -/
theorem isShortcut_run {e : Fin ((C.cut P).cut D).size} (he : IsHeadMark (pushSet D s b) e) :
    IsShortcut C.CellFill P.SurfaceStep pointVertex
      ((6 * (2 * B₀ + 5 + B₀) + 6) * Fintype.card D.CutDart + 2)
      (cornerTrack s p₀ τ (h.markDart (headPoint he)) ++
        (cornerTrack s p₀ τ (h.markDart ((pushoff h.isPushable).arc (headPoint he)))).reverse)
      (cornerPoint s p₀ (h.markDart (headPoint he)))
      (cornerPoint s p₀ (h.markDart ((pushoff h.isPushable).arc (headPoint he)))) := by
  obtain ⟨u, rfl⟩ := (cutEquiv D).surjective e
  have hm := h.isPushable.isRunMarking
  rw [h.markDart_headPoint, show (pushoff h.isPushable).arc (headPoint he) = _ from
    hm.markArc_headPoint he]
  set t := firstReturn ((C.cut P).cut D).next
    (fun e => ¬ ((C.cut P).cut D).flip e ∈ pushSet D s b)
    ⟨cutEquiv D u, hm.not_band_of_head he⟩ with ht
  have htm : h.markDart (tailPoint (head := IsHeadMark (pushSet D s b))
      (hm.tail_firstReturn he)) = (cutEquiv D).symm t.1 := by
    show (if _ then _ else _) = _
    rw [if_pos (markSide_tailPoint _)]
    rfl
  rw [htm]
  set k := returnTime ((C.cut P).cut D).next
    (fun e => ¬ ((C.cut P).cut D).flip e ∈ pushSet D s b)
    ⟨cutEquiv D u, hm.not_band_of_head he⟩ with hk
  have hpow : ∀ j, (((C.cut P).cut D).next ^ j) (cutEquiv D u) =
      cutEquiv D (D.cutNext^[j] u) := fun j => by
    rw [Perm.coe_pow, iterate_cut_next]
  have hband : ∀ j, 0 < j → j ≤ k → ¬ InPushSet D s b (D.cutNext^[j] u) ∧
      InPushSet D s b (D.cutFlip (D.cutNext^[j] u)) := fun j h0 hj => by
    have h₁ := h.isPushable.pow_next_notMem he.1 j
    have h₂ := not_not.1 (not_mem_of_le_returnTime (π := ((C.cut P).cut D).next)
      (P := fun e => ¬ ((C.cut P).cut D).flip e ∈ pushSet D s b)
      (a := ⟨cutEquiv D u, hm.not_band_of_head he⟩) h0 hj)
    rw [hpow, mem_pushSet] at h₁
    rw [hpow, cut_flip, mem_pushSet] at h₂
    exact ⟨h₁, h₂⟩
  have hend : (cutEquiv D).symm t.1 = D.cutNext^[k + 1] u := by
    show (cutEquiv D).symm ((((C.cut P).cut D).next ^ (k + 1)) (cutEquiv D u)) = _
    rw [hpow, symm_apply_apply]
  rw [hend]
  let Band : D.CutDart → D.CutDart → Prop := fun a c =>
    ¬ InPushSet D s b a ∧ InPushSet D s b (D.cutFlip a) ∧ c = D.cutNext a
  let R : D.CutDart → D.CutDart → Prop := fun a c => Band a c ∨ Band c a
  have hR : Relation.EqvGen R (D.cutNext u) (D.cutNext^[k + 1] u) := by
    suffices ∀ j ≤ k, Relation.EqvGen R (D.cutNext u) (D.cutNext^[j + 1] u) from this k le_rfl
    intro j
    induction j with
    | zero => exact fun _ => Relation.EqvGen.refl _
    | succ j ih =>
      intro hj
      refine (ih (Nat.le_of_succ_le hj)).trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl ?_))
      exact ⟨(hband _ (Nat.succ_pos j) hj).1, (hband _ (Nat.succ_pos j) hj).2,
        Function.iterate_succ_apply' D.cutNext (j + 1) u⟩
  obtain ⟨l, hl₀, hl₁, hl, hlen⟩ := exists_chain_length_le_card (fun _ _ => Or.symm) hR
  have hstep : ∀ a c, R a c → IsShortcut C.CellFill P.SurfaceStep pointVertex (2 * B₀ + 5)
      (cornerTrack s p₀ τ a ++ (cornerTrack s p₀ τ c).reverse)
      (cornerPoint s p₀ a) (cornerPoint s p₀ c) := by
    rintro a c (⟨h₁, h₂, rfl⟩ | ⟨h₁, h₂, rfl⟩)
    · exact (hp.isShortcut_band hB h₁ h₂).1
    · simpa using (hp.isShortcut_band hB h₁ h₂).1.reverse (fun _ _ e => e.symm)
        fun _ _ _ e => e.symm
  let Good : D.CutDart → Prop := fun a =>
    C.cellVertices (oldDart a) = C.cellVertices (oldDart (D.cutNext u)) ∧
      cornerEnd s p₀ a ∈ C.cellVertices (oldDart a)
  have hgood : ∀ {l : List D.CutDart}, l.IsChain R → ∀ a, l.head? = some a → Good a →
      ∀ c ∈ l, Good c := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hl a' ha ga c hc
      obtain rfl : a = a' := by simpa using ha
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ga
      cases l with
      | nil => simp at hc
      | cons a' l =>
        obtain ⟨haa, hl'⟩ := List.isChain_cons_cons.1 hl
        refine ih hl' a' rfl ?_ c hc
        rcases haa with ⟨h₁, h₂, rfl⟩ | ⟨h₁, h₂, rfl⟩
        · have e := cellVertices_eq (cellSetoid_oldDart_cutNext (u := a)
            fun q e => h₁ (e ▸ trivial))
          exact ⟨e.trans ga.1, e.symm ▸ (hp.isShortcut_band hB h₁ h₂).2.2⟩
        · have e := cellVertices_eq (cellSetoid_oldDart_cutNext (u := a')
            fun q e => h₁ (e ▸ trivial))
          exact ⟨e.symm.trans ga.1, (hp.isShortcut_band hB h₁ h₂).2.1⟩
  have hstart : Good (D.cutNext u) := by
    refine ⟨rfl, ?_⟩
    rw [show cornerEnd s p₀ (D.cutNext u) = pointVertex (h.compressedPoint (headPoint he)) from
      (congrArg (cornerEnd s p₀) (h.markDart_headPoint he).symm).trans (h.cornerEnd_markDart _)]
    obtain ⟨x, y, rfl, hy, -⟩ := (h.isHeadMark_iff u).1 he
    rw [pointVertex, (h.fst_compressedPoint (z := headPoint he) rfl hy).1]
    refine vertexOf_mem_cellVertices ?_
    have e : oldDart (D := D) (.seg y) = x.1 := by
      simp only [oldDart, origin, hy, symm_apply_apply]
    exact e ▸ Setoid.symm' _ (cellSetoid_oldDart_cutNext fun _ => by simp)
  have := IsShortcut.of_chain (fun _ _ _ e => e.symm) (hp.isTrack_corner hB) hstep
    (cellFill_of_mem (oldDart (D.cutNext u))) hl hl₀ hl₁
    fun c hc => (hgood hl _ hl₀ hstart c hc).1 ▸ (hgood hl _ hl₀ hstart c hc).2
  exact this.mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ hlen) 2)

/-- **Across an edge** from a point near a head to the point near the tail beyond it. -/
theorem isShortcut_cross {u u' : D.CutDart} (he : IsHeadMark (pushSet D s b) (cutEquiv D u))
    (hu' : u' = D.cutFlip u ∨ u' = D.cutGlue u ∧ D.cutKind u = .glued) :
    IsShortcut C.CellFill P.SurfaceStep pointVertex (B₀ + 2)
      (cornerTrack s p₀ τ (D.cutNext u) ++ (cornerTrack s p₀ τ u').reverse)
      (cornerPoint s p₀ (D.cutNext u)) (cornerPoint s p₀ u') := by
  obtain ⟨x, y, rfl, hy, hor⟩ := (h.isHeadMark_iff u).1 he
  have hy2 := y.2.2
  by_cases h0 : y.2.1 < D.count y.1
  · rw [cutNext, dif_pos h0]
    obtain ⟨q', hstep, hu⟩ : ∃ q', D.SurfaceStep ⟨y.1, ⟨y.2.1, h0⟩⟩ q' ∧ u' = .seg q'.place := by
      rcases hu' with rfl | ⟨rfl, hk⟩
      · refine ⟨_, Or.inr (Or.inl rfl), congrArg CutDart.seg (Place.ext_val ?_ ?_)⟩
        · exact (D.fst_flipPoint ⟨y.1, ⟨y.2.1, h0⟩⟩).symm
        · simp only [Point.place, Fin.val_succ, val_flipPoint]
          omega
      · rw [cutGlue, if_pos (show (C.cut P).kind y.1 = .glued from hk)]
        refine ⟨_, Or.inr (Or.inr rfl), congrArg CutDart.seg (Place.ext_val ?_ ?_)⟩
        · exact (D.fst_gluePoint ⟨y.1, ⟨y.2.1, h0⟩⟩).symm
        · simp only [Point.place, Fin.val_succ,
            val_gluePoint D (p := ⟨y.1, ⟨y.2.1, h0⟩⟩) hk]
          omega
    subst hu
    have e : (⟨q'.place.1, ⟨q'.place.2.1 - 1, by
        have := q'.2.2
        show q'.2.1 + 1 - 1 < D.count q'.1
        omega⟩⟩ : Point D.count) = q' :=
      Point.ext_val rfl (show q'.2.1 + 1 - 1 = q'.2.1 by omega)
    simp only [cornerTrack, cornerPoint, dif_neg (show q'.place.2.1 ≠ 0 by simp [Point.place]),
      if_neg (show q'.place.2.1 ≠ 0 by simp [Point.place]), e]
    exact (hp.isShortcut_step hB hstep).mono (by omega)
  · obtain ⟨hx, -⟩ := hor.resolve_left h0
    obtain ⟨q', y', hstep, rfl, hy', hy0⟩ : ∃ q' y', P.SurfaceStep ⟨x.1, ⟨x.2.1, hx⟩⟩ q' ∧
        u' = .seg y' ∧ y'.1 = cutEquiv P (.seg q'.place) ∧ y'.2.1 = 0 := by
      rcases hu' with rfl | ⟨rfl, hk⟩
      · refine ⟨_, _, Or.inr (Or.inl rfl), rfl, ?_, show D.count y.1 - y.2.1 = 0 by omega⟩
        show (C.cut P).flip y.1 = _
        rw [hy, cut_flip]
        refine congrArg (fun w => cutEquiv P (.seg w)) (Place.ext_val ?_ ?_)
        · exact (P.fst_flipPoint ⟨x.1, ⟨x.2.1, hx⟩⟩).symm
        · simp only [Point.place, Fin.val_succ, val_flipPoint]
          omega
      · rw [cutGlue, if_pos (show (C.cut P).kind y.1 = .glued from hk)]
        have hk' : C.kind x.1 = .glued := by
          rw [show D.cutKind (.seg y) = (C.cut P).kind y.1 from rfl, hy, cut_kind] at hk
          exact hk
        refine ⟨_, _, Or.inr (Or.inr rfl), rfl, ?_, show D.count y.1 - y.2.1 = 0 by omega⟩
        show (C.cut P).glue y.1 = _
        rw [hy, cut_glue, cutGlue, if_pos hk']
        refine congrArg (fun w => cutEquiv P (.seg w)) (Place.ext_val ?_ ?_)
        · exact (P.fst_gluePoint ⟨x.1, ⟨x.2.1, hx⟩⟩).symm
        · simp only [Point.place, Fin.val_succ,
            val_gluePoint P (p := ⟨x.1, ⟨x.2.1, hx⟩⟩) hk']
          omega
    have e : (cutEquiv P).symm ((C.cut P).next y.1) = .along ⟨x.1, ⟨x.2.1, hx⟩⟩ := by
      rw [hy, cut_next, symm_apply_apply, cutNext, dif_pos hx]
    rw [cutNext, dif_neg h0]
    simp only [cornerTrack, cornerPoint, Fin.val_zero, dite_true, if_true, e, dif_pos hy0,
      if_pos hy0, hy', symm_apply_apply, anchor, segTail_place, nodeBase, Sum.elim_inl]
    exact ⟨[_, q'], rfl, rfl, List.isChain_pair.2 hstep, show 2 ≤ B₀ + 2 by omega, .refl _ _⟩

/-- **A step along the compressed surface goes along the surface.** -/
theorem isShortcut_surfaceStep {v v' : Point h.compressed.count}
    (hv : h.compressed.SurfaceStep v v') :
    IsShortcut C.CellFill P.SurfaceStep pointVertex
      ((6 * (2 * B₀ + 5 + B₀) + 6) * Fintype.card D.CutDart + 2 * B₀ + 2)
      (h.followTrack p₀ τ v ++ (h.followTrack p₀ τ v').reverse)
      (h.followed p₀ v) (h.followed p₀ v') := by
  obtain ⟨z, rfl⟩ := h.compressedPoint.surjective v
  obtain ⟨z', rfl⟩ := h.compressedPoint.surjective v'
  simp only [followTrack, followed, symm_apply_apply]
  have hs := h.isPushable.isRunMarking.isCoorientation
  have hstep : (pushoff h.isPushable).SurfaceStep z z' := by
    rcases hv with e | e | e
    · refine Or.inl (h.compressedPoint.injective (e.trans ?_))
      exact (lift_arc _ _).trans (congrArg _ (lift_arc _ _))
    · refine Or.inr (Or.inl (h.compressedPoint.injective (e.trans ?_)))
      exact (lift_flipPoint _ _).trans (congrArg _ (lift_flipPoint _ _))
    · refine Or.inr (Or.inr (h.compressedPoint.injective (e.trans ?_)))
      exact (lift_gluePoint _ _).trans (congrArg _ (lift_gluePoint _ _))
  have hcard : 1 ≤ Fintype.card D.CutDart :=
    Fintype.card_pos_iff.2 ⟨(cutEquiv D).symm z.1⟩
  by_cases hfix : z' = z
  · subst hfix
    exact ⟨[_], rfl, rfl, List.isChain_singleton _, by simp,
      ((hp.isTrack_corner hB (h.markDart z')).moves_append_reverse.symm).mono (by omega)⟩
  -- one of the two ends is near a head
  clear hv
  wlog hz : markSide z = false generalizing z z' with H
  · have hflip : markSide z' = !markSide z := by
      rcases hstep with rfl | rfl | rfl
      · exact hs.arc z
      · exact hs.flip z
      · exact hs.glue z (not_not.1 fun hk => hfix ((pushoff h.isPushable).gluePoint_eq_self hk))
    have := (H z' z hstep.symm
      (Ne.symm hfix) (by rw [hflip, Bool.eq_true_of_not_eq_false hz]; rfl)).reverse
      (fun _ _ e => e.symm) fun _ _ _ e => e.symm
    simpa using this
  obtain ⟨e, he, rfl⟩ : ∃ e, ∃ he : IsHeadMark (pushSet D s b) e, z = headPoint he := by
    rcases eq_tailPoint_or_headPoint z with ⟨d, hd, rfl⟩ | hh
    · rw [markSide_tailPoint hd] at hz
      exact Bool.noConfusion hz
    · exact hh
  rcases hstep with rfl | rfl | rfl
  · exact (h.isShortcut_run hp hB he).mono (by omega)
  all_goals obtain ⟨u, rfl⟩ := (cutEquiv D).surjective e
  · rw [show (pushoff h.isPushable).flipPoint (headPoint he) = _ from reversePoint_headPoint _ _ _
      (((C.cut P).cut D).flip_ne _) he ((h.isPushable.isTailMark_flip _).2 he)]
    rw [h.markDart_headPoint, tailPoint_congr (cut_flip D u) _
      ((cut_flip D u) ▸ (h.isPushable.isTailMark_flip _).2 he), h.markDart_tailPoint]
    exact (h.isShortcut_cross hp hB he (Or.inl rfl)).mono (by omega)
  · have hk : ((C.cut P).cut D).kind (cutEquiv D u) = .glued :=
      not_not.1 fun hk => hfix ((pushoff h.isPushable).gluePoint_eq_self hk)
    rw [show (pushoff h.isPushable).gluePoint (headPoint he) = _ from reversePoint_headPoint _ _ _
      (((C.cut P).cut D).glue_ne_iff _ |>.2 hk) he ((h.isPushable.isTailMark_glue hk).2 he)]
    rw [h.markDart_headPoint, tailPoint_congr (cut_glue D u) _
      ((cut_glue D u) ▸ (h.isPushable.isTailMark_glue hk).2 he), h.markDart_tailPoint]
    exact (h.isShortcut_cross hp hB he (Or.inr ⟨rfl, by rwa [cut_kind] at hk⟩)).mono (by omega)

end IsCompressor

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
