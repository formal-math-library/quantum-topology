/-
The boundary stays connected when an exact complex is cut.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.CutComponents

/-!
# Cutting keeps the boundary connected

Let an exact complex with connected boundary be cut along a surface every component of which meets
the boundary. Every component of the boundary of the cut complex then holds part of an old lake.
If two of them lay in one component, a surface parallel to the first would be closed, so of zero
class, and would not separate the two old lakes, which are joined along the old boundary: the
number at a vertex saying whether it lies on the first would be, up to one constant for each new
component, the difference of one height of the old vertices, which is constant on the old
boundary.

## Main results

* `PatternedComplex.hasConnectedBoundary_cut`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

namespace Pattern

variable (P : C.Pattern)

open scoped Classical in
/-- Whether the vertex at the tail of a dart of the cut complex lies on the boundary component of
a given dart. -/
noncomputable def onComponent (a : Fin (C.cut P).size) (d : Fin (C.cut P).size) : ℤ :=
  if ∃ e, (C.cut P).kind e = .lake ∧ (C.cut P).boundarySetoid a e ∧ (C.cut P).vertexSetoid d e
  then 1 else 0

/-- The change of `onComponent` along a dart of the cut complex. -/
noncomputable def componentChange (a : Fin (C.cut P).size) (d : Fin (C.cut P).size) : ℤ :=
  P.onComponent a ((C.cut P).next d) - P.onComponent a d

section Component

variable {P} {a : Fin (C.cut P).size}

/-- The darts at one vertex agree. -/
theorem onComponent_eq {d e : Fin (C.cut P).size} (h : (C.cut P).vertexSetoid d e) :
    P.onComponent a d = P.onComponent a e := by
  classical
  unfold onComponent
  refine if_congr ⟨fun ⟨x, hk, hB, hx⟩ => ⟨x, hk, hB, Setoid.trans' _ (Setoid.symm' _ h) hx⟩,
    fun ⟨x, hk, hB, hx⟩ => ⟨x, hk, hB, Setoid.trans' _ h hx⟩⟩ rfl rfl

/-- The corner of a cell has one number. -/
theorem onComponent_rot (d : Fin (C.cut P).size) :
    P.onComponent a ((C.cut P).rot d) = P.onComponent a d :=
  (onComponent_eq (Relation.EqvGen.rel _ _ (Or.inl rfl))).symm

/-- The other direction of an edge changes the number oppositely. -/
theorem componentChange_flip (d : Fin (C.cut P).size) :
    P.componentChange a ((C.cut P).flip d) = -P.componentChange a d := by
  simp only [componentChange, next_flip, onComponent_rot]
  rw [next_apply, onComponent_rot, neg_sub]

/-- A glued dart changes the number oppositely. -/
theorem componentChange_glue {d : Fin (C.cut P).size} (hd : (C.cut P).kind d = .glued) :
    P.componentChange a ((C.cut P).glue d) = -P.componentChange a d := by
  have h₁ : P.onComponent a ((C.cut P).next ((C.cut P).glue d)) = P.onComponent a d :=
    (onComponent_eq (Relation.EqvGen.rel _ _ (Or.inr ⟨hd, rfl⟩))).symm
  have h₂ : P.onComponent a ((C.cut P).glue d) = P.onComponent a ((C.cut P).next d) := by
    have := onComponent_eq (P := P) (a := a) (d := (C.cut P).next d) (Relation.EqvGen.rel _ _
      (Or.inr ⟨((C.cut P).kind_next d).trans hd, rfl⟩))
    rw [this, next_apply, next_apply, (C.cut P).next_glue_next d hd]
  rw [componentChange, componentChange, h₁, h₂, neg_sub]

/-- Along the boundary the number does not change. -/
theorem componentChange_of_ne (hr : (C.cut P).HasRegularVertices)
    (hs : (C.cut P).HasSeparateCaps) {d : Fin (C.cut P).size}
    (hd : (C.cut P).kind d ≠ .glued) : P.componentChange a d = 0 := by
  have hn : (C.cut P).kind ((C.cut P).next d) = (C.cut P).kind d := (C.cut P).kind_next d
  classical
  refine sub_eq_zero.2 ?_
  unfold onComponent
  refine if_congr ⟨fun ⟨e, hk, hB, he⟩ => ?_, fun ⟨e, hk, hB, he⟩ => ?_⟩ rfl rfl
  · obtain ⟨hke, hde⟩ := hr.boundarySetoid_of_vertexSetoid hs (hn ▸ hd) (by simp [hk]) he
    have hl : (C.cut P).kind d = .lake := hn.symm.trans (hke.trans hk)
    exact ⟨d, hl, Setoid.trans' _ hB (Setoid.trans' _ (Setoid.symm' _ (hde (hn.trans hl)))
      (Setoid.symm' _ (boundarySetoid_next hl))), Setoid.refl' _ _⟩
  · obtain ⟨hke, hde⟩ := hr.boundarySetoid_of_vertexSetoid hs hd (by simp [hk]) he
    have hl : (C.cut P).kind d = .lake := hke.trans hk
    exact ⟨_, hn.trans hl, Setoid.trans' _ hB (Setoid.trans' _ (Setoid.symm' _ (hde hl))
      (boundarySetoid_next hl)), Setoid.refl' _ _⟩

/-- Along an arc the number does not change. -/
theorem componentChange_along (hr : (C.cut P).HasRegularVertices)
    (hs : (C.cut P).HasSeparateCaps) (p : Point P.count) :
    P.componentChange a (cutEquiv P (.along p)) = 0 := by
  have h := componentChange_flip (a := a) (cutEquiv P (.beside p))
  rw [cut_flip, cutFlip,
    componentChange_of_ne (d := cutEquiv P (.beside p)) hr hs (by simp [cutKind]), neg_zero] at h
  exact h

end Component

/-- The change along a segment, by its dart and its number. -/
noncomputable def segmentChange (a : Fin (C.cut P).size) (d : Fin C.size) (j : ℕ) : ℤ :=
  if h : j ≤ P.count d then P.componentChange a (cutEquiv P (.seg ⟨d, ⟨j, by omega⟩⟩)) else 0

/-- The change along a segment, by its place. -/
theorem segmentChange_eq (a : Fin (C.cut P).size) (x : Place P.count) :
    P.segmentChange a x.1 x.2.1 = P.componentChange a (cutEquiv P (.seg x)) := by
  rw [segmentChange, dif_pos (Nat.le_of_lt_succ x.2.2)]

/-- The segments of a flipped edge change oppositely in reverse order. -/
theorem segmentChange_flip (a : Fin (C.cut P).size) (d : Fin C.size) {j : ℕ}
    (hj : j ≤ P.count d) :
    P.segmentChange a (C.flip d) j = -P.segmentChange a d (P.count d - j) := by
  have e := segmentChange_eq P a (⟨d, ⟨P.count d - j, by omega⟩⟩ : Place P.count)
  rw [e, ← componentChange_flip, cut_flip, cutFlip, segmentChange,
    dif_pos (by rw [P.count_flip]; exact hj)]
  exact congrArg (fun y => P.componentChange a (cutEquiv P (.seg y)))
    (Place.ext_val rfl (by simp only; omega))

/-- The segments of a glued edge change oppositely in reverse order. -/
theorem segmentChange_glue (a : Fin (C.cut P).size) {d : Fin C.size} (hd : C.kind d = .glued)
    {j : ℕ} (hj : j ≤ P.count d) :
    P.segmentChange a (C.glue d) j = -P.segmentChange a d (P.count d - j) := by
  have e := segmentChange_eq P a (⟨d, ⟨P.count d - j, by omega⟩⟩ : Place P.count)
  rw [e, ← componentChange_glue (by simpa [cutKind] using hd), cut_glue, cutGlue, if_pos hd,
    segmentChange, dif_pos (by rw [P.count_glue]; exact hj)]
  exact congrArg (fun y => P.componentChange a (cutEquiv P (.seg y)))
    (Place.ext_val rfl (by simp only; omega))

/-- A height of the old vertices, extended to the places along the edges. -/
noncomputable def placeHeight (a : Fin (C.cut P).size) (g : Fin C.size → ℤ)
    (x : Place P.count) : ℤ :=
  g x.1 + ∑ j ∈ Finset.range x.2.1, P.segmentChange a x.1 j

/-- The total change along an old edge. -/
noncomputable def edgeChange (a : Fin (C.cut P).size) (d : Fin C.size) : ℤ :=
  ∑ j ∈ Finset.range (P.count d + 1), P.segmentChange a d j

section Height

variable {P} {a : Fin (C.cut P).size} {g : Fin C.size → ℤ}

/-- An edge reversed along a permutation changes oppositely, and the height at a place on it is
the height at the next place. -/
theorem placeHeight_reverse (f : Perm (Fin C.size))
    {d : Fin C.size}
    (hrev : ∀ j ≤ P.count d, P.segmentChange a (f d) j = -P.segmentChange a d (P.count d - j))
    (hg : g (f d) = g d + P.edgeChange a d) {x : Place P.count} {i : ℕ} (hi : i ≤ P.count d)
    (hx : x.1 = f d) (hxi : x.2.1 = P.count d - i) :
    P.placeHeight a g x = g d + ∑ j ∈ Finset.range (i + 1), P.segmentChange a d j := by
  have key : ∀ m ≤ P.count d, g (f d) + ∑ j ∈ Finset.range m, P.segmentChange a (f d) j =
      g d + ∑ j ∈ Finset.range (P.count d + 1 - m), P.segmentChange a d j := fun m hm => by
    induction m with
    | zero => simpa [edgeChange] using hg
    | succ m ih =>
      have e : P.count d + 1 - m = P.count d + 1 - (m + 1) + 1 := by omega
      have h₁ := ih (by omega)
      rw [e, Finset.sum_range_succ] at h₁
      rw [Finset.sum_range_succ, hrev m (by omega),
        show P.count d - m = P.count d + 1 - (m + 1) by omega]
      linarith
  obtain ⟨d', i'⟩ := x
  simp only at hx hxi
  subst hx
  simp only [placeHeight]
  rw [hxi, key _ (by omega)]
  rw [show P.count d + 1 - (P.count d - i) = i + 1 by omega]

/-- The height grows by the change along the segment after a place. -/
theorem placeHeight_succ (hg : ∀ d, g (C.next d) = g d + P.edgeChange a d) (x : Place P.count) :
    P.placeHeight a g (succPlace P.count x) =
      P.placeHeight a g x + P.componentChange a (cutEquiv P (.seg x)) := by
  rw [← segmentChange_eq, succPlace]
  by_cases h : x.2.1 < P.count x.1
  · rw [dif_pos h]
    simp [placeHeight, Finset.sum_range_succ, add_assoc]
  · have h2 : x.2.1 = P.count x.1 := by have := x.2.2; omega
    rw [dif_neg h]
    simp only [placeHeight, Fin.val_zero, Finset.range_zero, Finset.sum_empty, add_zero]
    rw [hg, edgeChange, Finset.sum_range_succ, h2]
    ring

/-- The height at a point is that at the other end of its arc. -/
theorem placeHeight_arc (hr : (C.cut P).HasRegularVertices) (hs : (C.cut P).HasSeparateCaps)
    (hg : ∀ d, g (C.next d) = g d + P.edgeChange a d) (p : Point P.count) :
    P.placeHeight a g (P.arc p).place = P.placeHeight a g p.place := by
  classical
  have hinj : ∀ {q r : Point P.count}, q.place = r.place → q = r := fun {q r} h => by
    obtain ⟨d, i⟩ := q
    obtain ⟨d', j⟩ := r
    have h₁ : d = d' := congrArg Sigma.fst h
    subst h₁
    exact Point.ext_val rfl (by simpa [Point.place] using congrArg (fun x => (x.2 : ℕ)) h)
  have hex : ∃ k, (succPlace P.count)^[k] p.place = (P.arc p).place := by
    obtain ⟨i, hi, hip⟩ := exists_rimPlace_eq (count := P.count) (d := p.1) (x := p.place)
      (Perm.SameCycle.refl _ _)
    obtain ⟨j, hj, hjp⟩ := exists_rimPlace_eq (count := P.count) (d := p.1) (x := (P.arc p).place)
      (P.sameRegion_arc p)
    refine ⟨j + rimLength P.count p.1 - i, ?_⟩
    rw [← hip, iterate_succPlace_rimPlace, ← rimPlace_mod,
      show i + (j + rimLength P.count p.1 - i) = j + rimLength P.count p.1 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj, hjp]
  set K := Nat.find hex
  let x : ℕ → Place P.count := fun k => (succPlace P.count)^[k] p.place
  have hsucc : ∀ k, x (k + 1) = succPlace P.count (x k) := fun k =>
    Function.iterate_succ_apply' _ _ _
  have hK : x K = (P.arc p).place := Nat.find_spec hex
  have hne : ∀ j < K, x j ≠ (P.arc p).place := fun j hj => Nat.find_min hex hj
  have hK0 : 0 < K := Nat.pos_of_ne_zero fun h =>
    P.arc_ne p (hinj (show (P.arc p).place = p.place by rw [← hK, h]; rfl))
  have hxinj : Set.InjOn x (Finset.range K) := by
    intro i hi j hj hij
    by_contra hne'
    wlog hlt : i < j generalizing i j
    · exact this hj hi hij.symm (Ne.symm hne') (by omega)
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    refine hne (K - j + i) (by omega) ?_
    rw [← hK]
    change (succPlace P.count)^[K - j + i] p.place = (succPlace P.count)^[K] p.place
    rw [Function.iterate_add_apply]
    conv_rhs => rw [show K = K - j + j by omega, Function.iterate_add_apply]
    exact congrArg _ hij
  let segs := (Finset.range K).image fun k => cutEquiv P (.seg (x k))
  let alongs := (Finset.univ.filter fun q : Point P.count => ∃ k < K, q.place = x (k + 1)).image
    fun q => cutEquiv P (.along q)
  have hsum : ∑ u ∈ segs ∪ alongs, P.componentChange a u = 0 := by
    refine sum_sub_eq_zero_of_mapsTo _ _ (fun u hu => ?_) (P.onComponent a)
    rcases Finset.mem_union.1 hu with hu | hu
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hu
      have hk := Finset.mem_range.1 hk
      rw [cut_next, cutNext]
      split_ifs with h
      · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, Finset.mem_filter.2
          ⟨Finset.mem_univ _, k, hk, ?_⟩, rfl⟩)
        rw [hsucc, succPlace, dif_pos h]
        exact Place.ext_val rfl rfl
      · have hs' : x (k + 1) = ⟨C.next (x k).1, 0⟩ := by rw [hsucc, succPlace, dif_neg h]
        refine Finset.mem_union_left _
          (Finset.mem_image.2 ⟨k + 1, Finset.mem_range.2 ?_, by rw [hs']⟩)
        by_contra hge
        have hKk : k + 1 = K := by omega
        rw [hKk, hK] at hs'
        have := congrArg (fun y : Place P.count => (y.2 : ℕ)) hs'
        simp [Point.place] at this
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨-, k, hk, hqk⟩ := Finset.mem_filter.1 hq
      rw [cut_next, cutNext]
      refine Finset.mem_union_left _ (Finset.mem_image.2 ?_)
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hkK | hkK
      · have hqp : q = P.arc p := hinj (by rw [hqk, ← hK, ← hkK])
        exact ⟨0, Finset.mem_range.2 hK0, by rw [hqp, P.arc_arc]; rfl⟩
      · obtain ⟨m, hm, hmq, hmne⟩ := P.between_arc p q
          ⟨k + 1, Nat.succ_pos k, hqk.symm, fun j hj => hne j (by omega)⟩
        refine ⟨m, Finset.mem_range.2 (not_le.1 fun hle => hmne K hle hK), ?_⟩
        exact congrArg (fun y => cutEquiv P (.seg y)) hmq
  have hsegs : ∑ u ∈ segs ∪ alongs, P.componentChange a u = ∑ u ∈ segs, P.componentChange a u := by
    refine (Finset.sum_subset Finset.subset_union_left fun u hu hns => ?_).symm
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ((Finset.mem_union.1 hu).resolve_left hns)
    exact componentChange_along hr hs q
  have htel : ∀ k, P.placeHeight a g (x k) = P.placeHeight a g p.place +
      ∑ j ∈ Finset.range k, P.componentChange a (cutEquiv P (.seg (x j))) := fun k => by
    induction k with
    | zero => simp [x]
    | succ k ih => rw [hsucc, placeHeight_succ hg, ih, Finset.sum_range_succ, add_assoc]
  rw [← hK, htel]
  rw [hsegs, Finset.sum_image fun i hi j hj e =>
    hxinj hi hj (CutDart.seg.inj ((cutEquiv P).injective e))] at hsum
  rw [hsum, add_zero]

/-- The height at a place on the flipped edge. -/
theorem placeHeight_flipPlace (hg : ∀ d, g (C.next d) = g d + P.edgeChange a d)
    (hgflip : ∀ d, g (C.flip d) = g (C.next d)) (x : Place P.count) :
    P.placeHeight a g ⟨C.flip x.1, ⟨P.count x.1 - x.2.1, by rw [P.count_flip]; omega⟩⟩ =
      P.placeHeight a g x + P.componentChange a (cutEquiv P (.seg x)) := by
  refine (placeHeight_reverse C.flip (d := x.1) (i := x.2.1)
    (fun j hj => P.segmentChange_flip a x.1 hj) ((hgflip x.1).trans (hg x.1))
    (Nat.le_of_lt_succ x.2.2) rfl rfl).trans ?_
  simp [placeHeight, Finset.sum_range_succ, segmentChange_eq, add_assoc]

/-- The height at a place on the glued edge. -/
theorem placeHeight_gluePlace (hg : ∀ d, g (C.next d) = g d + P.edgeChange a d)
    (hgglue : ∀ d, C.kind d = .glued → g (C.glue d) = g (C.next d)) (x : Place P.count)
    (hx : C.kind x.1 = .glued) :
    P.placeHeight a g ⟨C.glue x.1, ⟨P.count x.1 - x.2.1, by rw [P.count_glue]; omega⟩⟩ =
      P.placeHeight a g x + P.componentChange a (cutEquiv P (.seg x)) := by
  refine (placeHeight_reverse C.glue (d := x.1) (i := x.2.1)
    (fun j hj => P.segmentChange_glue a hx hj) ((hgglue x.1 hx).trans (hg x.1))
    (Nat.le_of_lt_succ x.2.2) rfl rfl).trans ?_
  simp [placeHeight, Finset.sum_range_succ, segmentChange_eq, add_assoc]

/-- A place with the number of a point after it has the height of that point. -/
theorem placeHeight_eq_of_point (hg : ∀ d, g (C.next d) = g d + P.edgeChange a d)
    (p q : Point P.count) {x : Place P.count} (h₁ : x.1 = p.1) (h₂ : x.2.1 = p.2.1)
    (h₃ : P.placeHeight a g q.place =
      P.placeHeight a g x + P.componentChange a (cutEquiv P (.seg x))) :
    P.placeHeight a g q.place = P.placeHeight a g p.place := by
  rw [h₃, ← placeHeight_succ hg, succPlace, dif_pos (by rw [h₂, h₁]; exact p.2.2)]
  exact congrArg _ (Place.ext_val h₁ (by simp [Point.place, h₂]))

/-- A point and its flip have one height. -/
theorem placeHeight_flipPoint (hg : ∀ d, g (C.next d) = g d + P.edgeChange a d)
    (hgflip : ∀ d, g (C.flip d) = g (C.next d)) (p : Point P.count) :
    P.placeHeight a g (P.flipPoint p).place = P.placeHeight a g p.place := by
  refine placeHeight_eq_of_point hg p _ (x := ⟨p.1, p.2.castSucc⟩) rfl rfl
    (Eq.trans ?_ (placeHeight_flipPlace hg hgflip _))
  refine congrArg _ (Place.ext_val (P.fst_flipPoint p) ?_)
  have := p.2.2
  simp only [Point.place, Fin.val_succ, P.val_flipPoint, Fin.val_castSucc]
  omega

/-- A point of a glued edge and the point glued to it have one height. -/
theorem placeHeight_gluePoint (hg : ∀ d, g (C.next d) = g d + P.edgeChange a d)
    (hgglue : ∀ d, C.kind d = .glued → g (C.glue d) = g (C.next d)) (p : Point P.count)
    (hp : C.kind p.1 = .glued) :
    P.placeHeight a g (P.gluePoint p).place = P.placeHeight a g p.place := by
  refine placeHeight_eq_of_point hg p _ (x := ⟨p.1, p.2.castSucc⟩) rfl rfl
    (Eq.trans ?_ (placeHeight_gluePlace hg hgglue _ hp))
  refine congrArg _ (Place.ext_val (P.fst_gluePoint p) ?_)
  have := p.2.2
  simp only [Point.place, Fin.val_succ, P.val_gluePoint hp, Fin.val_castSucc]
  omega

/-- The height at the tail of a dart of the cut complex. -/
noncomputable def tailHeight (P : C.Pattern) (a : Fin (C.cut P).size) (g : Fin C.size → ℤ) :
    P.CutDart → ℤ
  | .seg x => P.placeHeight a g x
  | .along p => P.placeHeight a g p.place
  | .beside p => P.placeHeight a g p.place

/-- The height less the number is one number for each component of the cut complex. -/
theorem height_sub_onComponent_eq (hr : (C.cut P).HasRegularVertices)
    (hs : (C.cut P).HasSeparateCaps) (hg : ∀ d, g (C.next d) = g d + P.edgeChange a d)
    (hgflip : ∀ d, g (C.flip d) = g (C.next d))
    (hgglue : ∀ d, C.kind d = .glued → g (C.glue d) = g (C.next d))
    {u v : P.CutDart} (h : (C.cut P).componentSetoid (cutEquiv P u) (cutEquiv P v)) :
    P.tailHeight a g u - P.onComponent a (cutEquiv P u) =
      P.tailHeight a g v - P.onComponent a (cutEquiv P v) := by
  have hflip := placeHeight_flipPlace hg hgflip
  have hglue := placeHeight_gluePlace hg hgglue
  have hfp := placeHeight_flipPoint hg hgflip
  have hgp := placeHeight_gluePoint hg hgglue
  let F : Fin (C.cut P).size → ℤ := fun d =>
    P.tailHeight a g ((cutEquiv P).symm d) - P.onComponent a d
  have hF : ∀ w, F (cutEquiv P w) = P.tailHeight a g w - P.onComponent a (cutEquiv P w) :=
    fun w => by simp [F]
  have hstep : ∀ w : P.CutDart, F ((C.cut P).next (cutEquiv P w)) = F (cutEquiv P w) := by
    intro w
    have hd : P.onComponent a ((C.cut P).next (cutEquiv P w)) = P.onComponent a (cutEquiv P w) +
        P.componentChange a (cutEquiv P w) := by simp [componentChange]
    rw [cut_next] at hd
    rw [cut_next, hF, hF, hd]
    rcases w with x | p | p
    · have hT : P.tailHeight a g (P.cutNext (.seg x)) =
          P.placeHeight a g (succPlace P.count x) := by
        rw [cutNext, succPlace]
        split_ifs
        · exact congrArg (P.placeHeight a g) (Place.ext_val rfl rfl)
        · rfl
      rw [hT, placeHeight_succ hg]
      simp only [tailHeight]
      ring
    · rw [componentChange_along hr hs]
      simp [cutNext, tailHeight, placeHeight_arc hr hs hg]
    · rw [componentChange_of_ne hr hs (by simp [cutKind])]
      simp [cutNext, tailHeight, placeHeight_arc hr hs hg, hfp]
  have hflipF : ∀ w : P.CutDart, F ((C.cut P).flip (cutEquiv P w)) = F (cutEquiv P w) := by
    intro w
    have hd : P.onComponent a ((C.cut P).flip (cutEquiv P w)) = P.onComponent a (cutEquiv P w) +
        P.componentChange a (cutEquiv P w) := by
      rw [componentChange, next_apply, onComponent_rot]
      ring
    rw [cut_flip] at hd
    rw [cut_flip, hF, hF, hd]
    rcases w with x | p | p
    · simp only [cutFlip, tailHeight]
      linarith [hflip x]
    · rw [componentChange_along hr hs]
      simp [cutFlip, tailHeight]
    · rw [componentChange_of_ne hr hs (by simp [cutKind])]
      simp [cutFlip, tailHeight]
  have hglueF : ∀ w : P.CutDart, F ((C.cut P).glue (cutEquiv P w)) = F (cutEquiv P w) := by
    intro w
    by_cases hw : P.cutKind w = .glued
    · have hd : P.onComponent a ((C.cut P).glue (cutEquiv P w)) = P.onComponent a (cutEquiv P w) +
          P.componentChange a (cutEquiv P w) := by
        have h₁ := componentChange_glue (a := a) (d := cutEquiv P w) (by simpa using hw)
        have h₂ : P.onComponent a ((C.cut P).next ((C.cut P).glue (cutEquiv P w))) =
            P.onComponent a (cutEquiv P w) :=
          (onComponent_eq (Relation.EqvGen.rel _ _ (Or.inr ⟨by simpa using hw, rfl⟩))).symm
        simp only [componentChange, h₂] at h₁ ⊢
        linarith
      rw [cut_glue] at hd
      rw [cut_glue, hF, hF, hd]
      rcases w with x | p | p
      · simp only [cutGlue, if_pos (show C.kind x.1 = .glued from hw), tailHeight]
        linarith [hglue x hw]
      · rw [componentChange_along hr hs]
        simp [cutGlue, show C.kind p.1 = .glued from hw, tailHeight,
          hgp _ ((P.kind_arc p).trans hw), placeHeight_arc hr hs hg]
      · simp [cutKind] at hw
    · rw [cut_glue, not_not.1 (mt (P.cutGlue_ne_iff w).1 hw)]
  rw [← hF, ← hF]
  suffices ∀ d e, (C.cut P).componentSetoid d e → F d = F e from this _ _ h
  intro d e hde
  induction hde with
  | rel d e h' =>
    obtain ⟨w, rfl⟩ := (cutEquiv P).surjective d
    rcases h' with rfl | rfl | rfl
    · have h₁ := hstep (P.cutFlip w)
      rw [← cut_flip, next_flip] at h₁
      exact (h₁.trans (hflipF w)).symm
    · exact (hflipF w).symm
    · exact (hglueF w).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end Height

variable {P} in
/-- The changes along the old edges are a cocycle. -/
theorem isCocycle_edgeChange (hr : (C.cut P).HasRegularVertices) (hs : (C.cut P).HasSeparateCaps)
    (a : Fin (C.cut P).size) : C.IsCocycle (P.edgeChange a) := by
  classical
  have hrev : ∀ (d : Fin C.size) (f : Perm (Fin C.size)), P.count (f d) = P.count d →
      (∀ j ≤ P.count d, P.segmentChange a (f d) j = -P.segmentChange a d (P.count d - j)) →
      P.edgeChange a (f d) = -P.edgeChange a d := fun d f hc h => by
    rw [edgeChange, edgeChange, hc, ← Finset.sum_neg_distrib,
      Finset.sum_congr rfl fun j hj => h j (by rw [Finset.mem_range] at hj; omega)]
    exact Finset.sum_range_reflect (fun j => -P.segmentChange a d j) (P.count d + 1)
  refine ⟨fun d => hrev d C.flip (P.count_flip d) fun j hj => P.segmentChange_flip a d hj,
    fun d hd => hrev d C.glue (P.count_glue d) fun j hj => P.segmentChange_glue a hd hj,
    fun d => ?_⟩
  · let A := Finset.univ.filter fun u => (∀ p, (cutEquiv P).symm u ≠ .beside p) ∧
      C.SameRegion d (P.origin ((cutEquiv P).symm u))
    have hA : ∑ u ∈ A, P.componentChange a u = 0 := by
      refine sum_sub_eq_zero_of_mapsTo _ _ (fun u hu => ?_) (P.onComponent a)
      obtain ⟨w, rfl⟩ := (cutEquiv P).surjective u
      obtain ⟨-, h₁, h₂⟩ := Finset.mem_filter.1 hu
      rw [Equiv.symm_apply_apply] at h₁ h₂
      rw [cut_next]
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [Equiv.symm_apply_apply]
      exact ⟨(P.sameRegion_origin_cutNext h₁).2, h₂.trans (P.sameRegion_origin_cutNext h₁).1⟩
    let T := (C.regionDarts d).sigma fun e => (Finset.univ : Finset (Fin (P.count e + 1)))
    have hT : T.image (fun z : Place P.count => cutEquiv P (.seg z)) ⊆ A := fun u hu => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hu
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [Equiv.symm_apply_apply]
      exact ⟨fun p => by simp, mem_regionDarts.1 (Finset.mem_sigma.1 hz).1⟩
    rw [← Finset.sum_subset hT fun u hu hn => ?_, Finset.sum_image fun z _ z' _ h =>
      CutDart.seg.inj ((cutEquiv P).injective h), Finset.sum_sigma] at hA
    · refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) hA
      rw [edgeChange, Finset.sum_range]
      exact Finset.sum_congr rfl fun i _ => P.segmentChange_eq a ⟨e, i⟩
    · obtain ⟨w, rfl⟩ := (cutEquiv P).surjective u
      obtain ⟨-, h₁, h₂⟩ := Finset.mem_filter.1 hu
      rw [Equiv.symm_apply_apply] at h₁ h₂
      rcases w with z | p | p
      · exact absurd (Finset.mem_image.2 ⟨z, Finset.mem_sigma.2
          ⟨mem_regionDarts.2 h₂, Finset.mem_univ _⟩, rfl⟩) hn
      · exact componentChange_along hr hs p
      · exact absurd rfl (h₁ p)

end Pattern

/-- **Cutting keeps the boundary connected.** -/
theorem hasConnectedBoundary_cut (hsph : C.IsSpherical) (hexact : C.IsExact (ZMod 2))
    (hC : C.HasConnectedBoundary) {P : C.Pattern} (hr : (C.cut P).HasRegularVertices)
    (hs : (C.cut P).HasSeparateCaps)
    (hP : ∀ p : Point P.count, ∃ q, C.kind q.1 = .lake ∧ Relation.EqvGen
      (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) p q) :
    (C.cut P).HasConnectedBoundary := by
  classical
  refine ⟨fun d => ?_, fun d e hd he hde => ?_⟩
  · obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    exact P.exists_componentSetoid_lake hC u
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  obtain ⟨v, rfl⟩ := (cutEquiv P).surjective e
  obtain ⟨x, hx, hux⟩ := P.exists_seg_boundarySetoid hP (u := u) (by simpa using hd)
  obtain ⟨y, hy, hvy⟩ := P.exists_seg_boundarySetoid hP (u := v) (by simpa using he)
  refine Setoid.trans' _ hux (Setoid.trans' _ ?_ (Setoid.symm' _ hvy))
  set a := cutEquiv P (.seg x)
  by_contra hab
  have hcomp : (C.cut P).componentSetoid a (cutEquiv P (.seg y)) :=
    Setoid.trans' _ (Setoid.symm' _ (componentSetoid_of_boundarySetoid hux))
      (Setoid.trans' _ hde (componentSetoid_of_boundarySetoid hvy))
  have hzero : ∀ d, C.kind d ≠ .glued → P.edgeChange a d = 0 ∧
      ∀ j, P.segmentChange a d j = 0 := fun d hd => by
    have h0 : ∀ j, P.segmentChange a d j = 0 := fun j => by
      rw [Pattern.segmentChange]
      split_ifs
      · exact Pattern.componentChange_of_ne hr hs (by simpa [Pattern.cutKind] using hd)
      · rfl
    exact ⟨Finset.sum_eq_zero fun j _ => h0 j, h0⟩
  -- the changes along the old edges are a cocycle
  have hw := Pattern.isCocycle_edgeChange hr hs a
  obtain ⟨h, hh, hnext⟩ :=
    hw.exists_level hsph fun d hd => (hzero d (by simp [hd])).1
  obtain ⟨g, hgv, hg⟩ := (hasZeroClass_iff_isNull hh).1 (hexact.int h
    ⟨hh, fun d hd => by rw [hnext, (hzero d (by simp [hd])).1, add_zero]⟩)
  have hg' : ∀ d, g (C.next d) = g d + P.edgeChange a d := fun d => by
    rw [hg]
    dsimp only
    rw [hnext]
    ring
  have hgflip : ∀ d, g (C.flip d) = g (C.next d) := fun d => by
    rw [next_apply]
    exact hgv _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
  have hgglue : ∀ d, C.kind d = .glued → g (C.glue d) = g (C.next d) := fun d hd => by
    have := hgv (C.next d) _ (Relation.EqvGen.rel _ _ (Or.inr ⟨(C.kind_next d).trans hd, rfl⟩))
    rw [this, next_apply, next_apply, C.next_glue_next d hd]
  have hconst : ∀ d e, C.boundarySetoid d e → g d = g e := by
    intro d e hde'
    induction hde' with
    | rel d e h' =>
      obtain ⟨hdk, hek, rfl | rfl⟩ := h'
      · rw [hg', (hzero d (by simp [hdk])).1, add_zero]
      · rw [hgv _ _ (vertexSetoid_next_boundaryMate (by simp [hdk] : C.kind d ≠ .glued)), hg',
          (hzero _ (by simp [hek])).1, add_zero]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hF := Pattern.height_sub_onComponent_eq hr hs hg' hgflip hgglue hcomp
  have hold : ∀ z : Place P.count, C.kind z.1 = .lake →
      P.tailHeight a g (.seg z) = g z.1 := fun z hz => by
    simp [Pattern.tailHeight, Pattern.placeHeight, (hzero z.1 (by simp [hz])).2]
  have hxy : g x.1 = g y.1 := hconst _ _ (hC.2 _ _ hx hy (P.componentSetoid_origin hcomp))
  have hqa : P.onComponent a (cutEquiv P (.seg x)) = 1 :=
    if_pos ⟨a, by simp [a, Pattern.cutKind, hx], Setoid.refl' _ _, Setoid.refl' _ _⟩
  have hqb : P.onComponent a (cutEquiv P (.seg y)) = 0 := by
    refine if_neg fun ⟨e, hk, hB, he⟩ => hab ?_
    obtain ⟨-, h'⟩ := hr.boundarySetoid_of_vertexSetoid hs
      (d := cutEquiv P (.seg y)) (by simp [Pattern.cutKind, hy]) (by simp [hk]) he
    exact Setoid.trans' _ hB (Setoid.symm' _ (h' (by simp [Pattern.cutKind, hy])))
  rw [hold x hx, hold y hy, hqa, hqb, hxy] at hF
  omega

end NormalSurfaces.Knottedness.PatternedComplex
