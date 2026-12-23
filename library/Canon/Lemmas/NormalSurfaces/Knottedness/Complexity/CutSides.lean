/-
The sides of the curves of a normal pattern seen from the cells of the cut complex.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.Normal
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.Potential
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Sides of curves and the cells of the cut complex

On a sphere a curve of a normal pattern has two sides, told apart by a value mod two at every
place, which is one value on each cell of the cut complex.  The far side of a bounding curve of a
cut cell consists of the darts of the old cell with tails on the other side.

## Main definitions

* `PatternedComplex.cellDarts`: the darts of a cell.
* `PatternedComplex.crossingPotential`: chosen values at the tails changing along crossed edges.
* `PatternedComplex.Pattern.SameCutCell`, `PatternedComplex.Pattern.Bounds`: the cells of the cut
  complex on the darts of the pattern, and the curves bounding one.
* `PatternedComplex.Pattern.label`, `PatternedComplex.Pattern.farSide`.

## Main results

* `PatternedComplex.Pattern.IsNormal.isCrossingPotential`: curves have two sides.
* `PatternedComplex.Pattern.IsNormal.placeLabel_arc`: an arc does not change sides.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

open scoped Classical

variable {C : PatternedComplex}

/-- The darts of the cell of a dart. -/
noncomputable def cellDarts (d : Fin C.size) : Finset (Fin C.size) :=
  {e | C.cellSetoid d e}

/-- The darts of a cell are those related to its dart. -/
@[simp]
theorem mem_cellDarts {d e : Fin C.size} : e ∈ cellDarts d ↔ C.cellSetoid d e := by
  simp [cellDarts]

/-- A set of darts of a cell closed under rotation and flip is empty or the whole cell. -/
theorem cellDarts_subset_of_closed {d : Fin C.size} {S : Finset (Fin C.size)}
    (hr : ∀ e ∈ S, C.rot e ∈ S) (hf : ∀ e ∈ S, C.flip e ∈ S) (hd : d ∈ S) :
    cellDarts d ⊆ S := fun e he => by
  have hr' : ∀ a, C.rot a ∈ S ↔ a ∈ S := fun a =>
    ⟨fun h => C.rot_rot_rot a ▸ hr _ (hr _ h), hr a⟩
  have hf' : ∀ a, C.flip a ∈ S ↔ a ∈ S := fun a => ⟨fun h => C.flip_flip a ▸ hf _ h, hf a⟩
  have hle : C.cellSetoid ≤ Setoid.ker fun a => a ∈ S :=
    circleSetoid_le (fun a => propext (hr' a).symm) fun a => propext (hf' a).symm
  exact (iff_of_eq (hle (mem_cellDarts.1 he))).1 hd

/-- Values mod two at the tails that change exactly along the given edges. -/
def IsCrossingPotential (X : Finset (Fin C.size)) (s : Fin C.size → ZMod 2) : Prop :=
  (∀ d, s (C.rot d) = s d) ∧ ∀ d, s (C.flip d) = s d + if d ∈ X then 1 else 0

/-- Chosen values mod two changing exactly along the given edges, if there are some. -/
noncomputable def crossingPotential (X : Finset (Fin C.size)) : Fin C.size → ZMod 2 :=
  if h : ∃ s, IsCrossingPotential X s then h.choose else 0

/-- One more term of a sum over the first numbers. -/
theorem sum_filter_val_lt_succ {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → M) (q : Fin n) :
    ∑ i : Fin n with i.1 < q.1 + 1, f i = ∑ i : Fin n with i.1 < q.1, f i + f q := by
  have hset : ({i | i.1 < q.1 + 1} : Finset (Fin n)) =
      insert q ({i | i.1 < q.1} : Finset (Fin n)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert (by simp), add_comm]

namespace Pattern

variable (P : C.Pattern)

/-- One for the points of the curve at `p`. -/
noncomputable def onCurve (p q : Point P.count) : ZMod 2 :=
  if P.SameCurve p q then 1 else 0

/-- The side of a place with respect to the curve at `p`. -/
noncomputable def placeLabel (p : Point P.count) (x : Place P.count) : ZMod 2 :=
  crossingPotential (P.curveDarts p) x.1 +
    ∑ i : Fin (P.count x.1) with i.1 < x.2.1, P.onCurve p ⟨x.1, i⟩

/-- The side of a dart of the cut complex with respect to the curve at `p`. -/
noncomputable def label (p : Point P.count) : P.CutDart → ZMod 2
  | .seg x => P.placeLabel p x
  | .along q => P.placeLabel p (P.gapBefore q)
  | .beside q => P.placeLabel p (P.gapBefore q)

/-- Two darts are of one cell of the cut complex. -/
def SameCutCell (u v : P.CutDart) : Prop :=
  (C.cut P).cellSetoid (cutEquiv P u) (cutEquiv P v)

/-- The new lake beside the point bounds the cell of `u`. -/
def Bounds (u : P.CutDart) (q : Point P.count) : Prop :=
  P.SameCutCell u (.beside q)

/-- The tails of the old cell beyond the curve at `q`, seen from the cell of `u`. -/
noncomputable def farSide (u : P.CutDart) (q : Point P.count) : Finset (Fin C.size) :=
  {d ∈ cellDarts (P.origin u) | crossingPotential (P.curveDarts q) d ≠ P.label q u}

variable {P}

/-- The crossed darts of a curve. -/
theorem mem_curveDarts {p : Point P.count} {d : Fin C.size} :
    d ∈ P.curveDarts p ↔ ∃ i : Fin (P.count d), P.SameCurve p ⟨d, i⟩ := by
  simp [curveDarts, Crosses]

/-- A curve crosses the edges of its points. -/
theorem fst_mem_curveDarts {p q : Point P.count} (h : P.SameCurve p q) :
    q.1 ∈ P.curveDarts p :=
  mem_curveDarts.2 ⟨q.2, h⟩

/-- The points of one curve see the same curve. -/
theorem SameCurve.curveDarts_eq {p q : Point P.count} (h : P.SameCurve p q) :
    P.curveDarts p = P.curveDarts q := by
  ext d
  simp only [mem_curveDarts]
  exact exists_congr fun i => ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

/-- The points of one curve tell the same sides apart. -/
theorem SameCurve.label_eq {p q : Point P.count} (h : P.SameCurve p q) :
    P.label p = P.label q := by
  have hon : ∀ r, P.onCurve p r = P.onCurve q r := fun r =>
    if_congr ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩ rfl rfl
  have hpl : ∀ x, P.placeLabel p x = P.placeLabel q x := fun x => by
    simp only [placeLabel, h.curveDarts_eq, hon]
  funext u
  cases u <;> simp only [label, hpl]

/-- The points of one curve have the same far side. -/
theorem SameCurve.farSide_eq {p q : Point P.count} (h : P.SameCurve p q) (u : P.CutDart) :
    P.farSide u p = P.farSide u q := by
  simp only [farSide, h.curveDarts_eq, h.label_eq]

/-- A point of another curve counts nothing. -/
theorem onCurve_eq_zero {p q : Point P.count} (h : ¬ P.SameCurve p q) : P.onCurve p q = 0 :=
  if_neg h

/-- On an edge that a curve misses every place is on one side. -/
theorem placeLabel_of_notMem {p : Point P.count} {x : Place P.count}
    (h : x.1 ∉ P.curveDarts p) :
    P.placeLabel p x = crossingPotential (P.curveDarts p) x.1 :=
  (congrArg (crossingPotential (P.curveDarts p) x.1 + ·) (Finset.sum_eq_zero fun i _ =>
    onCurve_eq_zero fun hi => h (mem_curveDarts.2 ⟨i, hi⟩))).trans (add_zero _)

/-- The curve at a point is that at the other end of an arc. -/
theorem onCurve_arc (p q : Point P.count) : P.onCurve p (P.arc q) = P.onCurve p q :=
  if_congr ⟨fun h => h.trans (P.sameCurve_arc q).symm, fun h => h.trans (P.sameCurve_arc q)⟩
    rfl rfl

/-- The curve at a point is that on the other side of the edge. -/
theorem onCurve_flipPoint (p q : Point P.count) : P.onCurve p (P.flipPoint q) = P.onCurve p q :=
  if_congr ⟨fun h => h.trans (P.sameCurve_flipPoint q).symm,
    fun h => h.trans (P.sameCurve_flipPoint q)⟩ rfl rfl

/-- The edge segment ending before a point seen from the other side. -/
theorem cutFlip_seg_place (q : Point P.count) :
    P.cutFlip (.seg q.place) = .seg (P.gapBefore (P.flipPoint q)) := by
  refine congrArg CutDart.seg (Place.ext_val (P.fst_flipPoint q).symm ?_)
  simp only [gapBefore, Fin.val_castSucc, P.val_flipPoint, Point.place, Fin.val_succ]
  omega

/-- The segment before a point leads to the arc there. -/
theorem cutNext_seg_beforePlace (q : Point P.count) :
    P.cutNext (.seg (P.gapBefore q)) = .along q :=
  P.cutNext_seg_eq_along rfl rfl

/-- Passing a point of the curve changes the side. -/
theorem placeLabel_place (p q : Point P.count) :
    P.placeLabel p q.place = P.placeLabel p (P.gapBefore q) + P.onCurve p q := by
  show crossingPotential (P.curveDarts p) q.1 + _ =
    crossingPotential (P.curveDarts p) q.1 + _ + _
  rw [add_assoc]
  exact congrArg (crossingPotential (P.curveDarts p) q.1 + ·)
    (sum_filter_val_lt_succ (fun i => P.onCurve p ⟨q.1, i⟩) q.2)

namespace IsNormal

variable (hP : P.IsNormal)
include hP

/-- Of one curve an edge has at most one point. -/
theorem eq_of_sameCurve {q r : Point P.count} (h : P.SameCurve q r) (hd : q.1 = r.1) : q = r := by
  obtain ⟨d, i⟩ := q
  obtain ⟨e, j⟩ := r
  obtain rfl : d = e := hd
  exact congrArg _ (hP.edge_once d i j h)

/-- The points of a curve on an edge number one or none. -/
theorem sum_onCurve (p : Point P.count) (d : Fin C.size) :
    ∑ i : Fin (P.count d), P.onCurve p ⟨d, i⟩ = if d ∈ P.curveDarts p then 1 else 0 := by
  split_ifs with h
  · obtain ⟨i, hi⟩ := mem_curveDarts.1 h
    have hne : ∀ j ∈ (Finset.univ : Finset (Fin (P.count d))), j ≠ i →
        P.onCurve p ⟨d, j⟩ = 0 := fun j _ hj =>
      if_neg fun h' : P.SameCurve p ⟨d, j⟩ => hj (hP.edge_once d j i (h'.symm.trans hi))
    rw [Finset.sum_eq_single i hne (fun h' => absurd (Finset.mem_univ i) h'), onCurve, if_pos hi]
  · exact Finset.sum_eq_zero fun i _ => if_neg fun hi => h (mem_curveDarts.2 ⟨i, hi⟩)

/-- A curve crosses every rim evenly. -/
theorem sum_rim_eq_zero (p : Point P.count) (d : Fin C.size) :
    (∑ e with C.SameRegion d e, if e ∈ P.curveDarts p then (1 : ZMod 2) else 0) = 0 := by
  have h : ∑ q : Point P.count with C.SameRegion d q.1, P.onCurve p q = 0 :=
    Finset.sum_involution (fun q _ => P.arc q)
      (fun q _ => by rw [onCurve_arc, CharTwo.add_self_eq_zero])
      (fun q _ _ => P.arc_ne q)
      (fun q hq => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact hq.trans (P.sameRegion_arc q))
      fun q _ => P.arc_arc q
  refine Eq.trans ?_ h
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : C.SameRegion d e
  · rw [if_pos he]
    exact (hP.sum_onCurve p e).symm.trans (Finset.sum_congr rfl fun i _ => (if_pos he).symm)
  · rw [if_neg he]
    exact (Finset.sum_eq_zero fun i _ => if_neg he).symm

/-- Every curve has two sides on the sphere of its cell. -/
theorem isCrossingPotential (hC : C.IsSpherical) (p : Point P.count) :
    IsCrossingPotential (P.curveDarts p) (crossingPotential (P.curveDarts p)) := by
  have hex : ∃ s, IsCrossingPotential (P.curveDarts p) s :=
    hC.exists_cellPotential (z := fun e => if e ∈ P.curveDarts p then (1 : ZMod 2) else 0)
      (fun e => by
        rw [CharTwo.neg_eq]
        exact if_congr ((hP.isNormalCrossing p).flip_mem_iff e) rfl rfl)
      (hP.sum_rim_eq_zero p)
  rw [crossingPotential, dif_pos hex]
  exact hex.choose_spec

variable (hC : C.IsSpherical)
include hC

/-- The place after an edge has the side of the place at its end. -/
theorem placeLabel_corner (p : Point P.count) {x y : Place P.count} (hx : x.2.1 = P.count x.1)
    (hy : y.1 = C.next x.1) (hy0 : y.2.1 = 0) : P.placeLabel p y = P.placeLabel p x := by
  have hs := hP.isCrossingPotential hC p
  have hempty : ({i | i.1 < y.2.1} : Finset (Fin (P.count y.1))) = ∅ := by simp [hy0]
  have hall : ({i | i.1 < x.2.1} : Finset (Fin (P.count x.1))) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => by have := i.2; omega
  simp only [placeLabel, hempty, hall, Finset.sum_empty, add_zero, hP.sum_onCurve p x.1]
  rw [hy, next_apply, hs.1, hs.2]

/-- The side of a place by the points of the curve before it on the rim. -/
theorem placeLabel_rimPlace (p : Point P.count) (d : Fin C.size) :
    ∀ n, n < rimLength P.count d → P.placeLabel p (rimPlace P.count d n) =
      crossingPotential (P.curveDarts p) d +
        ∑ r : Point P.count with C.SameRegion d r.1 ∧ rimPos d r ≤ n, P.onCurve p r := by
  intro n
  induction n with
  | zero =>
    intro _
    have hempty : ({r | C.SameRegion d r.1 ∧ rimPos d r ≤ 0} : Finset (Point P.count)) = ∅ :=
      Finset.filter_false_of_mem fun r _ h => by simp [rimPos] at h
    rw [hempty, Finset.sum_empty, add_zero]
    show P.placeLabel p ⟨d, 0⟩ = _
    rw [placeLabel, Finset.filter_false_of_mem (fun i _ => by simp), Finset.sum_empty, add_zero]
  | succ n ih =>
    intro hn
    have hx := ih (by omega)
    have hsucc : rimPlace P.count d (n + 1) = succPlace P.count (rimPlace P.count d n) :=
      iterate_succ_apply' _ _ _
    have hreg : C.SameRegion d (rimPlace P.count d n).1 :=
      sameRegion_iterate_succPlace (⟨d, 0⟩ : Place P.count) n
    have hplace : ∀ r : Point P.count, C.SameRegion d r.1 → rimPos d r = n + 1 →
        r.place = succPlace P.count (rimPlace P.count d n) := fun r hr e => by
      rw [← hsucc, ← e, rimPlace_rimPos hr]
    generalize hxdef : rimPlace P.count d n = x at hx hsucc hreg hplace
    by_cases hlt : x.2.1 < P.count x.1
    · obtain ⟨q, hq, hq'⟩ : ∃ q : Point P.count, P.gapBefore q = x ∧
          succPlace P.count x = q.place := by
        refine ⟨⟨x.1, ⟨x.2.1, hlt⟩⟩, Place.ext_val rfl rfl, ?_⟩
        rw [succPlace, dif_pos hlt]
        rfl
      have hqreg : C.SameRegion d q.1 := by rw [← hq] at hreg; exact hreg
      have hpos : rimPos d q = n + 1 := rimPlace_injOn d (rimPos_lt hqreg) hn (by
        rw [rimPlace_rimPos hqreg, hsucc, hq'])
      have hset : ({r | C.SameRegion d r.1 ∧ rimPos d r ≤ n + 1} : Finset (Point P.count)) =
          insert q ({r | C.SameRegion d r.1 ∧ rimPos d r ≤ n} : Finset (Point P.count)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hr, hle⟩
          rcases Nat.lt_or_eq_of_le hle with h | h
          · exact Or.inr ⟨hr, by omega⟩
          · have he := hplace r hr h
            rw [hq'] at he
            exact Or.inl (Pattern.place_injective he)
        · rintro (rfl | ⟨hr, hle⟩)
          · exact ⟨hqreg, hpos.le⟩
          · exact ⟨hr, by omega⟩
      rw [hsucc, hset, Finset.sum_insert (by simp [hpos]), hq', placeLabel_place, hq, hx]
      abel
    · have he : succPlace P.count x = ⟨C.next x.1, 0⟩ := by rw [succPlace, dif_neg hlt]
      have hset : ({r | C.SameRegion d r.1 ∧ rimPos d r ≤ n + 1} : Finset (Point P.count)) =
          ({r | C.SameRegion d r.1 ∧ rimPos d r ≤ n} : Finset (Point P.count)) := by
        refine Finset.filter_congr fun r _ => ⟨fun ⟨hr, hle⟩ => ⟨hr, ?_⟩,
          fun ⟨hr, hle⟩ => ⟨hr, by omega⟩⟩
        rcases Nat.lt_or_eq_of_le hle with h | h
        · omega
        · have he' := congrArg (fun z : Place P.count => z.2.1) ((hplace r hr h).trans he)
          simp [Point.place] at he'
      rw [hsucc, hset, he, hP.placeLabel_corner hC p (x := x) (by omega) rfl rfl, hx]

/-- The two places beside an arc are on one side. -/
theorem placeLabel_arc (p q : Point P.count) :
    P.placeLabel p (P.arc q).place = P.placeLabel p (P.gapBefore q) := by
  set d := q.1 with hd
  have hq : C.SameRegion d q.1 := Perm.SameCycle.refl _ _
  have ha : C.SameRegion d (P.arc q).1 := hq.trans (P.sameRegion_arc q)
  have hposq : rimPos d q = q.2.1 + 1 := by
    simp only [rimPos, dartDist_self, rimOffset_zero, zero_add, d]
  have hlt : rimPos d q < rimPos d (P.arc q) := by
    refine rimPos_lt_rimPos_of_dartDist_lt hq ?_
    rw [← hd, dartDist_self]
    refine Nat.pos_of_ne_zero fun e => hP.arc_fst_ne q ?_
    have := (dartDist_spec ha).2
    rw [e] at this
    exact this.symm
  have hbefore : P.gapBefore q = rimPlace P.count d q.2.1 := by
    have := rimPlace_offset_add (count := P.count) d 0 q.2.1 q.2.2.le
    rw [rimOffset_zero, zero_add] at this
    rw [this]
    exact Place.ext_val rfl rfl
  have hlt' := rimPos_lt (count := P.count) ha
  rw [← rimPlace_rimPos ha, hbefore, hP.placeLabel_rimPlace hC p d _ hlt',
    hP.placeLabel_rimPlace hC p d _ (by omega), add_right_inj]
  rw [← Finset.sum_filter_add_sum_filter_not
    ({r | C.SameRegion d r.1 ∧ rimPos d r ≤ rimPos d (P.arc q)} : Finset (Point P.count))
    (fun r => rimPos d r ≤ q.2.1) (P.onCurve p), Finset.filter_filter, Finset.filter_filter]
  have hzero : ∑ r : Point P.count with (C.SameRegion d r.1 ∧ rimPos d r ≤ rimPos d (P.arc q)) ∧
      ¬ rimPos d r ≤ q.2.1, P.onCurve p r = 0 := by
    refine Finset.sum_involution (fun r _ => P.arc r)
      (fun r _ => by rw [onCurve_arc, CharTwo.add_self_eq_zero]) (fun r _ _ => P.arc_ne r)
      (fun r hr => ?_) fun r _ => P.arc_arc r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    obtain ⟨⟨hr, hr₁⟩, hr₂⟩ := hr
    have har : C.SameRegion d (P.arc r).1 := hr.trans (P.sameRegion_arc r)
    rcases Nat.lt_or_ge (rimPos d q) (rimPos d r) with h₁ | h₁
    · rcases Nat.lt_or_eq_of_le hr₁ with h₂ | h₂
      · have := (between_place_iff hq ha har).1
          (P.between_arc q r ((between_place_iff hq ha hr).2 (Or.inl ⟨h₁, h₂⟩)))
        exact ⟨⟨har, by omega⟩, by omega⟩
      · have e : r = P.arc q := by
          have := congrArg (rimPlace P.count d) h₂
          rw [rimPlace_rimPos hr, rimPlace_rimPos ha] at this
          exact Pattern.place_injective this
        rw [e, P.arc_arc]
        exact ⟨⟨hq, hlt.le⟩, by omega⟩
    · have e : r = q := by
        have := congrArg (rimPlace P.count d) (show rimPos d r = rimPos d q by omega)
        rw [rimPlace_rimPos hr, rimPlace_rimPos hq] at this
        exact Pattern.place_injective this
      rw [e]
      exact ⟨⟨ha, le_rfl⟩, by omega⟩
  rw [hzero, add_zero]
  refine Finset.sum_congr (Finset.filter_congr fun r _ =>
    ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩) fun r _ => rfl
  omega

/-- Reversing a segment keeps its side. -/
theorem label_cutFlip_seg (p : Point P.count) (x : Place P.count) :
    P.label p (P.cutFlip (.seg x)) = P.label p (.seg x) := by
  have hs := hP.isCrossingPotential hC p
  have hx := x.2.2
  have hflip : ∑ i : Fin (P.count (C.flip x.1)) with i.1 < P.count x.1 - x.2.1,
      P.onCurve p ⟨C.flip x.1, i⟩ = ∑ i : Fin (P.count x.1) with ¬ i.1 < x.2.1,
        P.onCurve p ⟨x.1, i⟩ := by
    refine Finset.sum_nbij' (fun i => ⟨P.count x.1 - 1 - i.1, ?_⟩)
      (fun i => ⟨P.count x.1 - 1 - i.1, ?_⟩) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
      (fun i hi => ?_) fun i hi => ?_
    · have := i.2
      have := P.count_flip x.1
      omega
    · have := i.2
      have := P.count_flip x.1
      omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    · have := i.2
      have := P.count_flip x.1
      exact Fin.ext (by simp only; omega)
    · exact Fin.ext (by simp only; omega)
    · rw [← onCurve_flipPoint]
      refine congrArg (P.onCurve p) (Point.ext_val ?_ ?_)
      · rw [fst_flipPoint, C.flip_flip]
      · have := P.count_flip x.1
        rw [val_flipPoint]
        show P.count (C.flip x.1) - 1 - i.1 = P.count x.1 - 1 - i.1
        omega
  have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (P.count x.1)))
    (fun i => i.1 < x.2.1) fun i => P.onCurve p ⟨x.1, i⟩
  rw [hP.sum_onCurve p x.1] at hsum
  simp only [label, cutFlip, placeLabel]
  rw [hflip, hs.2, ← hsum]
  generalize ∑ i : Fin (P.count x.1) with i.1 < x.2.1, P.onCurve p ⟨x.1, i⟩ = a
  generalize ∑ i : Fin (P.count x.1) with ¬ i.1 < x.2.1, P.onCurve p ⟨x.1, i⟩ = b
  rw [show crossingPotential (P.curveDarts p) x.1 + (a + b) + b =
    crossingPotential (P.curveDarts p) x.1 + a + (b + b) by abel, CharTwo.add_self_eq_zero,
    add_zero]

/-- The place before the other side of a point has the side of the place after it. -/
theorem placeLabel_beforePlace_flipPoint (p q : Point P.count) :
    P.placeLabel p (P.gapBefore (P.flipPoint q)) = P.placeLabel p q.place := by
  have h := hP.label_cutFlip_seg hC p q.place
  rwa [cutFlip_seg_place] at h

end IsNormal

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
