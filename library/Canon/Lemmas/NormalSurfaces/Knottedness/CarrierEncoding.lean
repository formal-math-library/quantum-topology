/-
Vectors that list a carrier and a weight.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Carrier
import Canon.Lemmas.NormalSurfaces.Knottedness.CompressedCut
import Canon.Lemmas.NormalSurfaces.Knottedness.NormalCarrier

/-!
# Carriers listed by vectors

A certificate names a surface by a list of numbers: the number of carrier points on every dart,
then for every carrier point the dart and the number of the other end of its arc and the number of
copies.  It is checked against the table of the complex that the arcs make a carrier and that the
numbers solve the matching equations, and that no curve of the carrier crosses an edge twice.  We
define the compressed surface of such a vector and describe it for a vector that lists a carrier.

## Main definitions

* `Knottedness.CarrierVector.decode`: the compressed surface of a vector, if the vector is valid.
* `Knottedness.CarrierVector.Encodes`: a vector lists a carrier and a weight.
* `PatternedComplex.Carrier.IsEdgeOnce`: no curve crosses an edge twice.

## Main results

* `CarrierVector.Encodes.isCompressedBy`: the decoded surface of a listed carrier.
-/

namespace NormalSurfaces.Knottedness

open PatternedComplex StateCircles

/-- Twice a solution of the matching equations is a solution. -/
theorem PatternedComplex.Carrier.SolvesMatching.two_mul {C : PatternedComplex} {R : C.Carrier}
    {w : Point R.count → ℕ} (h : R.SolvesMatching w) :
    R.SolvesMatching fun p => 2 * w p where
  arc p := congrArg (2 * ·) (h.arc p)
  flip p := congrArg (2 * ·) (h.flip p)
  matching d hd e := by
    simp only [Carrier.pairWeight, ← Finset.mul_sum]
    exact congrArg (2 * ·) (h.matching d hd e)

/-- No curve of the carrier crosses an edge twice. -/
def PatternedComplex.Carrier.IsEdgeOnce {C : PatternedComplex} (R : C.Carrier) : Prop :=
  ∀ p q, circleSetoid R.arc R.flipPoint p q → p.1 = q.1 → p = q

/-- Then no curve of the copies crosses an edge twice. -/
theorem PatternedComplex.Carrier.IsEdgeOnce.blow {C : PatternedComplex} {R : C.Carrier}
    {w : Point R.count → ℕ} (hR : R.IsEdgeOnce) (h : R.SolvesMatching w) (d : Fin C.size)
    (i j : Fin ((Carrier.blow h).count d))
    (hij : (Carrier.blow h).SameCurve ⟨d, i⟩ ⟨d, j⟩) : i = j := by
  obtain ⟨ε, hεf, hεa⟩ := exists_alternating R.flipPoint_flipPoint_self R.flipPoint_ne_self
    R.isArcSystem.arc_arc
  let side : (Σ p : Point R.count, Fin (w p)) → ℕ := fun x =>
    if ε x.1 = true then x.2.1 else w x.1 - 1 - x.2.1
  have hle : circleSetoid (Carrier.blow h).arc (Carrier.blow h).flipPoint ≤
      Setoid.ker fun z => side ((R.copyPoint w).symm z) := by
    refine circleSetoid_le (fun z => ?_) fun z => ?_ <;>
      obtain ⟨⟨p, c⟩, rfl⟩ := (R.copyPoint w).surjective z <;>
      show side _ = side _ <;> have := c.2
    · simp only [Carrier.blow_arc_copyPoint, Equiv.symm_apply_apply]
      simp only [side, hεa p (R.arc_ne p), h.arc, Fin.val_cast, Fin.val_rev]
      cases ε p <;> simp
      all_goals omega
    · simp only [Carrier.flipPoint_blow_copyPoint, Equiv.symm_apply_apply]
      simp only [side, hεf, h.flip, Fin.val_cast, Fin.val_rev]
      cases ε p <;> simp
      all_goals omega
  obtain ⟨⟨p, c⟩, hp⟩ := (R.copyPoint w).surjective ⟨d, i⟩
  obtain ⟨⟨q, c'⟩, hq⟩ := (R.copyPoint w).surjective ⟨d, j⟩
  replace hij : (Carrier.blow h).SameCurve (R.copyPoint w ⟨p, c⟩) (R.copyPoint w ⟨q, c'⟩) := by
    rw [hp, hq]
    exact hij
  obtain rfl : p = q := hR p q (Carrier.curve_of_sameCurve_copyPoint h hij)
    ((congrArg Sigma.fst hp).trans (congrArg Sigma.fst hq).symm)
  have hs := Setoid.ker_def.1 (hle hij)
  simp only [Equiv.symm_apply_apply, side] at hs
  obtain rfl : c = c' := by
    have := c.2
    have := c'.2
    refine Fin.ext ?_
    cases hε : ε p <;> simp [hε] at hs <;> omega
  exact eq_of_heq (Sigma.mk.inj (hp.symm.trans hq)).2

/-- The carrier of a normal pattern has no curve crossing an edge twice. -/
theorem PatternedComplex.Pattern.IsNormal.isEdgeOnce_carrier {C : PatternedComplex} {P : C.Pattern}
    (h : P.IsNormal) : (Pattern.carrier h).IsEdgeOnce := by
  intro p q hpq hd
  have hle : circleSetoid (Pattern.carrier h).arc (Pattern.carrier h).flipPoint ≤
      Setoid.comap (Pattern.oldPoint P.OnChosenCurve) (circleSetoid P.arc P.flipPoint) := by
    refine circleSetoid_le (fun x => ?_) fun x => ?_
    · show circleSetoid _ _ (Pattern.oldPoint P.OnChosenCurve x)
        (Pattern.oldPoint P.OnChosenCurve (Pattern.chosenArc x))
      exact (Pattern.oldPoint_chosenArc x).symm ▸ circleSetoid_left _ _ _
    · show circleSetoid _ _ (Pattern.oldPoint P.OnChosenCurve x)
        (Pattern.oldPoint P.OnChosenCurve ((Pattern.carrier h).flipPoint x))
      rw [show Pattern.oldPoint P.OnChosenCurve ((Pattern.carrier h).flipPoint x) =
        P.flipPoint (Pattern.oldPoint P.OnChosenCurve x) from
        (Pattern.oldPoint_reversePoint P.OnChosenCurve Pattern.onChosenCurve_flipPoint).2 x]
      exact circleSetoid_right _ _ _
  exact Pattern.oldPoint_injective _ (h.eq_of_sameCurve (hle hpq) hd)

/-- The sum of a mapped range is the sum over the range. -/
theorem sum_map_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  simp [Finset.sum, Multiset.range]

namespace CarrierVector

variable (t : DartTable) (v : List ℕ)

/-- The number of carrier points on a dart, never more than the length of the vector. -/
def count (d : ℕ) : ℕ := min (v.getD d 0) v.length

/-- The number of carrier points on the darts before a dart of the table. -/
def offset (d : ℕ) : ℕ := ((List.range (min d t.length)).map (count v)).sum

/-- The place in the vector of the entries of a carrier point. -/
def entryPlace (d i : ℕ) : ℕ := t.length + 3 * (offset t v d + i)

/-- The other end of the arc at a carrier point. -/
def arcEnd (p : ℕ × ℕ) : ℕ × ℕ :=
  (v.getD (entryPlace t v p.1 p.2) 0, v.getD (entryPlace t v p.1 p.2 + 1) 0)

/-- The number of copies of a carrier point: twice the entry. -/
def weightAt (p : ℕ × ℕ) : ℕ := 2 * v.getD (entryPlace t v p.1 p.2 + 2) 0

/-- All carrier points, dart after dart. -/
def points : List (ℕ × ℕ) :=
  (List.range t.length).flatMap fun d => (List.range (count v d)).map (Prod.mk d)

/-- One step towards a dart along a rim, adding the places passed. -/
def rimStep (d : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  if s.1 = d then s else (t.nextAt s.1, s.2 + (count v s.1 + 1))

/-- The position of a carrier point along the rim from the tail of the dart `b`. -/
def rimPosition (b : ℕ) (p : ℕ × ℕ) : ℕ :=
  ((rimStep t v p.1)^[t.length] (b, 0)).2 + (p.2 + 1)

/-- Whether the position `c` comes after `a` and before `b` in cyclic order. -/
def isBetween (a b c : ℕ) : Bool :=
  decide (a < c) && decide (c < b) || decide (b < a) && (decide (a < c) || decide (c < b))

/-- Whether the points on a dart agree with those on its flipped dart and avoid caps. -/
def isDartAt (d : ℕ) : Bool :=
  decide (count v (t.flipAt d) = count v d) &&
    (!decide (t.kindAt d = 2) || decide (count v d = 0))

/-- Whether the arc at a point leads back from another dart of its region. -/
def isArcAt (p : ℕ × ℕ) : Bool :=
  decide ((arcEnd t v p).1 < t.length) &&
    decide ((arcEnd t v p).2 < count v (arcEnd t v p).1) &&
    decide (arcEnd t v (arcEnd t v p) = p) && !decide ((arcEnd t v p).1 = p.1) &&
    decide (t.regionLabels.getD p.1 0 = t.regionLabels.getD (arcEnd t v p).1 0)

/-- Whether the two sides of a point and the two ends of its arc have one number of copies. -/
def isWeightAtPoint (p : ℕ × ℕ) : Bool :=
  decide (weightAt t v (arcEnd t v p) = weightAt t v p) &&
    decide (weightAt t v (t.flipAt p.1, count v p.1 - 1 - p.2) = weightAt t v p)

/-- Whether the arc at the second point does not cross the arc at the first. -/
def isDisjointAt (p q : ℕ × ℕ) : Bool :=
  !decide (t.regionLabels.getD p.1 0 = t.regionLabels.getD q.1 0) ||
    !isBetween (rimPosition t v p.1 p) (rimPosition t v p.1 (arcEnd t v p))
      (rimPosition t v p.1 q) ||
    isBetween (rimPosition t v p.1 p) (rimPosition t v p.1 (arcEnd t v p))
      (rimPosition t v p.1 (arcEnd t v q))

/-- The number of copies of the arcs from one dart to another. -/
def pairWeightAt (d e : ℕ) : ℕ :=
  ((List.range (count v d)).map fun i =>
    if (arcEnd t v (d, i)).1 = e then weightAt t v (d, i) else 0).sum

/-- Whether a dart, if glued, gets as many arcs to every dart as its partner. -/
def isMatchedAt (d : ℕ) : Bool :=
  !decide (t.kindAt d = 0) || (List.range t.length).all fun e =>
    decide (pairWeightAt t v d e = pairWeightAt t v (t.glueAt d) (t.glueAt e))

/-- The number of a carrier point, dart after dart. -/
def pointIndex (p : ℕ × ℕ) : ℕ := offset t v p.1 + p.2

/-- The least numbers of points on the curves through the carrier points. -/
def curveLabels : List ℕ :=
  Complexity.orbitLabels [(points t v).map fun p => pointIndex t v (arcEnd t v p),
    (points t v).map fun p => pointIndex t v (t.flipAt p.1, count v p.1 - 1 - p.2)]
    (points t v).length

/-- Whether two points of one dart, if different, are on different curves. -/
def isOnceAt (p q : ℕ × ℕ) : Bool :=
  !decide (p.1 = q.1) || decide (p.2 = q.2) ||
    !decide ((curveLabels t v).getD (pointIndex t v p) 0 =
      (curveLabels t v).getD (pointIndex t v q) 0)

/-- Whether the vector lists a carrier, without curves that cross an edge twice, with a solution
of the matching equations. -/
def isValid : Bool :=
  (List.range t.length).all (isDartAt t v) &&
    (points t v).all (fun p => isArcAt t v p && isWeightAtPoint t v p) &&
    (points t v).all (fun p => (points t v).all (isDisjointAt t v p)) &&
    (List.range t.length).all (isMatchedAt t v) &&
    (points t v).all (fun p => (points t v).all (isOnceAt t v p))

/-- The number of copies on a dart before those of a point. -/
def startAt (p : ℕ × ℕ) : ℕ :=
  ((List.range (min p.2 v.length)).map fun j => weightAt t v (p.1, j)).sum

/-- The bundle of the copies of the arc at a point. -/
def bundleAt (p : ℕ × ℕ) : ArcBundle :=
  (p.1, startAt t v p, (arcEnd t v p).1, startAt t v (arcEnd t v p), weightAt t v p)

/-- The numbers of copies on the darts. -/
def blownCounts : List ℕ :=
  (List.range t.length).map fun d =>
    ((List.range (count v d)).map fun i => weightAt t v (d, i)).sum

/-- The compressed surface of a vector, if the vector is valid. -/
def decode : Option CompressedPattern :=
  if isValid t v then some (t, blownCounts t v, (points t v).map (bundleAt t v)) else none

variable {t v}

/-- The members of the list of points. -/
theorem mem_points {p : ℕ × ℕ} : p ∈ points t v ↔ p.1 < t.length ∧ p.2 < count v p.1 := by
  obtain ⟨d, i⟩ := p
  simp [points]

/-- The member at a place of the listed pairs. -/
theorem getD_flatMap_range (c : ℕ → ℕ) : ∀ {n d i : ℕ}, d < n → i < c d →
    ((List.range n).flatMap fun e => (List.range (c e)).map (Prod.mk e)).getD
      ((∑ e ∈ Finset.range d, c e) + i) (0, 0) = (d, i) := by
  intro n
  induction n with
  | zero => intro d i hd; exact absurd hd (Nat.not_lt_zero d)
  | succ n ih =>
    intro d i hd hi
    have hlen : ((List.range n).flatMap fun e => (List.range (c e)).map (Prod.mk e)).length =
        ∑ e ∈ Finset.range n, c e := by simp [List.length_flatMap, sum_map_range]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hd with hd | rfl
    · have := Finset.sum_le_sum_of_subset (f := c)
        (Finset.range_mono (Nat.succ_le_iff.2 hd))
      rw [Finset.sum_range_succ] at this
      rw [List.getD_append _ _ _ _ (by rw [hlen]; omega)]
      exact ih hd hi
    · rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left,
        List.getD_eq_getElem _ _ (by simpa using hi)]
      simp

variable {C : PatternedComplex} {cnt : Fin C.size → ℕ}

/-- Every dart of a region is reached in fewer steps than there are darts. -/
theorem dartDist_lt_size {b d : Fin C.size} (h : C.SameRegion b d) :
    dartDist b d < C.size := by
  have hi : Function.Injective fun k : Fin (Function.minimalPeriod C.next b) => C.next^[k] b :=
    fun j k e => Fin.ext (Function.iterate_injOn_Iio_minimalPeriod j.2 k.2 e)
  have := Fintype.card_le_of_injective _ hi
  simp only [Fintype.card_fin] at this
  exact (dartDist_spec h).1.trans_le this

/-- The computed position of a point is its position on the rim. -/
theorem rimPosition_eq (hc : ∀ d : Fin C.size, count v d = cnt d) {b : Fin C.size}
    (p : Point cnt) (h : C.SameRegion b p.1) :
    rimPosition C.table v b (p.1, p.2) = rimPos b p := by
  have key : ∀ k, (rimStep C.table v p.1)^[k] ((b : ℕ), 0) =
      (((C.next^[min k (dartDist b p.1)] b : Fin C.size) : ℕ),
        rimOffset cnt b (min k (dartDist b p.1))) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      rcases lt_or_ge k (dartDist b p.1) with hk | hk
      · rw [min_eq_left hk.le, min_eq_left hk]
        have hne : ((C.next^[k] b : Fin C.size) : ℕ) ≠ p.1 := fun e => hk.ne
          (Function.iterate_injOn_Iio_minimalPeriod (f := C.next) (x := b)
            (hk.trans (dartDist_spec h).1) (dartDist_spec h).1
            ((Fin.ext e).trans (dartDist_spec h).2.symm))
        simp only [rimStep, if_neg hne, nextAt_table, hc, rimOffset_succ,
          Function.iterate_succ_apply']
      · rw [min_eq_right hk, min_eq_right (hk.trans (Nat.le_succ k))]
        simp [rimStep, (dartDist_spec h).2]
  rw [rimPosition, length_table, key, min_eq_right (dartDist_lt_size h).le, rimPos]

/-- The test of the cyclic order of three points of a region. -/
theorem isBetween_rimPosition_iff (hc : ∀ d : Fin C.size, count v d = cnt d) {p q r : Point cnt}
    (hq : C.SameRegion p.1 q.1) (hr : C.SameRegion p.1 r.1) :
    isBetween (rimPosition C.table v p.1 (p.1, p.2)) (rimPosition C.table v p.1 (q.1, q.2))
      (rimPosition C.table v p.1 (r.1, r.2)) = true ↔ Between p.place q.place r.place := by
  rw [between_place_iff (Equiv.Perm.SameCycle.refl _ _) hq hr,
    rimPosition_eq hc p (Equiv.Perm.SameCycle.refl _ _), rimPosition_eq hc q hq,
    rimPosition_eq hc r hr]
  simp [isBetween]

/-- A vector lists a carrier and a weight. -/
structure Encodes (v : List ℕ) (R : C.Carrier) (w : Point R.count → ℕ) : Prop where
  /-- The numbers of points are listed. -/
  count_eq : ∀ d : Fin C.size, count v d = R.count d
  /-- The other ends of the arcs are listed. -/
  arcEnd_eq : ∀ p : Point R.count,
    arcEnd C.table v (p.1, p.2) = (((R.arc p).1 : ℕ), ((R.arc p).2 : ℕ))
  /-- The numbers of copies are twice the weight. -/
  weightAt_eq : ∀ p : Point R.count, weightAt C.table v (p.1, p.2) = 2 * w p

namespace Encodes

variable {R : C.Carrier} {w : Point R.count → ℕ} (h : Encodes v R w)
include h

/-- The listed points are those of the carrier. -/
theorem mem_points_iff {a : ℕ × ℕ} :
    a ∈ points C.table v ↔ ∃ p : Point R.count, ((p.1 : ℕ), (p.2 : ℕ)) = a := by
  rw [mem_points, length_table]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨⟨a.1, h₁⟩, ⟨a.2, ?_⟩⟩, rfl⟩
    rwa [← h.count_eq]
  · rintro ⟨p, rfl⟩
    exact ⟨p.1.2, by rw [h.count_eq]; exact p.2.2⟩

/-- The weight between two darts is computed. -/
theorem pairWeightAt_eq (d e : Fin C.size) :
    pairWeightAt C.table v d e = R.pairWeight (fun p => 2 * w p) d e := by
  rw [pairWeightAt, sum_map_range, h.count_eq, ← Fin.sum_univ_eq_sum_range, Carrier.pairWeight,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [h.arcEnd_eq ⟨d, i⟩, h.weightAt_eq ⟨d, i⟩, Fin.val_inj]

/-- The copies before a point are computed. -/
theorem startAt_eq (p : Point R.count) :
    startAt C.table v (p.1, p.2) = R.copyStart (fun p => 2 * w p) p := by
  have hp : (p.2 : ℕ) ≤ v.length := by
    have h₁ : count v p.1 ≤ v.length := min_le_right _ _
    rw [h.count_eq] at h₁
    exact p.2.2.le.trans h₁
  rw [startAt, min_eq_left hp, sum_map_range, Carrier.copyStart]
  refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_range.1 hj).trans p.2.2⟩)
    (fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hj⟩)
    (fun j _ k _ e => congrArg Fin.val e)
    (fun j hj => ⟨j, by simpa using hj, rfl⟩)
    fun j hj => h.weightAt_eq ⟨p.1, ⟨j, _⟩⟩

/-- There is one number for each point. -/
theorem length_points : (points C.table v).length = ∑ d, R.count d := by
  simp [points, List.length_flatMap, sum_map_range, ← Fin.sum_univ_eq_sum_range, h.count_eq]

/-- The points are numbered dart after dart. -/
theorem pointIndex_eq (p : Point R.count) :
    pointIndex C.table v (p.1, p.2) = (finSigmaFinEquiv p : ℕ) := by
  rw [pointIndex, offset, length_table, min_eq_left p.1.2.le, sum_map_range,
    ← Fin.sum_univ_eq_sum_range, finSigmaFinEquiv_apply]
  exact congrArg (· + (p.2 : ℕ)) (Finset.sum_congr rfl fun j _ => h.count_eq ⟨j, _⟩)

/-- The labels tell which points are on one curve. -/
theorem curveLabels_eq_iff (p q : Point R.count) :
    (curveLabels C.table v).getD (pointIndex C.table v (p.1, p.2)) 0 =
        (curveLabels C.table v).getD (pointIndex C.table v (q.1, q.2)) 0 ↔
      circleSetoid R.arc R.flipPoint p q := by
  have hget : ∀ a : Point R.count, ∀ hi : (finSigmaFinEquiv a : ℕ) < (points C.table v).length,
      (points C.table v)[(finSigmaFinEquiv a : ℕ)] = ((a.1 : ℕ), (a.2 : ℕ)) := fun a hi => by
    rw [← List.getD_eq_getElem _ (0, 0) hi, ← h.pointIndex_eq, pointIndex, offset, length_table,
      min_eq_left a.1.2.le, sum_map_range]
    rw [show (points C.table v) = (List.range C.size).flatMap fun e =>
      (List.range (count v e)).map (Prod.mk e) by rw [points, length_table]]
    exact getD_flatMap_range (count v) a.1.2 (by rw [h.count_eq]; exact a.2.2)
  have htable : ∀ (σ : Equiv.Perm (Point R.count)) (f : ℕ × ℕ → ℕ),
      (∀ a : Point R.count, f (a.1, a.2) = (finSigmaFinEquiv (σ a) : ℕ)) →
      (points C.table v).map f = Complexity.permTable finSigmaFinEquiv σ := fun σ f hf =>
    Complexity.eq_permTable_of_getD _ σ (by rw [List.length_map, h.length_points]) fun a => by
      have hi : (finSigmaFinEquiv a : ℕ) < (points C.table v).length := by
        rw [h.length_points]
        exact (finSigmaFinEquiv a).2
      rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map, hget a hi, hf]
  have harc := htable R.arc (fun a => pointIndex C.table v (arcEnd C.table v a)) fun a => by
    rw [h.arcEnd_eq, h.pointIndex_eq]
  have hflip := htable R.flipPoint
    (fun a => pointIndex C.table v (C.table.flipAt a.1, count v a.1 - 1 - a.2)) fun a => by
      rw [← h.pointIndex_eq, flipAt_table, h.count_eq, R.flipPoint_val,
        congrArg Fin.val (R.flipPoint_fst a)]
  have e := Complexity.getD_orbitLabels_eq_iff_eqvGen finSigmaFinEquiv [R.arc, R.flipPoint] p q
  simp only [List.map_cons, List.map_nil] at e
  rw [curveLabels, h.length_points, harc, hflip, h.pointIndex_eq, h.pointIndex_eq, e,
    show (fun x y : Point R.count => ∃ σ ∈ [R.arc, R.flipPoint], σ x = y) =
      fun x y => y = R.arc x ∨ y = R.flipPoint x by ext x y; simp [eq_comm]]
  rfl

/-- A vector of a solution is valid. -/
theorem isValid_eq_true (hR : R.IsEdgeOnce) (hs : R.SolvesMatching w) :
    isValid C.table v = true := by
  have hs₂ := hs.two_mul
  simp only [isValid, Bool.and_eq_true, List.all_eq_true, h.mem_points_iff, List.mem_range,
    length_table]
  refine ⟨⟨⟨⟨fun i hi => ?_, ?_⟩, ?_⟩, fun i hi => ?_⟩, ?_⟩
  · obtain ⟨d, rfl⟩ : ∃ d : Fin C.size, (d : ℕ) = i := ⟨⟨i, hi⟩, rfl⟩
    simp only [isDartAt, flipAt_table, kindAt_table, h.count_eq, R.count_flip, decide_true,
      Bool.true_and, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq]
    refine (em _).symm.imp_right fun e => R.count_eq_zero_of_cap d ?_
    exact RegionKind.code_injective e
  · rintro _ ⟨p, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [isArcAt, h.arcEnd_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not, length_table, h.count_eq, Fin.val_inj,
        regionLabels_table_eq_iff]
      exact ⟨⟨⟨⟨(R.arc p).1.2, (R.arc p).2.2⟩, congrArg
        (fun q : Point R.count => ((q.1 : ℕ), (q.2 : ℕ))) (R.isArcSystem.arc_arc p)⟩,
        R.isArcSystem.dart_ne p⟩, R.isArcSystem.sameRegion p⟩
    · have hflip : (((C.table.flipAt p.1) : ℕ), count v p.1 - 1 - (p.2 : ℕ)) =
          (((R.flipPoint p).1 : ℕ), ((R.flipPoint p).2 : ℕ)) := by
        rw [flipAt_table, h.count_eq]
        exact Prod.ext (congrArg Fin.val (R.flipPoint_fst p)).symm (R.flipPoint_val p).symm
      simp only [isWeightAtPoint, h.arcEnd_eq, hflip, h.weightAt_eq, hs.arc, hs.flip,
        decide_true, Bool.and_self]
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    simp only [isDisjointAt, h.arcEnd_eq, regionLabels_table_eq_iff, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not]
    by_cases hr : C.SameRegion p.1 q.1
    · have hp := R.isArcSystem.sameRegion p
      rw [isBetween_rimPosition_iff h.count_eq hp (hr.trans (R.isArcSystem.sameRegion q)),
        ← Bool.not_eq_true, isBetween_rimPosition_iff h.count_eq hp hr]
      by_cases hb : Between p.place (R.arc p).place q.place
      · exact Or.inr (R.isArcSystem.between p q hb)
      · exact Or.inl (Or.inr hb)
    · exact Or.inl (Or.inl hr)
  · obtain ⟨d, rfl⟩ : ∃ d : Fin C.size, (d : ℕ) = i := ⟨⟨i, hi⟩, rfl⟩
    simp only [isMatchedAt, kindAt_table, glueAt_table, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, List.all_eq_true, List.mem_range, decide_eq_true_eq,
      length_table]
    refine (em _).symm.imp_right fun e j hj => ?_
    obtain ⟨f, rfl⟩ : ∃ f : Fin C.size, (f : ℕ) = j := ⟨⟨j, hj⟩, rfl⟩
    rw [glueAt_table, h.pairWeightAt_eq, h.pairWeightAt_eq]
    exact hs₂.matching d (RegionKind.code_injective e) f
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    simp only [isOnceAt, h.curveLabels_eq_iff, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    by_cases hd : (p.1 : ℕ) = q.1
    · by_cases hc : circleSetoid R.arc R.flipPoint p q
      · obtain rfl := hR p q hc (Fin.ext hd)
        exact Or.inl (Or.inr rfl)
      · exact Or.inr hc
    · exact Or.inl (Or.inl hd)

/-- The decoded data describe the surface of the doubled weight. -/
theorem isCompressedBy (hs : R.SolvesMatching fun p => 2 * w p) :
    (Carrier.blow hs).IsCompressedBy
      (C.table, blownCounts C.table v, (points C.table v).map (bundleAt C.table v)) := by
  have hb : ∀ p : Point R.count, bundleAt C.table v (p.1, p.2) =
      ((p.1 : ℕ), R.copyStart (fun p => 2 * w p) p, ((R.arc p).1 : ℕ),
        R.copyStart (fun p => 2 * w p) (R.arc p), 2 * w p) := fun p => by
    simp [bundleAt, h.startAt_eq, h.arcEnd_eq, h.weightAt_eq]
  refine ⟨rfl, fun d => ?_, fun x => ?_, ?_⟩
  · simp only [CompressedPattern.countAt, blownCounts, Carrier.blow_count, Carrier.blownCount]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range,
      sum_map_range, h.count_eq, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => h.weightAt_eq ⟨d, i⟩
  · obtain ⟨⟨p, c⟩, rfl⟩ := (R.copyPoint fun p => 2 * w p).surjective x
    refine ⟨_, List.mem_map.2 ⟨_, h.mem_points_iff.2 ⟨p, rfl⟩, hb p⟩, ?_⟩
    rw [Carrier.copyPoint_val]
    simp [ArcBundle.covers, ArcBundle.dart, ArcBundle.first, ArcBundle.width, c.2,
      Carrier.copyPoint_fst]
  · simp only [List.mem_map, h.mem_points_iff]
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩ x hx
    rw [hb p] at hx ⊢
    simp only [ArcBundle.covers, Bool.and_eq_true] at hx
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hx
    have h₁ : (p.1 : ℕ) = x.1 := of_decide_eq_true h₁
    have h₂ : R.copyStart (fun p => 2 * w p) p ≤ x.2.1 := of_decide_eq_true h₂
    have h₃ : x.2.1 < R.copyStart (fun p => 2 * w p) p + 2 * w p := of_decide_eq_true h₃
    let c : Fin (2 * w p) := ⟨x.2.1 - R.copyStart (fun p => 2 * w p) p, by omega⟩
    have hxc : x = R.copyPoint (fun p => 2 * w p) ⟨p, c⟩ := by
      refine Point.ext_val (Fin.ext h₁.symm) ((?_ : x.2.1 = _).trans
        (R.copyPoint_val (fun p => 2 * w p) p c).symm)
      simp only [c]
      omega
    rw [hxc, Carrier.blow_arc_copyPoint]
    simp only [ArcBundle.dart', ArcBundle.first', ArcBundle.width, ArcBundle.first,
      Carrier.copyPoint_fst, Carrier.copyPoint_val, Fin.val_cast, Fin.val_rev, true_and]
    omega

/-- **All vectors listing one carrier and weight decode alike.** -/
theorem decode_congr {v' : List ℕ} (h' : Encodes v' R w)
    (hv : isValid C.table v = true) (hv' : isValid C.table v' = true) :
    decode C.table v' = decode C.table v := by
  have hc : ∀ d ∈ List.range C.table.length, count v' d = count v d := fun d hd => by
    have hd : d < C.size := length_table C ▸ List.mem_range.1 hd
    exact (h'.count_eq ⟨d, hd⟩).trans (h.count_eq ⟨d, hd⟩).symm
  have hcounts : blownCounts C.table v' = blownCounts C.table v := by
    refine List.map_congr_left fun d hd => congrArg List.sum ?_
    rw [hc d hd]
    refine List.map_congr_left fun i hi => ?_
    have hd' : d < C.size := length_table C ▸ List.mem_range.1 hd
    have hi' : i < R.count ⟨d, hd'⟩ := h.count_eq ⟨d, hd'⟩ ▸ List.mem_range.1 hi
    exact (h'.weightAt_eq ⟨_, ⟨i, hi'⟩⟩).trans (h.weightAt_eq ⟨_, ⟨i, hi'⟩⟩).symm
  have hpts : points C.table v' = points C.table v := by
    simp only [points, List.flatMap_def]
    exact congrArg List.flatten (List.map_congr_left fun d hd => by rw [hc d hd])
  have hbundles : (points C.table v').map (bundleAt C.table v') =
      (points C.table v).map (bundleAt C.table v) := by
    rw [hpts]
    refine List.map_congr_left fun a ha => ?_
    obtain ⟨p, rfl⟩ := h.mem_points_iff.1 ha
    simp [bundleAt, h.startAt_eq, h'.startAt_eq, h.arcEnd_eq, h'.arcEnd_eq, h.weightAt_eq,
      h'.weightAt_eq]
  simp only [decode, if_pos hv, if_pos hv', hcounts, hbundles]

end Encodes

end CarrierVector

end NormalSurfaces.Knottedness
