/-
The tail series of an alternating diagram, computed from the list of numbers that records it.
-/
import Canon.Lemmas.ColoredJones.Tail.BracketTail
import Canon.Lemmas.LinkPoly.ChebyshevCable
import Canon.Lemmas.StandardForms.JonesTail.Evaluation.BoundedTurning
import Canon.Lemmas.StandardForms.JonesTail.Evaluation.Code

/-!
# Computing the tail series

A bounded search finds a centred turning of an alternating code, the states of colour `N` are
those of the bounded lists that pass the tests, and the excess of a state is an eighth of how far
its linear-quadratic weight lies above the least one.  So the coefficients of the tail series are
a primitive recursive function of the list of numbers that records the code, the colour and the
degree.

## Main results

* `StandardForms.JonesTail.tailCoeff`: the coefficients.
* `StandardForms.JonesTail.tailCoeff_codeList`: they are those of the tail series.
* `StandardForms.JonesTail.primrec_tailCoeff`: they are primitive recursive.
* `StandardForms.JonesTail.tailCoeff_eq_coeff_topNormalised`: they are read off the top of the
  decorated bracket.
-/

open Finset Diagram PowerSeries

namespace StandardForms.JonesTail

/-- The sum of the values on the corners of the region of `x`. -/
def regionSum (l v : List ℕ) (x : ℕ) : ℕ :=
  ((List.range (4 * numCrossingsAt l)).map fun y => if sameRegion l x y then v.getD y 0 else 0).sum

/-- The number of corners of the region of `x`. -/
def regionSize (l : List ℕ) (x : ℕ) : ℕ :=
  ((List.range (4 * numCrossingsAt l)).map fun y => if sameRegion l x y then 1 else 0).sum

/-- The list `v` holds a centred turning, shifted up by `B`. -/
def IsTurningList (l : List ℕ) (B : ℕ) (v : List ℕ) : Prop :=
  ∀ x < 4 * numCrossingsAt l,
    (v.getD (edgeAt l x) 0 + v.getD x 0 = 2 * B) ∧
    (regionSum l v x = regionSize l x * (B + 1) + 4 ∨
      regionSum l v x + 4 = regionSize l x * (B + 1)) ∧
    (overAt l x = true → regionSum l v x + 4 = regionSize l x * (B + 1))

instance (l : List ℕ) (B : ℕ) (v : List ℕ) : Decidable (IsTurningList l B v) :=
  inferInstanceAs (Decidable (∀ x < 4 * numCrossingsAt l, _))

/-- The first centred turning within the bound, shifted up by the bound. -/
def turningAt (l : List ℕ) : List ℕ :=
  ((boxLists (2 * turningBound (numCrossingsAt l) + 1) (4 * numCrossingsAt l)).filter
    fun v => decide (IsTurningList l (turningBound (numCrossingsAt l)) v)).headI

/-- The sum of the values on the two under darts of a crossing. -/
def underAt (l m : List ℕ) (c : ℕ) : ℕ :=
  if oddBit l c then m.getD (4 * c) 0 + m.getD (4 * c + 2) 0
  else m.getD (4 * c + 1) 0 + m.getD (4 * c + 3) 0

/-- The list holds a state of colour `N`. -/
def IsStateList (l : List ℕ) (N : ℕ) (m : List ℕ) : Prop :=
  (∀ x < 4 * numCrossingsAt l, m.getD x 0 + m.getD (edgeAt l x) 0 = N) ∧
    (∀ c < numCrossingsAt l, m.getD (4 * c) 0 + m.getD (4 * c + 1) 0 + m.getD (4 * c + 2) 0 +
      m.getD (4 * c + 3) 0 = 2 * N) ∧
    ∀ c < numCrossingsAt l, N ≤ underAt l m c

instance (l : List ℕ) (N : ℕ) (m : List ℕ) : Decidable (IsStateList l N m) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The states of colour `N`. -/
def statesAt (l : List ℕ) (N : ℕ) : List (List ℕ) :=
  (boxLists (N + 1) (4 * numCrossingsAt l)).filter fun m => decide (IsStateList l N m)

/-- The bilinear form of a state. -/
def cornerSumAt (l : List ℕ) (N : ℕ) (m : List ℕ) : ℕ :=
  ((List.range (4 * numCrossingsAt l)).map fun x =>
    if overAt l x then 0 else (N - m.getD x 0) * m.getD (bAt l x) 0).sum

/-- The positive part of the weight of a state. -/
def posPart (l : List ℕ) (N : ℕ) (m : List ℕ) : ℕ :=
  4 * cornerSumAt l N m + turningBound (numCrossingsAt l) *
    ((List.range (4 * numCrossingsAt l)).map fun x => m.getD x 0).sum

/-- The negative part of the weight of a state. -/
def negPart (l v : List ℕ) (N : ℕ) (m : List ℕ) : ℕ :=
  2 * ((List.range (numCrossingsAt l)).map fun c => underAt l m c - N).sum +
    ((List.range (4 * numCrossingsAt l)).map fun x => v.getD x 0 * m.getD x 0).sum

/-- An eighth of how far the weight of a state lies above the least one. -/
def excessAt (l v : List ℕ) (N : ℕ) (m : List ℕ) : ℕ :=
  ((statesAt l N).map fun m' =>
    (posPart l N m + negPart l v N m') - (negPart l v N m + posPart l N m')).foldr max 0 / 8

/-- The series of a state cut off below `d`. -/
def seriesAt (l : List ℕ) (N : ℕ) (m : List ℕ) (d : ℕ) : List ℤ :=
  (List.range (numCrossingsAt l)).foldl (fun L c => pochDiv (underAt l m c - N) L)
    ((List.range (4 * numCrossingsAt l)).foldl (fun L x =>
      if overAt l x then L else pochDiv (N - m.getD x 0) (pochMul (m.getD x 0) L)) (oneCoeffs d))

/-- The contribution of a state. -/
def termAt (l v : List ℕ) (N : ℕ) (m : List ℕ) (d : ℕ) : List ℤ :=
  shiftCoeffs (decide (cornerSumAt l N m % 2 = 1)) (excessAt l v N m) (seriesAt l N m d)

/-- The tail series cut off below `d`. -/
def tailAt (l : List ℕ) (N d : ℕ) : List ℤ :=
  (fun L => mulOneSub (N + 1) (divOneSub 1 L))^[loopsAt l]
    ((statesAt l N).foldl (fun L m => addCoeffs L (termAt l (turningAt l) N m d))
      (shiftCoeffs false d (oneCoeffs d)))

/-- The coefficient of `q ^ i` of the tail series of colour `N`, read from the list of numbers
that records the diagram. -/
def tailCoeff (q : List ℕ × ℕ × ℕ) : ℤ := (tailAt q.1 q.2.1 (q.2.2 + 1)).getD q.2.2 0

variable (D : PD)

/-- The turning that a list holds. -/
def listTurning (v : List ℕ) (d : D.Dart) : ℤ :=
  (dartValue D v d : ℤ) - turningBound D.numCrossings

/-- The sums over regions are read back. -/
theorem cast_regionSum (v : List ℕ) (d : D.Dart) :
    (regionSum D.codeList v (D.dartIndex d) : ℤ) -
        regionSize D.codeList (D.dartIndex d) * ((turningBound D.numCrossings : ℤ) + 1) =
      CombinatorialMapB.cycleSum D.nextCorner (fun e => listTurning D v e - 1) d := by
  rw [regionSum, regionSize, numCrossingsAt_codeList, ← sum_dart, ← sum_dart]
  simp only [Nat.cast_sum, Nat.cast_ite]
  rw [CombinatorialMapB.cycleSum, sum_filter, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : D.nextCorner.SameCycle d e
  · rw [if_pos h, if_pos ((sameRegion_dartIndex D d e).2 h),
      if_pos ((sameRegion_dartIndex D d e).2 h), listTurning, dartValue]
    push_cast
    ring
  · rw [if_neg h, if_neg (mt (sameRegion_dartIndex D d e).1 h),
      if_neg (mt (sameRegion_dartIndex D d e).1 h)]
    simp

/-- **The search finds a centred turning.** -/
theorem isCentredTurning_turningAt (h : D.IsAlternating) :
    D.IsCentredTurning (listTurning D (turningAt D.codeList)) := by
  set B := turningBound D.numCrossings with hB
  obtain ⟨τ, hτ, hb⟩ := exists_centredTurning_abs_le D h
  set v₀ := dartValues D fun d => (τ d + B).toNat
  have hv₀ : ∀ d, listTurning D v₀ d = τ d := fun d => by
    have h1 := hb d
    rw [← hB, abs_le] at h1
    rw [listTurning, dartValue_dartValues, ← hB]
    omega
  have hok : IsTurningList D.codeList B v₀ := by
    intro x hx
    obtain ⟨d, rfl⟩ := exists_dartIndex_eq D (by simpa [numCrossingsAt_codeList] using hx)
    have hs := cast_regionSum D v₀ d
    simp only [hv₀] at hs
    have hf : CombinatorialMapB.cycleSum D.nextCorner (fun e => τ e - 1) d = 4 ∨
        CombinatorialMapB.cycleSum D.nextCorner (fun e => τ e - 1) d = -4 := hτ.1.face d
    have e1 := hv₀ d
    have e2 := hv₀ (D.edge d)
    have e3 := hτ.odd d
    simp only [listTurning, ← hB] at e1 e2
    rw [← hB] at hs
    refine ⟨?_, ?_, fun ho => ?_⟩
    · rw [edgeAt_dartIndex]
      change dartValue D v₀ (D.edge d) + dartValue D v₀ d = 2 * B
      omega
    · rcases hf with hf | hf
      · left; zify; linarith
      · right; zify; linarith
    · have := hτ.2 d (by rwa [overAt_dartIndex] at ho)
      zify
      linarith
  have hmem : v₀ ∈ ((boxLists (2 * B + 1) (4 * D.numCrossings)).filter
      fun v => decide (IsTurningList D.codeList B v)) := by
    refine List.mem_filter.2 ⟨dartValues_mem_boxLists D _ fun d => ?_, decide_eq_true hok⟩
    have h1 := hb d
    rw [← hB, abs_le] at h1
    omega
  have hv : IsTurningList D.codeList B (turningAt D.codeList) := by
    have hh : turningAt D.codeList = ((boxLists (2 * B + 1) (4 * D.numCrossings)).filter
      fun v => decide (IsTurningList D.codeList B v)).headI := rfl
    rw [hh]
    generalize hL : ((boxLists (2 * B + 1) (4 * D.numCrossings)).filter
      fun v => decide (IsTurningList D.codeList B v)) = L at hmem
    cases L with
    | nil => simp at hmem
    | cons a L =>
      have ha : a ∈ ((boxLists (2 * B + 1) (4 * D.numCrossings)).filter
          fun v => decide (IsTurningList D.codeList B v)) := hL ▸ List.mem_cons_self
      exact of_decide_eq_true (List.mem_filter.1 ha).2
  have hd : ∀ d : D.Dart, _ := fun d => hv (D.dartIndex d)
    (by rw [numCrossingsAt_codeList]; exact PD.CodeWord.dartIndex_lt D d)
  refine ⟨⟨{ hτ.1.toIsAngled with odd := fun d => ?_ }, fun d => ?_⟩, fun d ho => ?_⟩
  · have h1 := (hd d).1
    rw [edgeAt_dartIndex] at h1
    change dartValue D (turningAt D.codeList) (D.edge d) +
      dartValue D (turningAt D.codeList) d = 2 * B at h1
    change (dartValue D _ (D.edge d) : ℤ) - _ = -((dartValue D _ d : ℤ) - _)
    rw [← hB]
    omega
  · change CombinatorialMapB.cycleSum D.nextCorner
        (fun e => listTurning D (turningAt D.codeList) e - 1) d = 4 ∨
      CombinatorialMapB.cycleSum D.nextCorner
        (fun e => listTurning D (turningAt D.codeList) e - 1) d = -4
    rw [← cast_regionSum]
    rcases (hd d).2.1 with hh | hh
    · left; rw [hh, ← hB]; push_cast; ring
    · right
      rw [← hB]
      have hz := congrArg (fun a : ℕ => (a : ℤ)) hh
      push_cast at hz
      linarith
  · rw [← cast_regionSum]
    have hh := (hd d).2.2 (by rwa [overAt_dartIndex])
    rw [← hB]
    have hz := congrArg (fun a : ℕ => (a : ℤ)) hh
    push_cast at hz
    linarith

/-- The sums over the under darts of a crossing are read back. -/
theorem underAt_codeList (m : List ℕ) (c : D.Crossing) :
    underAt D.codeList m c.val = D.underSum (dartValue D m) c := by
  rw [underAt, oddBit_codeList, PD.underSum]
  simp only [D.isOver_eq c]
  change _ = ∑ i : Fin 4, _
  rw [Fin.sum_univ_four]
  cases D.oddOver c
  · change _ = (0 : ℕ) + m.getD (4 * c.val + 1) 0 + 0 + m.getD (4 * c.val + 3) 0
    simp
  · change _ = m.getD (4 * c.val + 0) 0 + 0 + m.getD (4 * c.val + 2) 0 + (0 : ℕ)
    simp

/-- The tests for states are the conditions on states. -/
theorem isStateList_iff (N : ℕ) (m : List ℕ) :
    IsStateList D.codeList N m ↔ dartValue D m ∈ D.vertexStates N := by
  rw [PD.mem_vertexStates, IsStateList, numCrossingsAt_codeList]
  refine and_congr ⟨fun h d => ?_, fun h x hx => ?_⟩ (and_congr ⟨fun h c => ?_, fun h c hc => ?_⟩
    ⟨fun h c => ?_, fun h c hc => ?_⟩)
  · have := h _ (PD.CodeWord.dartIndex_lt D d)
    rwa [edgeAt_dartIndex] at this
  · obtain ⟨d, rfl⟩ := exists_dartIndex_eq D hx
    rw [edgeAt_dartIndex]
    exact h d
  · have := h c.val c.isLt
    change ∑ i : Fin 4, m.getD (4 * c.val + i.val) 0 = _
    rw [Fin.sum_univ_four]
    exact this
  · have := h ⟨c, hc⟩
    change ∑ i : Fin 4, m.getD (4 * c + i.val) 0 = _ at this
    rw [Fin.sum_univ_four] at this
    exact this
  · rw [← underAt_codeList]
    exact h c.val c.isLt
  · have := h ⟨c, hc⟩
    rwa [← underAt_codeList] at this

/-- A sum over the states. -/
theorem sum_statesAt {M : Type*} [AddCommMonoid M] (N : ℕ) (f : (D.Dart → ℕ) → M) :
    ((statesAt D.codeList N).map fun m => f (dartValue D m)).sum =
      ∑ m ∈ D.vertexStates N, f m := by
  rw [← List.sum_toFinset _
    (show (statesAt D.codeList N).Nodup from (nodup_boxLists _ _).filter _)]
  refine sum_bij' (fun m _ => dartValue D m) (fun m _ => dartValues D m) (fun m hm => ?_)
    (fun m hm => ?_) (fun m hm => ?_) (fun m _ => funext (dartValue_dartValues D m))
    fun m _ => rfl
  · rw [List.mem_toFinset, statesAt, List.mem_filter, decide_eq_true_iff] at hm
    exact (isStateList_iff D N m).1 hm.2
  · rw [List.mem_toFinset, statesAt, List.mem_filter, decide_eq_true_iff, isStateList_iff,
      numCrossingsAt_codeList, funext (dartValue_dartValues D m)]
    exact ⟨dartValues_mem_boxLists D m fun d => Nat.lt_succ_of_le (PD.le_of_mem_vertexStates hm d),
      hm⟩
  · rw [List.mem_toFinset, statesAt, List.mem_filter] at hm
    exact dartValues_dartValue D hm.1

/-- The bilinear form is read back. -/
theorem cast_cornerSumAt (N : ℕ) (m : List ℕ) (hle : ∀ d, dartValue D m d ≤ N) :
    (cornerSumAt D.codeList N m : ℤ) = D.cornerForm N fun d => (dartValue D m d : ℤ) := by
  rw [cornerSumAt, numCrossingsAt_codeList, ← sum_dart, PD.cornerForm, PD.underDarts, sum_filter]
  push_cast
  refine sum_congr rfl fun d _ => ?_
  rw [overAt_dartIndex, bAt_dartIndex]
  cases D.isOver d
  · simp only [Bool.false_eq_true, if_false, if_true]
    change ((N - dartValue D m d : ℕ) : ℤ) * (dartValue D m (D.bPartner d) : ℤ) = _
    rw [Nat.cast_sub (hle d)]
  · simp

/-- The weight of a state is its drop up to a constant. -/
theorem posPart_sub_negPart (v : List ℕ) (N : ℕ) (m : List ℕ)
    (hm : dartValue D m ∈ D.vertexStates N) :
    (posPart D.codeList N m : ℤ) - negPart D.codeList v N m =
      PD.vertexDrop (listTurning D v) N (fun d => (dartValue D m d : ℤ)) -
        4 * N * D.groundCircles := by
  have hK : ((((List.range D.numCrossings).map fun c => underAt D.codeList m c - N).sum : ℕ) : ℤ) =
      D.transferSum N fun d => (dartValue D m d : ℤ) := by
    rw [← sum_crossing, PD.transferSum]
    push_cast
    refine sum_congr rfl fun c _ => ?_
    rw [underAt_codeList, Nat.cast_sub (((PD.mem_vertexStates D).1 hm).2.2 c), PD.cast_underSum]
  have hS : (turningBound D.numCrossings : ℤ) *
      (((List.range (4 * D.numCrossings)).map fun x => m.getD x 0).sum : ℕ) -
      (((List.range (4 * D.numCrossings)).map fun x => v.getD x 0 * m.getD x 0).sum : ℕ) =
      -∑ d, listTurning D v d * (dartValue D m d : ℤ) := by
    rw [← sum_dart, ← sum_dart]
    push_cast
    rw [mul_sum, ← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun d _ => ?_
    simp only [listTurning, dartValue]
    ring
  rw [posPart, negPart, numCrossingsAt_codeList, PD.vertexDrop, PD.weightAExponent,
    PD.weightTurnExponent]
  push_cast [cast_cornerSumAt D N m (PD.le_of_mem_vertexStates hm)] at hK hS ⊢
  linear_combination -2 * hK + hS

/-- The greatest entry of a list. -/
theorem foldr_max_eq {L : List ℕ} {a : ℕ} (h1 : ∀ x ∈ L, x ≤ a) (h2 : a ∈ L) :
    L.foldr max 0 = a := by
  refine le_antisymm ?_ ?_
  · clear h2
    induction L with
    | nil => exact Nat.zero_le _
    | cons x L ih =>
      exact max_le (h1 x List.mem_cons_self) (ih fun y hy => h1 y (List.mem_cons_of_mem _ hy))
  · clear h1
    induction L with
    | nil => simp at h2
    | cons x L ih =>
      rcases List.mem_cons.1 h2 with rfl | h
      · exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)

/-- The excess is read back. -/
theorem excessAt_codeList {v : List ℕ} (hτ : D.IsStateTurning (listTurning D v))
    (hA : D.IsAAdequate) (N : ℕ) (m : List ℕ) (hm : m ∈ statesAt D.codeList N) :
    excessAt D.codeList v N m = PD.vertexExcess (listTurning D v) N (dartValue D m) := by
  classical
  have hst : ∀ m' ∈ statesAt D.codeList N, dartValue D m' ∈ D.vertexStates N := fun m' h =>
    (isStateList_iff D N m').1 (of_decide_eq_true (List.mem_filter.1 h).2)
  have e := PD.eight_mul_vertexExcess hτ hA (hst m hm)
  set g := PD.stateNear (listTurning D v) 0 N with hg
  have hgm := PD.stateNear_zero_mem hτ hA N
  have hgv : dartValue D (dartValues D g) = g := funext (dartValue_dartValues D g)
  have hgl : dartValues D g ∈ statesAt D.codeList N := by
    refine List.mem_filter.2 ⟨dartValues_mem_boxLists D g fun d =>
      Nat.lt_succ_of_le (PD.le_of_mem_vertexStates hgm d), decide_eq_true ?_⟩
    rw [isStateList_iff, hgv]
    exact hgm
  have hg0 : PD.vertexDrop (listTurning D v) N (fun d => (g d : ℤ)) = 0 := by
    rw [funext (PD.cast_stateNear_zero (τ := listTurning D v) N)]
    exact PD.vertexDrop_smul_groundOut hτ hA (N : ℤ)
  rw [excessAt]
  have hmax : ((statesAt D.codeList N).map fun m' =>
      (posPart D.codeList N m + negPart D.codeList v N m') -
        (negPart D.codeList v N m + posPart D.codeList N m')).foldr max 0 =
      8 * PD.vertexExcess (listTurning D v) N (dartValue D m) := by
    refine foldr_max_eq (fun x hx => ?_) ?_
    · obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hx
      have h1 := posPart_sub_negPart D v N m (hst m hm)
      have h2 := posPart_sub_negPart D v N m' (hst m' hm')
      have h3 := PD.eight_mul_vertexExcess hτ hA (hst m' hm')
      omega
    · refine List.mem_map.2 ⟨dartValues D g, hgl, ?_⟩
      have h1 := posPart_sub_negPart D v N m (hst m hm)
      have h2 := posPart_sub_negPart D v N (dartValues D g) (hst _ hgl)
      rw [hgv] at h2
      rw [hg0] at h2
      omega
  rw [hmax, Nat.mul_div_cancel_left _ (by norm_num : 0 < 8)]

/-- A product over a list of numbers of operations on truncated series. -/
theorem foldl_truncList {d : ℕ} {op : List ℤ → ℕ → List ℤ} {f : ℕ → PowerSeries ℤ}
    (h : ∀ x p, op (truncList d p) x = truncList d (p * f x)) :
    ∀ (L : List ℕ) (p : PowerSeries ℤ),
      L.foldl op (truncList d p) = truncList d (p * (L.map f).prod)
  | [], p => by simp
  | x :: L, p => by
    rw [List.foldl_cons, h, foldl_truncList h L, List.map_cons, List.prod_cons, mul_assoc]

/-- The series of a state is read back. -/
theorem seriesAt_codeList (N : ℕ) (m : List ℕ) (d : ℕ) :
    seriesAt D.codeList N m d = truncList d (D.vertexSeries N (dartValue D m)) := by
  rw [seriesAt, oneCoeffs_eq, numCrossingsAt_codeList,
    foldl_truncList (f := fun x => if overAt D.codeList x then 1 else
      qPochhammerSelf X (m.getD x 0) * invOfUnit (qPochhammerSelf X (N - m.getD x 0)) 1)
      (fun x p => by
        cases overAt D.codeList x
        · simp only [Bool.false_eq_true, if_false]
          rw [pochMul_truncList, pochDiv_truncList, mul_assoc]
        · simp),
    foldl_truncList (f := fun c => invOfUnit (qPochhammerSelf X (underAt D.codeList m c - N)) 1)
      (fun x p => pochDiv_truncList _ d p), one_mul, PD.vertexSeries]
  congr 1
  congr 1
  · rw [PD.underDarts, prod_filter, ← prod_map_range_dart D]
    refine prod_congr rfl fun e _ => ?_
    rw [overAt_dartIndex]
    cases D.isOver e
    · simp [dartValue]
    · simp
  · rw [← List.prod_toFinset _ List.nodup_range, List.toFinset_range, ← Fin.prod_univ_eq_prod_range]
    exact prod_congr rfl fun c _ => by rw [underAt_codeList]

/-- **The tail series is read back.** -/
theorem tailAt_codeList (h : D.IsAlternating) (hA : D.IsAAdequate) (N d : ℕ) :
    tailAt D.codeList N d =
      truncList d (PD.vertexTail (listTurning D (turningAt D.codeList)) N) := by
  set τ := listTurning D (turningAt D.codeList) with hτdef
  have hτ := (isCentredTurning_turningAt D h).isStateTurning
  rw [← hτdef] at hτ
  have hzero : shiftCoeffs false d (oneCoeffs d) = truncList d 0 := by
    rw [oneCoeffs_eq, shiftCoeffs_truncList]
    refine List.map_congr_left fun j hj => ?_
    rw [List.mem_range] at hj
    simp [coeff_X_pow, hj.ne]
  have hsum : ∀ (L : List (List ℕ)), (∀ m ∈ L, m ∈ statesAt D.codeList N) → ∀ p : PowerSeries ℤ,
      L.foldl (fun L m => addCoeffs L (termAt D.codeList (turningAt D.codeList) N m d))
          (truncList d p) =
        truncList d (p + (L.map fun m => PD.vertexTerm τ N (dartValue D m)).sum) := by
    intro L
    induction L with
    | nil => simp
    | cons m L ih =>
      intro hL p
      have hm := hL m List.mem_cons_self
      have hm' : dartValue D m ∈ D.vertexStates N :=
        (isStateList_iff D N m).1 (of_decide_eq_true (List.mem_filter.1 hm).2)
      have hterm : termAt D.codeList (turningAt D.codeList) N m d =
          truncList d (PD.vertexTerm τ N (dartValue D m)) := by
        rw [termAt, seriesAt_codeList, excessAt_codeList D hτ hA N m hm, shiftCoeffs_truncList,
          PD.vertexTerm, ← cast_cornerSumAt D N m (PD.le_of_mem_vertexStates hm'), Int.natAbs_natCast]
        congr 2
        congr 1
        rcases Nat.mod_two_eq_zero_or_one (cornerSumAt D.codeList N m) with hh | hh <;>
          simp [hh, neg_one_pow_eq_pow_mod_two (n := cornerSumAt D.codeList N m)]
      rw [List.foldl_cons, hterm, addCoeffs_truncList,
        ih (fun m' h' => hL m' (List.mem_cons_of_mem _ h')), List.map_cons, List.sum_cons,
        add_assoc]
  rw [tailAt, hzero, hsum _ (fun _ h => h), zero_add, sum_statesAt D N (PD.vertexTerm τ N),
    loopsAt_codeList, PD.vertexTail]
  have hG : ∀ p : PowerSeries ℤ, mulOneSub (N + 1) (divOneSub 1 (truncList d p)) =
      truncList d (p * ∑ i ∈ range (N + 1), X ^ i) := fun p => by
    rw [divOneSub_truncList Nat.one_pos, mulOneSub_truncList]
    congr 1
    rw [← geom_sum_mul_neg (X : PowerSeries ℤ) (N + 1), pow_one]
    have h1 := mul_invOfUnit (1 - X : PowerSeries ℤ) 1 (by simp)
    linear_combination (∑ i ∈ range (N + 1), (X : PowerSeries ℤ) ^ i) * p * h1
  have hloops : ∀ (k : ℕ) (p : PowerSeries ℤ),
      (fun L => mulOneSub (N + 1) (divOneSub 1 L))^[k] (truncList d p) =
        truncList d (p * (∑ i ∈ range (N + 1), X ^ i) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro p; rw [Function.iterate_succ_apply, hG, ih, pow_succ', mul_assoc]
  exact hloops _ _

/-- **The coefficients of the tail series are read back.** -/
theorem tailCoeff_codeList (h : D.IsAlternating) (hA : D.IsAAdequate) (N i : ℕ) :
    tailCoeff (D.codeList, N, i) =
      coeff i (PD.vertexTail (listTurning D (turningAt D.codeList)) N) := by
  rw [tailCoeff, tailAt_codeList D h hA, getD_truncList (Nat.lt_succ_self i)]

/-- **The coefficients computed from the code are those at the top of the decorated bracket.** -/
theorem tailCoeff_eq_coeff_topNormalised (h : D.IsAlternating) (hA : D.IsAAdequate) (N i : ℕ) :
    tailCoeff (D.codeList, N, i) =
      coeff (4 * i) (LinkPoly.topNormalised (LinkPoly.decoratedBracket D N)) := by
  rw [tailCoeff_codeList D h hA,
    PD.topNormalised_decoratedBracket (isCentredTurning_turningAt D h).1 hA, coeff_expand_mul]

/-! ### Primitive recursion -/

open Primrec

variable {α : Type*} [Primcodable α]

/-- A sum over a range of numbers is primitive recursive. -/
theorem primrec_sumRange {f : α → ℕ} {g : α → ℕ → ℕ} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a => ((List.range (f a)).map (g a)).sum :=
  (list_foldr (primrec_mapRange hf hg) (const 0)
    (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq fun _ => List.sum_eq_foldr.symm

/-- A test on all numbers below a bound. -/
theorem primrecPred_allBelow {f : α → ℕ} {P : α → ℕ → Prop} (hf : Primrec f)
    (hP : PrimrecPred fun p : α × ℕ => P p.1 p.2) : PrimrecPred fun a => ∀ x < f a, P a x :=
  ((PrimrecRel.forall_mem_list (R := fun x a => P a x) (hP.comp (snd.pair fst))).comp
    (list_range.comp hf) Primrec.id).of_eq fun _ => by simp [List.mem_range]

/-- The sums over regions are primitive recursive. -/
theorem primrec_regionSum :
    Primrec fun q : List ℕ × List ℕ × ℕ => regionSum q.1 q.2.1 q.2.2 :=
  primrec_sumRange (nat_mul.comp (const 4) (primrec_numCrossingsAt.comp fst))
    (Primrec.ite (Primrec.eq.comp (primrec_sameRegion.comp
      ((fst.comp fst).pair ((snd.comp (snd.comp fst)).pair snd))) (const true))
      (primrec_natGetD (fst.comp (snd.comp fst)) snd) (const 0)).to₂

/-- The sizes of regions are primitive recursive. -/
theorem primrec_regionSize : Primrec₂ regionSize :=
  (primrec_sumRange (nat_mul.comp (const 4) (primrec_numCrossingsAt.comp fst))
    (Primrec.ite (Primrec.eq.comp (primrec_sameRegion.comp
      ((fst.comp fst).pair ((snd.comp fst).pair snd))) (const true))
      (const 1) (const 0)).to₂).to₂

/-- The bound of the search is primitive recursive. -/
theorem primrec_turningBound : Primrec turningBound :=
  (nat_mul.comp (nat_mul.comp (nat_mul.comp (const 4) Primrec.id)
      (nat_mul.comp (const 4) Primrec.id))
    (nat_add.comp (nat_mul.comp (const 4) Primrec.id) (const 4))).of_eq fun c => by
      simp only [turningBound, id]
      ring

/-- The test for turnings is primitive recursive. -/
theorem primrecPred_isTurningList :
    PrimrecPred fun q : (List ℕ × ℕ) × List ℕ => IsTurningList q.1.1 q.1.2 q.2 := by
  have hl : Primrec fun p : ((List ℕ × ℕ) × List ℕ) × ℕ => p.1.1.1 :=
    fst.comp (fst.comp fst)
  have hB : Primrec fun p : ((List ℕ × ℕ) × List ℕ) × ℕ => p.1.1.2 :=
    snd.comp (fst.comp fst)
  have hS : Primrec fun p : ((List ℕ × ℕ) × List ℕ) × ℕ => regionSum p.1.1.1 p.1.2 p.2 :=
    (primrec_regionSum.comp (hl.pair ((snd.comp fst).pair snd))).of_eq fun _ => rfl
  have hM : Primrec fun p : ((List ℕ × ℕ) × List ℕ) × ℕ =>
      regionSize p.1.1.1 p.2 * (p.1.1.2 + 1) :=
    nat_mul.comp (primrec_regionSize.comp hl snd) (succ.comp hB)
  have h1 : PrimrecPred fun p : ((List ℕ × ℕ) × List ℕ) × ℕ =>
      p.1.2.getD (edgeAt p.1.1.1 p.2) 0 + p.1.2.getD p.2 0 = 2 * p.1.1.2 :=
    Primrec.eq.comp (nat_add.comp (primrec_natGetD (snd.comp fst) (primrec_edgeAt.comp hl snd))
      (primrec_natGetD (snd.comp fst) snd)) (nat_mul.comp (const 2) hB)
  have h2 := Primrec.eq.comp hS (nat_add.comp hM (const 4))
  have h3 := Primrec.eq.comp (nat_add.comp hS (const 4)) hM
  have h4 : PrimrecPred fun p : ((List ℕ × ℕ) × List ℕ) × ℕ =>
      overAt p.1.1.1 p.2 = true := Primrec.eq.comp (primrec_overAt.comp hl snd) (const true)
  refine (primrecPred_allBelow (P := fun q x =>
      q.2.getD (edgeAt q.1.1 x) 0 + q.2.getD x 0 = 2 * q.1.2 ∧
        (regionSum q.1.1 q.2 x = regionSize q.1.1 x * (q.1.2 + 1) + 4 ∨
            regionSum q.1.1 q.2 x + 4 = regionSize q.1.1 x * (q.1.2 + 1)) ∧
          (overAt q.1.1 x = true →
            regionSum q.1.1 q.2 x + 4 = regionSize q.1.1 x * (q.1.2 + 1)))
    (nat_mul.comp (const 4) (primrec_numCrossingsAt.comp (fst.comp fst))) ?_).of_eq fun q => ?_
  · exact (h1.and ((h2.or h3).and (h4.not.or h3))).of_eq fun p => by
      simp only [imp_iff_not_or]
  · rfl

/-- The search for a turning is primitive recursive. -/
theorem primrec_turningAt : Primrec turningAt := by
  have hB : Primrec fun l => turningBound (numCrossingsAt l) :=
    primrec_turningBound.comp primrec_numCrossingsAt
  have hrel : PrimrecRel fun (v : List ℕ) (q : List ℕ × ℕ) => IsTurningList q.1 q.2 v :=
    primrecPred_isTurningList.comp (snd.pair fst)
  exact (list_headI.comp ((PrimrecRel.listFilter hrel).comp
    (primrec_boxLists.comp (succ.comp (nat_mul.comp (const 2) hB))
      (nat_mul.comp (const 4) primrec_numCrossingsAt)) (Primrec.id.pair hB))).of_eq fun l => rfl

/-- The sums over under darts are primitive recursive. -/
theorem primrec_underAt : Primrec fun q : (List ℕ × List ℕ) × ℕ => underAt q.1.1 q.1.2 q.2 := by
  have hm : ∀ k : ℕ, Primrec fun q : (List ℕ × List ℕ) × ℕ => q.1.2.getD (4 * q.2 + k) 0 := fun k =>
    primrec_natGetD (snd.comp fst) (nat_add.comp (nat_mul.comp (const 4) snd) (const k))
  exact Primrec.ite (Primrec.eq.comp (primrec_oddBit.comp (fst.comp fst) snd) (const true))
    (nat_add.comp (hm 0) (hm 2)) (nat_add.comp (hm 1) (hm 3))

/-- The test for states is primitive recursive. -/
theorem primrecPred_isStateList :
    PrimrecPred fun q : (List ℕ × ℕ) × List ℕ => IsStateList q.1.1 q.1.2 q.2 := by
  have hl : Primrec fun p : ((List ℕ × ℕ) × List ℕ) × ℕ => p.1.1.1 := fst.comp (fst.comp fst)
  have hN : Primrec fun p : ((List ℕ × ℕ) × List ℕ) × ℕ => p.1.1.2 := snd.comp (fst.comp fst)
  have hm : ∀ k : ℕ, Primrec fun p : ((List ℕ × ℕ) × List ℕ) × ℕ => p.1.2.getD (4 * p.2 + k) 0 :=
    fun k => primrec_natGetD (snd.comp fst) (nat_add.comp (nat_mul.comp (const 4) snd) (const k))
  have hn : Primrec fun q : (List ℕ × ℕ) × List ℕ => numCrossingsAt q.1.1 :=
    primrec_numCrossingsAt.comp (fst.comp fst)
  refine ((primrecPred_allBelow (P := fun q x =>
      q.2.getD x 0 + q.2.getD (edgeAt q.1.1 x) 0 = q.1.2) (nat_mul.comp (const 4) hn) ?_).and
    ((primrecPred_allBelow (P := fun q c => q.2.getD (4 * c) 0 + q.2.getD (4 * c + 1) 0 +
      q.2.getD (4 * c + 2) 0 + q.2.getD (4 * c + 3) 0 = 2 * q.1.2) hn ?_).and
    (primrecPred_allBelow (P := fun q c => q.1.2 ≤ underAt q.1.1 q.2 c) hn ?_))).of_eq
      fun _ => Iff.rfl
  · exact Primrec.eq.comp (nat_add.comp (primrec_natGetD (snd.comp fst) snd)
      (primrec_natGetD (snd.comp fst) (primrec_edgeAt.comp hl snd))) hN
  · exact Primrec.eq.comp (nat_add.comp (nat_add.comp (nat_add.comp (hm 0) (hm 1)) (hm 2)) (hm 3))
      (nat_mul.comp (const 2) hN)
  · exact nat_le.comp hN (primrec_underAt.comp ((hl.pair (snd.comp fst)).pair snd))

/-- The list of states is primitive recursive. -/
theorem primrec_statesAt : Primrec₂ statesAt := by
  have hrel : PrimrecRel fun (m : List ℕ) (q : List ℕ × ℕ) => IsStateList q.1 q.2 m :=
    primrecPred_isStateList.comp (snd.pair fst)
  exact ((PrimrecRel.listFilter hrel).comp (primrec_boxLists.comp (succ.comp snd)
    (nat_mul.comp (const 4) (primrec_numCrossingsAt.comp fst))) Primrec.id).of_eq fun q => rfl

/-- The bilinear form is primitive recursive. -/
theorem primrec_cornerSumAt :
    Primrec fun q : (List ℕ × ℕ) × List ℕ => cornerSumAt q.1.1 q.1.2 q.2 :=
  primrec_sumRange (nat_mul.comp (const 4) (primrec_numCrossingsAt.comp (fst.comp fst)))
    (Primrec.ite (Primrec.eq.comp (primrec_overAt.comp (fst.comp (fst.comp fst)) snd) (const true))
      (const 0)
      (nat_mul.comp (nat_sub.comp (snd.comp (fst.comp fst)) (primrec_natGetD (snd.comp fst) snd))
        (primrec_natGetD (snd.comp fst) (primrec_bAt.comp (fst.comp (fst.comp fst)) snd)))).to₂

/-- The positive part of the weight is primitive recursive. -/
theorem primrec_posPart : Primrec fun q : (List ℕ × ℕ) × List ℕ => posPart q.1.1 q.1.2 q.2 :=
  nat_add.comp (nat_mul.comp (const 4) primrec_cornerSumAt)
    (nat_mul.comp (primrec_turningBound.comp (primrec_numCrossingsAt.comp (fst.comp fst)))
      (primrec_sumRange (nat_mul.comp (const 4) (primrec_numCrossingsAt.comp (fst.comp fst)))
        (primrec_natGetD (snd.comp fst) snd).to₂))

/-- The negative part of the weight is primitive recursive. -/
theorem primrec_negPart : Primrec fun q : ((List ℕ × List ℕ) × ℕ) × List ℕ =>
    negPart q.1.1.1 q.1.1.2 q.1.2 q.2 := by
  have hl : Primrec fun q : ((List ℕ × List ℕ) × ℕ) × List ℕ => numCrossingsAt q.1.1.1 :=
    primrec_numCrossingsAt.comp (fst.comp (fst.comp fst))
  exact nat_add.comp (nat_mul.comp (const 2) (primrec_sumRange hl
      (nat_sub.comp (primrec_underAt.comp
        (((fst.comp (fst.comp (fst.comp fst))).pair (snd.comp fst)).pair snd))
        (snd.comp (fst.comp fst))).to₂))
    (primrec_sumRange (nat_mul.comp (const 4) hl)
      (nat_mul.comp (primrec_natGetD (snd.comp (fst.comp (fst.comp fst))) snd)
        (primrec_natGetD (snd.comp fst) snd)).to₂)

/-- The excess is primitive recursive. -/
theorem primrec_excessAt : Primrec fun q : ((List ℕ × List ℕ) × ℕ) × List ℕ =>
    excessAt q.1.1.1 q.1.1.2 q.1.2 q.2 := by
  let Q := ((List ℕ × List ℕ) × ℕ) × List ℕ
  have hpos : Primrec fun q : Q => posPart q.1.1.1 q.1.2 q.2 :=
    (primrec_posPart.comp (((fst.comp (fst.comp fst)).pair (snd.comp fst)).pair snd)).of_eq
      fun _ => rfl
  have hpos' : Primrec fun p : Q × List ℕ => posPart p.1.1.1.1 p.1.1.2 p.2 :=
    (primrec_posPart.comp
      (((fst.comp (fst.comp (fst.comp fst))).pair (snd.comp (fst.comp fst))).pair snd)).of_eq
      fun _ => rfl
  have hneg' : Primrec fun p : Q × List ℕ => negPart p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.2 :=
    (primrec_negPart.comp ((fst.comp fst).pair snd)).of_eq fun _ => rfl
  have hd : Primrec₂ fun (q : Q) (m' : List ℕ) =>
      (posPart q.1.1.1 q.1.2 q.2 + negPart q.1.1.1 q.1.1.2 q.1.2 m') -
        (negPart q.1.1.1 q.1.1.2 q.1.2 q.2 + posPart q.1.1.1 q.1.2 m') :=
    ((nat_sub.comp (nat_add.comp (hpos.comp fst) hneg')
      (nat_add.comp (primrec_negPart.comp fst) hpos')).of_eq fun _ => rfl).to₂
  exact (nat_div.comp (list_foldr (list_map
      (primrec_statesAt.comp (fst.comp (fst.comp fst)) (snd.comp fst)) hd) (const 0)
    (nat_max.comp (fst.comp snd) (snd.comp snd)).to₂) (const 8)).of_eq fun _ => rfl

/-- The series of a state is primitive recursive. -/
theorem primrec_seriesAt : Primrec fun q : ((List ℕ × ℕ) × List ℕ) × ℕ =>
    seriesAt q.1.1.1 q.1.1.2 q.1.2 q.2 := by
  let Q := ((List ℕ × ℕ) × List ℕ) × ℕ
  have hn : Primrec fun q : Q => numCrossingsAt q.1.1.1 :=
    primrec_numCrossingsAt.comp (fst.comp (fst.comp fst))
  have hl : Primrec fun p : Q × List ℤ × ℕ => p.1.1.1.1 :=
    fst.comp (fst.comp (fst.comp fst))
  have hN : Primrec fun p : Q × List ℤ × ℕ => p.1.1.1.2 :=
    snd.comp (fst.comp (fst.comp fst))
  have hm : Primrec fun p : Q × List ℤ × ℕ => p.1.1.2 := snd.comp (fst.comp fst)
  have h1 : Primrec₂ fun (q : Q) (p : List ℤ × ℕ) => if overAt q.1.1.1 p.2 then p.1
      else pochDiv (q.1.1.2 - q.1.2.getD p.2 0) (pochMul (q.1.2.getD p.2 0) p.1) :=
    (Primrec.ite (Primrec.eq.comp (primrec_overAt.comp hl (snd.comp snd)) (const true))
      (fst.comp snd)
      (primrec_pochDiv.comp (nat_sub.comp hN (primrec_natGetD hm (snd.comp snd)))
        (primrec_pochMul.comp (primrec_natGetD hm (snd.comp snd)) (fst.comp snd)))).to₂
  have h2 : Primrec₂ fun (q : Q) (p : List ℤ × ℕ) =>
      pochDiv (underAt q.1.1.1 q.1.2 p.2 - q.1.1.2) p.1 :=
    ((primrec_pochDiv.comp (nat_sub.comp (primrec_underAt.comp ((hl.pair hm).pair (snd.comp snd)))
      hN) (fst.comp snd)).of_eq fun _ => rfl).to₂
  exact (list_foldl (list_range.comp hn)
    (list_foldl (list_range.comp (nat_mul.comp (const 4) hn)) (primrec_oneCoeffs.comp snd) h1)
      h2).of_eq fun _ => rfl

/-- The contribution of a state is primitive recursive. -/
theorem primrec_termAt : Primrec fun q : (((List ℕ × List ℕ) × ℕ) × List ℕ) × ℕ =>
    termAt q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2 := by
  let Q := (((List ℕ × List ℕ) × ℕ) × List ℕ) × ℕ
  have hq : Primrec fun q : Q => ((q.1.1.1.1, q.1.1.2), q.1.2) :=
    ((fst.comp (fst.comp (fst.comp fst))).pair (snd.comp (fst.comp fst))).pair (snd.comp fst)
  exact (primrec_shiftCoeffs.comp
    ((Primrec.eq.comp (nat_mod.comp (primrec_cornerSumAt.comp hq) (const 2)) (const 1)).decide.pair
      ((primrec_excessAt.comp fst).pair (primrec_seriesAt.comp (hq.pair snd))))).of_eq fun _ => rfl

/-- **The coefficients are primitive recursive in the code, the colour and the degree.** -/
theorem primrec_tailCoeff : Primrec tailCoeff := by
  let Q := List ℕ × ℕ × ℕ
  have hl : Primrec fun q : Q => q.1 := fst
  have hd : Primrec fun q : Q => q.2.2 + 1 := succ.comp (snd.comp snd)
  have hstep : Primrec₂ fun (q : Q) (p : List ℤ × List ℕ) =>
      addCoeffs p.1 (termAt q.1 (turningAt q.1) q.2.1 p.2 (q.2.2 + 1)) :=
    ((primrec_addCoeffs.comp (fst.comp snd)
      (primrec_termAt.comp (((((hl.comp fst).pair (primrec_turningAt.comp (hl.comp fst))).pair
        (fst.comp (snd.comp fst))).pair (snd.comp snd)).pair (hd.comp fst)))).of_eq
      fun _ => rfl).to₂
  have hloop : Primrec₂ fun (q : Q) (L : List ℤ) => mulOneSub (q.2.1 + 1) (divOneSub 1 L) :=
    (primrec_mulOneSub.comp (succ.comp (fst.comp (snd.comp fst)))
      (primrec_divOneSub.comp (const 1) snd)).to₂
  exact (primrec_intGetD (nat_iterate (primrec_loopsAt.comp hl)
    (list_foldl (primrec_statesAt.comp hl (fst.comp snd))
      (primrec_shiftCoeffs.comp ((const false).pair (hd.pair (primrec_oneCoeffs.comp hd)))) hstep)
    hloop) (snd.comp snd)).of_eq fun _ => rfl

end StandardForms.JonesTail
