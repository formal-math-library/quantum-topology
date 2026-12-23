import Canon.Other.Proofs.Lemmas.Braid.Closure.Components
import Canon.Other.Proofs.Lemmas.KnotPolynomial.DiagramNetwork
import Mathlib.Data.Matrix.Mul

/-!
# State sums of closed braids as traces

The edges of the diagram of a closed braid in which every position is touched cross the levels
between the letters: a labelling of the edges is a closed path of labellings of the positions.
So a state sum whose edge weights sit on the edges round the axis is the weighted trace of the
product of the matrices of the letters, and cut at one such edge it is the same sum with the label
of that position fixed.

## Main results

* `Canon.MelvinMorton.stateWeightSum_closureDiagram`
* `Canon.MelvinMorton.cutWeightSum_closureDiagram`
-/

noncomputable section

namespace Canon.MelvinMorton

open BraidWord Finset

/-- A product of matrices is a sum over paths. -/
theorem prod_map_apply {α X R : Type*} [CommRing R] [Fintype X] [DecidableEq X]
    (f : α → Matrix X X R) :
    ∀ (l : List α) (s t : X), (l.map f).prod s t =
      ∑ L : Fin (l.length + 1) → X, if L 0 = s ∧ L (Fin.last _) = t then
        ∏ c : Fin l.length, f (l.get c) (L c.castSucc) (L c.succ) else 0
  | [], s, t => by
    refine Eq.trans ?_ (Fintype.sum_equiv (Equiv.funUnique (Fin 1) X).symm
      (fun x => if x = s ∧ x = t then (1 : R) else 0) _ fun x => ?_)
    · simp [Matrix.one_apply, ite_and]
    · simp
  | a :: l, s, t => by
    refine Eq.trans ?_ (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (l.length + 2) => X)
      (fun p => if p.1 = s ∧ p.2 (Fin.last _) = t then
        f a p.1 (p.2 0) * ∏ c : Fin l.length, f (l.get c) (p.2 c.castSucc) (p.2 c.succ) else 0)
      _ fun p => ?_)
    · simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, prod_map_apply f l,
        Finset.mul_sum, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [Finset.sum_eq_single (L 0), Finset.sum_eq_single s]
      · simp
      all_goals simp +contextual [eq_comm]
    · simp [Fin.consEquiv, Fin.prod_univ_succ, ← Fin.succ_last]

variable {n : ℕ} (w : BraidWord n) {ι R : Type*} [CommRing R]

/-- The position in which a visit enters its crossing: the upper strand of a positive crossing
enters from the right. -/
def visitPos (v : Fin w.length × Bool) : Fin n :=
  if v.2 = (w.get v.1).2 then BraidGroup.right (w.get v.1).1 else BraidGroup.left (w.get v.1).1

/-- The visit that enters a crossing in a given position. -/
def visitAt (c : Fin w.length) (p : Fin n) : Fin w.length × Bool :=
  (c, if p = BraidGroup.right (w.get c).1 then (w.get c).2 else !(w.get c).2)

/-- The position of a visit is touched by its crossing. -/
theorem touches_visitPos (v : Fin w.length × Bool) : w.Touches v.1 (visitPos w v) := by
  unfold visitPos Touches
  split <;> simp

/-- The visit that enters at the position of a visit is that visit. -/
theorem visitAt_visitPos (v : Fin w.length × Bool) : visitAt w v.1 (visitPos w v) = v := by
  obtain ⟨c, o⟩ := v
  unfold visitAt visitPos
  split <;> simp_all [left_ne_right]
  cases o <;> cases h : (w[(c : ℕ)]).2 <;> simp_all

/-- The visit that enters at a touched position has that position. -/
theorem visitPos_visitAt {c : Fin w.length} {p : Fin n} (h : w.Touches c p) :
    visitPos w (visitAt w c p) = p := by
  rcases h with h | h <;> subst h <;> simp [visitAt, visitPos, left_ne_right]

/-- A visit leaves in the position in which the other visit of its crossing enters. -/
theorem nextVisit_closureDiagram (v : Fin w.length × Bool) :
    w.closureDiagram.nextVisit v = visitAt w
      (w.nextCrossing (visitPos w (v.1, !v.2)) v.1) (visitPos w (v.1, !v.2)) := by
  obtain ⟨c, o⟩ := v
  set q := visitPos w (c, !o) with hq
  have hs : (c, w.closureDiagram.outSlot c o) = slotOf w c true q := by
    refine Prod.ext rfl ?_
    show (if o then (if (w.get c).2 then 1 else 3) else (2 : Fin 4)) = _
    cases o <;> cases hb : (w.get c).2 <;>
      simp_all [slotOf, slotAt, visitPos, left_ne_right]
  refine (congrArg (fun x => w.closureDiagram.visitOfSlot x)
    ((congrArg (fun x => w.closureDiagram.edge x) hs).trans
      (edge_slotOf_out (touches_visitPos w (c, !o))))).trans ?_
  refine Prod.ext rfl ?_
  show ![false, true, false, true] (slotAt (w.get (w.nextCrossing q c)).2 false
    (decide (q = BraidGroup.right (w.get (w.nextCrossing q c)).1))) = if q =
      BraidGroup.right (w.get (w.nextCrossing q c)).1 then (w.get (w.nextCrossing q c)).2
      else !(w.get (w.nextCrossing q c)).2
  generalize (w.get (w.nextCrossing q c)).2 = b
  by_cases hr : q = BraidGroup.right (w.get (w.nextCrossing q c)).1
  · rw [decide_eq_true hr, if_pos hr]; cases b <;> rfl
  · rw [decide_eq_false hr, if_neg hr]; cases b <;> rfl

variable {w} (hw : ∀ p, IsTouched w p)

open Classical in
/-- The first crossing not above the level `k` in a position, else the highest one of all. -/
def crossingFrom (k : ℕ) (p : Fin n) : Fin w.length :=
  if h : ∃ c : Fin w.length, k ≤ c ∧ w.Touches c p then Fin.find _ h else Fin.find _ (hw p)

/-- The chosen crossing touches the position. -/
theorem crossingFrom_touches (k : ℕ) (p : Fin n) : w.Touches (crossingFrom hw k p) p := by
  unfold crossingFrom
  split
  · next h => exact (Fin.find_spec h).2
  · exact Fin.find_spec (hw p)

/-- The least crossing from the level on that touches the position is the chosen one. -/
theorem crossingFrom_eq {k : ℕ} {c : Fin w.length} {p : Fin n} (hk : k ≤ c) (hc : w.Touches c p)
    (hmin : ∀ j : Fin w.length, k ≤ j → j < c → ¬ w.Touches j p) : crossingFrom hw k p = c := by
  unfold crossingFrom
  rw [dif_pos ⟨c, hk, hc⟩, Fin.find_eq_iff]
  exact ⟨⟨hk, hc⟩, fun j hj h => hmin j h.1 hj h.2⟩

/-- When no crossing from the level on touches a position the choice goes round the axis. -/
theorem crossingFrom_of_none {k : ℕ} {p : Fin n}
    (h : ∀ j : Fin w.length, k ≤ j → ¬ w.Touches j p) :
    crossingFrom hw k p = crossingFrom hw 0 p := by
  unfold crossingFrom
  rw [dif_neg (fun ⟨j, h₁, h₂⟩ => h j h₁ h₂)]
  obtain ⟨c, hc⟩ := hw p
  rw [dif_pos ⟨c, Nat.zero_le _, hc⟩]
  simp

/-- A crossing that does not touch a position does not change the choice. -/
theorem crossingFrom_succ {c : Fin w.length} {p : Fin n} (h : ¬ w.Touches c p) :
    crossingFrom hw (c + 1) p = crossingFrom hw c p := by
  unfold crossingFrom
  have : ∀ j : Fin w.length, ((c : ℕ) + 1 ≤ j ∧ w.Touches j p) ↔ ((c : ℕ) ≤ j ∧ w.Touches j p) :=
    fun j => ⟨fun e => ⟨by omega, e.2⟩, fun e => ⟨Nat.lt_of_le_of_ne e.1 fun he =>
      h (Fin.ext he ▸ e.2), e.2⟩⟩
  simp only [this]

/-- The visit in which the edge that crosses the level `k` in a position ends. -/
def edgeAt (k : ℕ) (p : Fin n) : Fin w.length × Bool := visitAt w (crossingFrom hw k p) p

/-- The edge at a position ends in that position. -/
theorem visitPos_edgeAt (k : ℕ) (p : Fin n) : visitPos w (edgeAt hw k p) = p :=
  visitPos_visitAt w (crossingFrom_touches hw k p)

/-- At the level of a crossing the edge at a position of it ends in its visit. -/
theorem edgeAt_visitPos (v : Fin w.length × Bool) : edgeAt hw v.1 (visitPos w v) = v := by
  rw [edgeAt, crossingFrom_eq hw le_rfl (touches_visitPos w v)
    fun j h₁ h₂ => absurd h₂ (not_lt.2 h₁), visitAt_visitPos]

/-- Just past a crossing the edge at the outgoing position of a visit ends in the next visit. -/
theorem edgeAt_succ (v : Fin w.length × Bool) :
    edgeAt hw (v.1 + 1) (visitPos w (v.1, !v.2)) = w.closureDiagram.nextVisit v := by
  rw [nextVisit_closureDiagram, edgeAt]
  refine congrArg (visitAt w · _) ?_
  have ht := touches_visitPos w (v.1, !v.2)
  rcases nextCrossing_spec ht with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact crossingFrom_eq hw h₁ (w.touches_nextCrossing ht) fun j e₁ e₂ => h₂ j e₁ e₂
  · rw [crossingFrom_of_none hw fun j e => h₁ j e]
    exact crossingFrom_eq hw (Nat.zero_le _) (w.touches_nextCrossing ht) fun j _ e => h₂ j e

/-- An edge crosses the highest level exactly when it ends at the first crossing of its
position. -/
theorem isFirst_iff (v : Fin w.length × Bool) :
    IsFirst w v.1 (visitPos w v) ↔ edgeAt hw 0 (visitPos w v) = v := by
  refine ⟨fun h => ?_, fun h => ⟨touches_visitPos w v, fun j hj hjt => ?_⟩⟩
  · rw [edgeAt, crossingFrom_eq hw (Nat.zero_le _) h.1 fun j _ e => h.2 j e, visitAt_visitPos]
  · have hv : crossingFrom hw 0 (visitPos w v) = v.1 := congrArg Prod.fst h
    have hle := Fin.find_le_of_pos (p := fun c : Fin w.length => (0 : ℕ) ≤ c ∧ w.Touches c
      (visitPos w v)) ⟨j, Nat.zero_le _, hjt⟩ ⟨Nat.zero_le _, hjt⟩
    unfold crossingFrom at hv
    rw [dif_pos ⟨j, Nat.zero_le _, hjt⟩] at hv
    exact absurd (hv ▸ hle) (not_le.2 hj)

variable (w) (W : Bool → ι → ι → ι → ι → R)

/-- The matrix of a letter on the labels of the positions, from the top to the bottom. -/
def letterMatrix [DecidableEq ι] (a : Fin (n - 1) × Bool) : Matrix (Fin n → ι) (Fin n → ι) R :=
  Matrix.of fun s t =>
    if ∀ p, p ≠ BraidGroup.left a.1 → p ≠ BraidGroup.right a.1 → t p = s p then
      if a.2 then W a.2 (s (BraidGroup.right a.1)) (s (BraidGroup.left a.1))
        (t (BraidGroup.left a.1)) (t (BraidGroup.right a.1))
      else W a.2 (s (BraidGroup.left a.1)) (s (BraidGroup.right a.1))
        (t (BraidGroup.right a.1)) (t (BraidGroup.left a.1))
    else 0

/-- The matrix of a word: the product of those of its letters, from the top. -/
def wordMatrix [Fintype ι] [DecidableEq ι] : Matrix (Fin n → ι) (Fin n → ι) R :=
  (w.map (letterMatrix W)).prod

variable [Fintype ι] [DecidableEq ι]

/-- The labellings of the edges of a closure are the closed paths of labellings of the levels:
the state sum, weighted by a function of the labels on the edges round the axis, is the weighted
trace of the word matrix. -/
theorem sum_crossings_mul_eq (F : (Fin n → ι) → R) :
    ∑ l : Fin w.length × Bool → ι,
        (∏ c : Fin w.length, W (w.get c).2 (l (c, true)) (l (c, false))
          (l (edgeAt hw (c + 1) (visitPos w (c, false))))
          (l (edgeAt hw (c + 1) (visitPos w (c, true))))) *
        F (fun q => l (edgeAt hw 0 q)) =
      ∑ s, F s * wordMatrix w W s s := by
  classical
  simp only [wordMatrix, prod_map_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc _ = ∑ L : Fin (w.length + 1) → Fin n → ι with L 0 = L (Fin.last _) ∧
        ∀ (c : Fin w.length) (p), ¬ w.Touches c p → L c.succ p = L c.castSucc p,
        F (L 0) * ∏ c : Fin w.length, letterMatrix W (w.get c) (L c.castSucc) (L c.succ) := ?_
    _ = _ := ?_
  · refine Finset.sum_nbij' (fun l k q => l (edgeAt hw k q))
      (fun L v => L v.1.castSucc (visitPos w v)) (fun l _ => ?_) (fun _ _ => mem_univ _)
      (fun l _ => ?_) (fun L hL => ?_) (fun l _ => ?_)
    · simp only [mem_filter, mem_univ, true_and]
      refine ⟨funext fun q => ?_, fun c p hp => ?_⟩
      · simp only [Fin.val_zero, Fin.val_last, edgeAt]
        rw [crossingFrom_of_none hw (k := w.length) fun j hj => absurd j.isLt (not_lt.2 hj)]
      · simp only [Fin.val_succ, Fin.val_castSucc, edgeAt, crossingFrom_succ hw hp]
    · exact funext fun v => congrArg l (edgeAt_visitPos hw v)
    · simp only [mem_filter, mem_univ, true_and] at hL
      have key : ∀ k m : ℕ, k ≤ m → (hm : m < w.length + 1) → ∀ (hk : k < w.length + 1)
          (p),
          (∀ j : Fin w.length, k ≤ j → (j : ℕ) < m → ¬ w.Touches j p) →
          L ⟨m, hm⟩ p = L ⟨k, hk⟩ p := by
        intro k m hkm
        induction m, hkm using Nat.le_induction with
        | base => intros; rfl
        | succ m hkm ih =>
          intro hm hk p h
          rw [show (⟨m + 1, hm⟩ : Fin (w.length + 1)) = (⟨m, by omega⟩ : Fin w.length).succ
            from rfl, hL.2 _ p (h _ hkm (Nat.lt_succ_self m))]
          exact ih (by omega) hk p fun j h₁ h₂ => h j h₁ (by omega)
      refine funext fun k => funext fun p => ?_
      show L (edgeAt hw k p).1.castSucc (visitPos w (edgeAt hw k p)) = _
      rw [visitPos_edgeAt]
      simp only [edgeAt, visitAt, crossingFrom]
      split_ifs with h
      · obtain ⟨h₁, -⟩ := Fin.find_spec h
        exact key k _ h₁ _ k.isLt p fun j e₁ e₂ hj =>
          Fin.find_min h (j := j) e₂ ⟨e₁, hj⟩
      · refine (key 0 _ (Nat.zero_le _) _ (by omega) p fun j _ e₂ hj =>
          Fin.find_min (hw p) (j := j) e₂ hj).trans ?_
        rw [show (⟨0, by omega⟩ : Fin (w.length + 1)) = 0 from rfl, hL.1]
        exact key k w.length (Nat.le_of_lt_succ k.isLt) (Nat.lt_succ_self _) k.isLt p
          fun j e₁ _ hj => h ⟨j, e₁, hj⟩
    · rw [mul_comm]
      refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun c _ => ?_)
      have e₁ : ∀ o, edgeAt hw (c : ℕ) (visitPos w (c, o)) = (c, o) := fun o =>
        edgeAt_visitPos hw (c, o)
      simp only [letterMatrix, Matrix.of_apply, Fin.val_castSucc, Fin.val_succ]
      have hoff : ∀ p : Fin n,
          p ≠ BraidGroup.left (w.get c).1 → p ≠ BraidGroup.right (w.get c).1 →
          l (edgeAt hw ((c : ℕ) + 1) p) = l (edgeAt hw (c : ℕ) p) := fun p h₁ h₂ =>
        congrArg l (congrArg (visitAt w · p) (crossingFrom_succ hw fun h => h.elim h₁ h₂))
      rw [if_pos hoff]
      refine (congrArg₂ (fun x y => W _ x y _ _) (congrArg l (e₁ true).symm)
        (congrArg l (e₁ false).symm)).trans ?_
      simp only [visitPos]
      generalize (w.get c).2 = b
      cases b <;> simp
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [Finset.sum_eq_single (L 0)]
    · by_cases h : L 0 = L (Fin.last _)
      · rw [if_pos (show L 0 = L 0 ∧ L (Fin.last w.length) = L 0 from ⟨rfl, h.symm⟩)]
        split_ifs with h'
        · rfl
        · simp only [h, true_and, not_forall] at h'
          obtain ⟨c, p, hp, hc⟩ := h'
          refine (mul_eq_zero_of_right _ (Finset.prod_eq_zero (mem_univ c)
            (if_neg fun e => hc ?_))).symm
          exact e p (fun h₁ => hp (.inl h₁)) fun h₁ => hp (.inr h₁)
      · rw [if_neg fun e => h e.1,
          if_neg (show ¬(L 0 = L 0 ∧ L (Fin.last w.length) = L 0) from fun e => h e.2.symm),
          mul_zero]
    all_goals simp +contextual [eq_comm]

/-- The weights that put `κ` on the edges round the axis. -/
def axisWeight (κ : ι → R) (v : Fin w.length × Bool) : ι → R :=
  open Classical in if IsFirst w v.1 (visitPos w v) then κ else 1

/-- The turning of the edges in the standard closed-up diagram: each edge round the axis turns
once against the letters, the others not at all. -/
def axisTurning (v : Fin w.length × Bool) : ℤ :=
  open Classical in if IsFirst w v.1 (visitPos w v) then -1 else 0

omit [Fintype ι] [DecidableEq ι] in
/-- The weights on the edges round the axis, multiplied over a set of positions. -/
theorem prod_axisWeight (κ : ι → R) (l : Fin w.length × Bool → ι) (A : Finset (Fin n)) :
    ∏ v, (if visitPos w v ∈ A then axisWeight w κ v (l v) else 1) =
      ∏ q ∈ A, κ (l (edgeAt hw 0 q)) := by
  classical
  rw [← Finset.prod_filter, ← Finset.prod_filter_mul_prod_filter_not _
    (fun v => IsFirst w v.1 (visitPos w v))]
  rw [Finset.prod_eq_one (s := Finset.filter (fun v => ¬ IsFirst w v.1 (visitPos w v)) _)
    (f := _)
    (fun v hv => by
    rw [axisWeight, if_neg (mem_filter.1 hv).2]; rfl), mul_one]
  refine Finset.prod_nbij' (visitPos w) (edgeAt hw 0) ?_ ?_ ?_ ?_ ?_
  · simp +contextual
  · intro q hq
    simp [hq, visitPos_edgeAt, isFirst_iff hw]
  · intro v hv
    exact (isFirst_iff hw v).1 (mem_filter.1 hv).2
  · exact fun q _ => visitPos_edgeAt hw 0 q
  · intro v hv
    simp [axisWeight, (mem_filter.1 hv).2, (isFirst_iff hw v).1 (mem_filter.1 hv).2]

include hw in
omit [Fintype ι] [DecidableEq ι] in
/-- A state weight of a closure in terms of the levels. -/
theorem stateWeight_closureDiagram (μ : Fin w.length × Bool → ι → R)
    (l : Fin w.length × Bool → ι) :
    w.closureDiagram.stateWeight W μ l =
      (∏ c : Fin w.length, W (w.get c).2 (l (c, true)) (l (c, false))
        (l (edgeAt hw (c + 1) (visitPos w (c, false))))
        (l (edgeAt hw (c + 1) (visitPos w (c, true))))) * ∏ v, μ v (l v) :=
  congrArg₂ (· * ·) (Finset.prod_congr rfl fun c _ => congrArg₂ (W _ (l _) (l _))
    (congrArg l (edgeAt_succ hw (c, true)).symm)
    (congrArg l (edgeAt_succ hw (c, false)).symm)) rfl

include hw in
/-- The state sum of a closed braid is the weighted trace of the word matrix. -/
theorem stateWeightSum_closureDiagram (κ : ι → R) :
    w.closureDiagram.stateWeightSum W (axisWeight w κ) =
      ∑ s : Fin n → ι, (∏ q, κ (s q)) * wordMatrix w W s s := by
  rw [← sum_crossings_mul_eq w hw W fun s => ∏ q, κ (s q)]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine (stateWeight_closureDiagram w hw W _ l).trans (congrArg₂ (· * ·) rfl ?_)
  have h := prod_axisWeight w hw κ l univ
  simp only [mem_univ, if_true] at h
  exact h

/-- The cut state sum is the same trace with the label of the cut position fixed. -/
theorem cutWeightSum_closureDiagram (κ : ι → R) (q₀ : Fin n) (a : ι) :
    w.closureDiagram.cutWeightSum W (axisWeight w κ) (edgeAt hw 0 q₀) a =
      ∑ s : Fin n → ι with s q₀ = a,
        (∏ q ∈ univ.erase q₀, κ (s q)) * wordMatrix w W s s := by
  classical
  have h := sum_crossings_mul_eq w hw W
    fun s => if s q₀ = a then ∏ q ∈ univ.erase q₀, κ (s q) else 0
  simp only [ite_mul, zero_mul, mul_ite, mul_zero] at h
  unfold LinkDiagram.cutWeightSum
  rw [Finset.sum_filter, Finset.sum_filter, ← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l (edgeAt hw 0 q₀) = a
  · rw [if_pos hl, if_pos hl]
    refine (stateWeight_closureDiagram w hw W _ l).trans (congrArg₂ (· * ·) rfl ?_)
    rw [← prod_axisWeight w hw κ l]
    refine Finset.prod_congr rfl fun v _ => ?_
    rcases eq_or_ne v (edgeAt hw 0 q₀) with rfl | hv
    · refine (congrFun (Function.update_self _ _ _) _).trans ?_
      rw [visitPos_edgeAt, if_neg (Finset.notMem_erase _ _)]
      rfl
    · refine (congrFun (Function.update_of_ne hv _ _) _).trans ?_
      by_cases hq : visitPos w v = q₀
      · rw [if_neg (by simp [hq])]
        simp only [axisWeight]
        rw [if_neg fun hf => hv (by rw [← (isFirst_iff hw v).1 hf, hq])]
        rfl
      · rw [if_pos (by simp [hq])]
  · rw [if_neg hl, if_neg hl]

/-- Transposed, a word acts by the transposed letters from the bottom. -/
theorem transpose_wordMatrix :
    (wordMatrix w W).transpose = (w.reverse.map fun a => (letterMatrix W a).transpose).prod := by
  rw [wordMatrix, Matrix.transpose_list_prod, List.map_reverse, List.map_map]
  rfl

end Canon.MelvinMorton
