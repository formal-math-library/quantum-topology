import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.MarkingOfLists
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The successor of a mark

The edges and the marks of a marked diagram, each edge standing for its two ends, are permuted by
going on to the next one along the strands. The cycles are then the edges and the free circles,
and the variables at the slots and the arcs of the marking are read off from this permutation.
Conversely such a permutation, one cycle for each edge and each free circle, gives a marking.

## Main definitions

* `Marking.next`: the successor.

## Main results

* `Marking.coe_arcs`: the arcs, one from each mark on and one from each boundary point at which
  an edge leaves;
* `Marking.itemHead_next_source`, `Marking.itemTail_next_symm_target`: the variables at the slots;
* `Marking.exists_marking_of_next`: a marking with a given successor.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky.Marking

open MvPolynomial Equiv

/-- The pairs of neighbours in a row made of a list, single entries and a list, both lists
having at most one entry. -/
lemma zip_tail_blocks {α : Type*} (b : List α) (hb : b.length ≤ 1) :
    ∀ {m : ℕ} (P : Fin m → α) (a : List α), a.length ≤ 1 →
      (a ++ List.ofFn P ++ b).tail.zip (a ++ List.ofFn P ++ b) =
        (List.ofFn fun i : Fin (m + 1) => (Fin.lastCases b (fun j => [P j]) i : List α).flatMap
          fun p => (Fin.cases a (fun j => [P j]) i : List α).map (Prod.mk p)).flatten := by
  intro m
  induction m with
  | zero =>
    intro P a ha
    have h0 : (Fin.lastCases b (fun j => [P j]) (0 : Fin 1) : List α) = b := Fin.lastCases_last
    match a, b, ha, hb, h0 with
    | [], [], _, _, h0 => simp
    | [], [q], _, _, h0 => simp
    | [p], [], _, _, h0 => simp [h0]
    | [p], [q], _, _, h0 => simp [h0]
  | succ m ih =>
    intro P a ha
    have h := ih (fun j => P j.succ) [P 0] (by simp)
    rw [List.ofFn_succ (f := fun i : Fin (m + 2) => _), List.flatten_cons]
    have h₀ : (Fin.lastCases b (fun j => [P j]) (0 : Fin (m + 2)) : List α) = [P 0] := by
      rw [show (0 : Fin (m + 2)) = Fin.castSucc 0 from rfl, Fin.lastCases_castSucc]
    have hstep : ∀ i : Fin (m + 1), (Fin.lastCases b (fun j => [P j]) i.succ : List α) =
        Fin.lastCases b (fun j => [P j.succ]) i := fun i => by
      induction i using Fin.lastCases with
      | last => simp
      | cast i =>
        rw [Fin.succ_castSucc, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
    have hstep' : ∀ i : Fin (m + 1), (Fin.cases a (fun j => [P j]) i.succ : List α) =
        Fin.cases [P 0] (fun j => [P j.succ]) i := fun i => by
      induction i using Fin.cases with
      | zero => rfl
      | succ i => rfl
    simp only [hstep, hstep', h₀, Fin.cases_zero, ← h]
    match a, ha with
    | [], _ => simp [List.ofFn_succ]
    | [p], _ => simp [List.ofFn_succ]

/-- Lists joined up, as multisets. -/
lemma coe_flatten {α : Type*} :
    ∀ L : List (List α), ((L.flatten : List α) : Multiset α) = (L.map (↑)).sum
  | [] => rfl
  | l :: L => by
    rw [List.flatten_cons, ← Multiset.coe_add, coe_flatten L, List.map_cons, List.sum_cons]

variable {b : ℕ} {D : VirtualTangleDiagram b} (μ : Marking D)

/-- The edges, each standing for both its ends, and the marks. -/
abbrev Item : Type :=
  DiagramEdge D ⊕ μ.InternalMark

/-- The items by their positions along the edges, whose ends are in position `0`, and round the
free circles. -/
def stationEquiv :
    μ.Item ≃ (Σ x, Fin (μ.edgeMarks x + 1)) ⊕ Σ f, Fin (μ.circleMarks f) where
  toFun := Sum.elim (fun x => .inl ⟨x, 0⟩) (Sum.map (fun p => ⟨p.1, p.2.succ⟩) id)
  invFun := Sum.elim (fun p => Fin.cases (.inl p.1) (fun k => .inr (.inl ⟨p.1, k⟩)) p.2)
    fun p => .inr (.inr p)
  left_inv := by rintro (x | p | p) <;> rfl
  right_inv := by
    rintro (⟨x, i⟩ | p)
    · induction i using Fin.cases <;> rfl
    · rfl

/-- Go on to the next mark, or to the end of the edge, and round each free circle. -/
def next : Perm μ.Item :=
  μ.stationEquiv.symm.permCongr
    ((sigmaCongrRight fun x => finRotate (μ.edgeMarks x + 1)).sumCongr
      (sigmaCongrRight fun f => finRotate (μ.circleMarks f)))

lemma next_station (z : (Σ x, Fin (μ.edgeMarks x + 1)) ⊕ Σ f, Fin (μ.circleMarks f)) :
    μ.next (μ.stationEquiv.symm z) = μ.stationEquiv.symm
      (Sum.map (fun p => ⟨p.1, finRotate _ p.2⟩) (fun p => ⟨p.1, finRotate _ p.2⟩) z) := by
  rw [next, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rcases z with z | z <;> rfl

/-- The successor of a mark on a free circle other than the last. -/
lemma next_circle {f : Fin D.numFreeCircles} {j : ℕ} (hj : j + 1 < μ.circleMarks f) :
    μ.next (.inr (.inr ⟨f, ⟨j, by omega⟩⟩)) = .inr (.inr ⟨f, ⟨j + 1, hj⟩⟩) := by
  refine (μ.next_station (.inr ⟨f, ⟨j, by omega⟩⟩)).trans ?_
  have key : ∀ {n : ℕ} (a b : Fin n), b.val = a.val + 1 → finRotate n a = b := by
    rintro (_ | n) a b hab
    · exact a.elim0
    · apply Fin.ext
      simp [finRotate_apply, Fin.val_add, hab, Nat.mod_eq_of_lt (hab ▸ b.isLt)]
  show μ.stationEquiv.symm (.inr ⟨f, finRotate _ _⟩) = _
  rw [key ⟨j, _⟩ ⟨j + 1, hj⟩ rfl]
  rfl

/-- The edge or free circle of an item. -/
def itemLine : μ.Item → DiagramEdge D ⊕ Fin D.numFreeCircles :=
  Sum.elim .inl (Sum.map Sigma.fst Sigma.fst)

lemma itemLine_next (z : μ.Item) : μ.itemLine (μ.next z) = μ.itemLine z := by
  obtain ⟨z, rfl⟩ := μ.stationEquiv.symm.surjective z
  rw [next_station]
  rcases z with ⟨x, i⟩ | ⟨f, i⟩
  · have h : ∀ j : Fin (μ.edgeMarks x + 1),
        μ.itemLine (μ.stationEquiv.symm (.inl ⟨x, j⟩)) = .inl x := fun j => by
      induction j using Fin.cases <;> rfl
    exact (h _).trans (h i).symm
  · rfl

/-- An edge and its marks are one cycle. -/
lemma sameCycle_of_itemLine_eq_inl {z : μ.Item} {x : DiagramEdge D}
    (h : μ.itemLine z = .inl x) : μ.next.SameCycle (.inl x) z := by
  have key : ∀ i : Fin (μ.edgeMarks x + 1),
      μ.next.SameCycle (.inl x) (μ.stationEquiv.symm (.inl ⟨x, i⟩)) := fun i => by
    induction i using Fin.induction with
    | zero => exact .refl _ _
    | succ i ih =>
      have hs : μ.next (μ.stationEquiv.symm (.inl ⟨x, i.castSucc⟩)) =
          μ.stationEquiv.symm (.inl ⟨x, i.succ⟩) := by
        rw [next_station]
        simp [finRotate_apply, Fin.coeSucc_eq_succ]
      exact hs ▸ Equiv.Perm.sameCycle_apply_right.2 ih
  rcases z with y | ⟨y, i⟩ | p
  · obtain rfl : y = x := Sum.inl_injective h
    exact .refl _ _
  · obtain rfl : y = x := Sum.inl_injective h
    exact key i.succ
  · exact absurd h (by simp [itemLine])

/-- The variable at which an arc can end. -/
def itemHead : μ.Item → List μ.Ring :=
  Sum.elim (fun x => μ.endPoint (D.edge x.1)) fun m => [X m]

/-- The variable at which an arc can start. -/
def itemTail : μ.Item → List μ.Ring :=
  Sum.elim (fun x => μ.endPoint x.1) fun m => [X m]

/-- The arc from an item to the next, if it lies between two points. -/
def itemArcs (z : μ.Item) : List (μ.Ring × μ.Ring) :=
  (μ.itemHead (μ.next z)).flatMap fun p => (μ.itemTail z).map (Prod.mk p)

lemma length_endPoint_le (z : (Fin D.numCrossings × Fin 4) ⊕ Fin b) :
    (μ.endPoint z).length ≤ 1 := by
  rcases z with z | z <;> simp [endPoint]

lemma itemTail_station (x : DiagramEdge D) (i : Fin (μ.edgeMarks x + 1)) :
    μ.itemTail (μ.stationEquiv.symm (.inl ⟨x, i⟩)) =
      Fin.cases (μ.endPoint x.1) (fun j => [X (.inl ⟨x, j⟩)]) i := by
  induction i using Fin.cases <;> rfl

lemma itemHead_next_station (x : DiagramEdge D) (i : Fin (μ.edgeMarks x + 1)) :
    μ.itemHead (μ.next (μ.stationEquiv.symm (.inl ⟨x, i⟩))) =
      Fin.lastCases (μ.endPoint (D.edge x.1)) (fun j => [X (.inl ⟨x, j⟩)]) i := by
  rw [next_station]
  induction i using Fin.lastCases with
  | last =>
    simp [Fin.lastCases_last]
    rfl
  | cast i =>
    simp [Fin.lastCases_castSucc, finRotate_apply, Fin.coeSucc_eq_succ]
    rfl

lemma edgeArcs_eq_flatten (x : DiagramEdge D) : μ.edgeArcs x =
    (List.ofFn fun i => μ.itemArcs (μ.stationEquiv.symm (.inl ⟨x, i⟩))).flatten := by
  rw [edgeArcs, edgePoints, zip_tail_blocks _ (μ.length_endPoint_le _) _ _ (μ.length_endPoint_le _)]
  congr 1
  exact congrArg List.ofFn
    (funext fun i => by rw [itemArcs, itemTail_station, itemHead_next_station])

lemma circleArcs_eq_flatten (f : Fin D.numFreeCircles) : μ.circleArcs f =
    (List.ofFn fun i => μ.itemArcs (μ.stationEquiv.symm (.inr ⟨f, i⟩))).flatten := by
  have h : ∀ i, μ.itemArcs (μ.stationEquiv.symm (.inr ⟨f, i⟩)) =
      [((X (.inr ⟨f, finRotate _ i⟩) : μ.Ring), (X (.inr ⟨f, i⟩) : μ.Ring))] := fun i => by
    rw [itemArcs, next_station]
    rfl
  simp only [h]
  rw [show (fun i : Fin (μ.circleMarks f) => [((X (.inr ⟨f, finRotate _ i⟩) : μ.Ring),
    (X (.inr ⟨f, i⟩) : μ.Ring))]) = (fun p => [p]) ∘ fun i : Fin (μ.circleMarks f) =>
    ((X (.inr ⟨f, finRotate _ i⟩) : μ.Ring), (X (.inr ⟨f, i⟩) : μ.Ring)) from rfl,
    ← List.map_ofFn, ← List.flatMap_def, List.flatMap_singleton']
  refine List.ext_getElem (by simp [circleArcs, circlePoints]) fun i h₁ h₂ => ?_
  have hi : i < μ.circleMarks f := by simpa using h₂
  obtain ⟨m, hm⟩ : ∃ m, μ.circleMarks f = m + 1 := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
  simp only [circleArcs, circlePoints, List.getElem_zip, List.getElem_rotate, List.getElem_ofFn,
    List.length_ofFn, Prod.mk.injEq, and_true]
  congr 4
  have key : ∀ {k : ℕ} (j : Fin k), ((finRotate k j : Fin k) : ℕ) = (j.val + 1) % k := by
    rintro (_ | k) j
    · exact j.elim0
    · simp [finRotate_apply, Fin.val_add]
  exact (key ⟨i, hi⟩).symm

/-- The arcs are the arcs from the items, in some order. -/
lemma coe_arcs :
    ((μ.arcs : List (μ.Ring × μ.Ring)) : Multiset (μ.Ring × μ.Ring)) =
      ∑ z, ((μ.itemArcs z : List (μ.Ring × μ.Ring)) : Multiset (μ.Ring × μ.Ring)) := by
  classical
  rw [← μ.stationEquiv.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma,
    arcs, ← Multiset.coe_add, List.flatMap_def, List.flatMap_def, coe_flatten, coe_flatten,
    List.map_map, List.map_map, ← List.sum_toFinset _ nodup_edgeList,
    ← List.sum_toFinset _ (List.nodup_finRange _)]
  rw [show (edgeList D).toFinset = Finset.univ from
    Finset.eq_univ_of_forall fun x => List.mem_toFinset.2 (mem_edgeList x),
    show (List.finRange D.numFreeCircles).toFinset = Finset.univ from
    Finset.eq_univ_of_forall fun x => List.mem_toFinset.2 (List.mem_finRange x)]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ => ?_
  · rw [Function.comp_apply, edgeArcs_eq_flatten, coe_flatten, List.map_ofFn, List.sum_ofFn]
    rfl
  · rw [Function.comp_apply, circleArcs_eq_flatten, coe_flatten, List.map_ofFn, List.sum_ofFn]
    rfl

/-- The point after the slot at which an edge leaves. -/
lemma itemHead_next_inl {x : DiagramEdge D} {y : Fin D.numCrossings × Fin 4}
    (hy : x.1 = .inl y) :
    μ.itemHead (μ.next (.inl x)) = [(μ.edgePoints x).head (μ.edgePoints_ne_nil x)] := by
  rw [show (.inl x : μ.Item) = μ.stationEquiv.symm (.inl ⟨x, 0⟩) from rfl, itemHead_next_station]
  rcases Nat.eq_zero_or_pos (μ.edgeMarks x) with hm | hm
  · obtain ⟨i, hi⟩ : ∃ i, D.edge x.1 = .inr i := by
      rcases hz : D.edge x.1 with z | i
      · exact absurd hm (μ.edgeMarks_pos x y z hy hz).ne'
      · exact ⟨i, rfl⟩
    rw [show (0 : Fin (μ.edgeMarks x + 1)) = Fin.last _ from Fin.ext (by simp [hm]),
      Fin.lastCases_last]
    simp [edgePoints, endPoint, hy, List.ofFn_eq_nil_iff.2 hm, hy ▸ hi]
  · rw [show (0 : Fin (μ.edgeMarks x + 1)) = Fin.castSucc ⟨0, by omega⟩ from rfl,
      Fin.lastCases_castSucc]
    simp [edgePoints, endPoint, hy, List.ofFn_eq_nil_iff, hm.ne', List.head_ofFn]

/-- The point before the slot at which an edge arrives. -/
lemma itemTail_next_symm_inl {x : DiagramEdge D} {y : Fin D.numCrossings × Fin 4}
    (hy : D.edge x.1 = .inl y) :
    μ.itemTail (μ.next.symm (.inl x)) = [(μ.edgePoints x).getLast (μ.edgePoints_ne_nil x)] := by
  have hprev : μ.next.symm (.inl x) = μ.stationEquiv.symm (.inl ⟨x, Fin.last _⟩) := by
    rw [Equiv.symm_apply_eq, next_station]
    simp
    rfl
  rw [hprev, itemTail_station]
  rcases Nat.eq_zero_or_pos (μ.edgeMarks x) with hm | hm
  · obtain ⟨i, hi⟩ : ∃ i, x.1 = .inr i := by
      rcases hz : x.1 with z | i
      · exact absurd hm (μ.edgeMarks_pos x z y hz hy).ne'
      · exact ⟨i, rfl⟩
    rw [show Fin.last (μ.edgeMarks x) = 0 from Fin.ext (by simp [hm]), Fin.cases_zero]
    simp [edgePoints, endPoint, List.ofFn_eq_nil_iff.2 hm, hi,
      show D.edge (.inr i) = .inl y from hi ▸ hy]
  · rw [show Fin.last (μ.edgeMarks x) = Fin.succ ⟨μ.edgeMarks x - 1, by omega⟩ from
      Fin.ext (by simp; omega), Fin.cases_succ]
    simp [edgePoints, endPoint, hy, List.ofFn_eq_nil_iff, hm.ne', List.getLast_ofFn]

/-- Where an edge leaves a slot, the point after it is the variable at the slot. -/
lemma itemHead_next_source (y : Fin D.numCrossings × Fin 4) (h : isSource D (.inl y) = true) :
    μ.itemHead (μ.next (.inl ⟨.inl y, h⟩)) = [μ.slotVariable y] := by
  rw [μ.itemHead_next_inl rfl, slotVariable, dif_pos h]

/-- Where an edge arrives at a slot, the point before it is the variable at the slot. -/
lemma itemTail_next_symm_target (y : Fin D.numCrossings × Fin 4)
    (h : isSource D (.inl y) = false) :
    μ.itemTail (μ.next.symm (.inl ⟨D.edge (.inl y), by rw [isSource_edge, h]; rfl⟩)) =
      [μ.slotVariable y] := by
  rw [μ.itemTail_next_symm_inl (D.edge_edge _), slotVariable, dif_neg (by simp [h])]

/-- A permutation of the edges and of names, each edge in a cycle of its own and one further
cycle for each free circle, is the successor of a marking, which has the given name of each
free circle as the first mark on it. -/
theorem exists_marking_of_next {K : Type} [Fintype K] (π : Perm (DiagramEdge D ⊕ K))
    (hpos : ∀ (x : DiagramEdge D) (y z : Fin D.numCrossings × Fin 4),
      x.1 = Sum.inl y → D.edge x.1 = Sum.inl z → π (.inl x) ≠ .inl x)
    (hedge : ∀ x x', π.SameCycle (.inl x) (.inl x') → x = x')
    (rep : Fin D.numFreeCircles → K)
    (hrep : ∀ f x, ¬ π.SameCycle (.inr (rep f)) (.inl x))
    (hrep' : ∀ f f', π.SameCycle (.inr (rep f)) (.inr (rep f')) → f = f')
    (hcover : ∀ k, (∃ x, π.SameCycle (.inl x) (.inr k)) ∨
      ∃ f, π.SameCycle (.inr (rep f)) (.inr k)) :
    ∃ (μ : Marking D) (e : K ≃ μ.InternalMark),
      (∀ z, μ.next (Sum.map id e z) = Sum.map id e (π z)) ∧ (∀ f, 0 < μ.circleMarks f) ∧
        ∀ f, ∃ i, e (rep f) = .inr ⟨f, i⟩ := by
  classical
  let line : DiagramEdge D ⊕ Fin D.numFreeCircles → DiagramEdge D ⊕ K := Sum.map id rep
  let p : DiagramEdge D ⊕ Fin D.numFreeCircles → ℕ := fun l =>
    Function.minimalPeriod π (line l)
  have hp : ∀ l, 0 < p l := fun l => by
    refine Function.IsPeriodicPt.minimalPeriod_pos (n := orderOf π) (orderOf_pos π) ?_
    show (⇑π)^[orderOf π] (line l) = line l
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
    rfl
  let μ : Marking D := ⟨fun x => p (.inl x) - 1, fun f => p (.inr f), fun x y z hy hz => by
    have h1 : p (.inl x) ≠ 1 := fun h =>
      hpos x y z hy hz (Function.minimalPeriod_eq_one_iff_isFixedPt.1 h)
    have := hp (.inl x)
    omega⟩
  have hx : ∀ x, μ.edgeMarks x + 1 = p (.inl x) := fun x => Nat.sub_add_cancel (hp _)
  -- the position along its line of each item
  let pos : ((Σ x, Fin (μ.edgeMarks x + 1)) ⊕ Σ f, Fin (μ.circleMarks f)) →
      DiagramEdge D ⊕ K :=
    Sum.elim (fun q => (⇑π)^[q.2.val] (.inl q.1)) fun q => (⇑π)^[q.2.val] (.inr (rep q.1))
  have hsame : ∀ (z : DiagramEdge D ⊕ K) (i : ℕ), π.SameCycle z ((⇑π)^[i] z) :=
    fun z i => ⟨i, by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
  have hinj : Function.Injective pos := by
    rintro (⟨x, i⟩ | ⟨f, i⟩) (⟨x', i'⟩ | ⟨f', i'⟩) h <;>
      simp only [pos, Sum.elim_inl, Sum.elim_inr] at h
    · obtain rfl := hedge x x' (((h ▸ hsame (.inl x) i) : π.SameCycle _ _).trans (hsame _ i').symm)
      rw [Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (f := ⇑π) (x := Sum.inl x)
        (show i.val < p (.inl x) by have := hx x; omega)
        (show i'.val < p (.inl x) by have := hx x; omega) h)]
    · exact absurd ((((h ▸ hsame (.inl x) i) : π.SameCycle _ _).trans (hsame _ i').symm).symm)
        (hrep f' x)
    · exact absurd (((h ▸ hsame (.inr (rep f)) i) : π.SameCycle _ _).trans (hsame _ i').symm)
        (hrep f x')
    · obtain rfl := hrep' f f'
        (((h ▸ hsame (.inr (rep f)) i) : π.SameCycle _ _).trans (hsame _ i').symm)
      rw [Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (f := ⇑π)
        (x := Sum.inr (rep f)) i.2 i'.2 h)]
  have hsurj : Function.Surjective pos := by
    intro z
    obtain ⟨l, hl⟩ : ∃ l, π.SameCycle (line l) z := by
      rcases z with x | k
      · exact ⟨.inl x, .refl _ _⟩
      · rcases hcover k with ⟨x, h⟩ | ⟨f, h⟩
        exacts [⟨.inl x, h⟩, ⟨.inr f, h⟩]
    obtain ⟨n, rfl⟩ := hl.exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow, ← Function.iterate_mod_minimalPeriod_eq]
    have hlt := Nat.mod_lt n (hp l)
    rcases l with x | f
    · exact ⟨.inl ⟨x, ⟨_, (hx x).symm ▸ hlt⟩⟩, rfl⟩
    · exact ⟨.inr ⟨f, ⟨_, hlt⟩⟩, rfl⟩
  let ψ : μ.Item ≃ DiagramEdge D ⊕ K :=
    μ.stationEquiv.trans (Equiv.ofBijective pos ⟨hinj, hsurj⟩)
  have hψl : ∀ x, ψ (.inl x) = .inl x := fun x => rfl
  have hψr : ∀ m, ∃ k, ψ (.inr m) = .inr k := by
    intro m
    cases h : ψ (.inr m) with
    | inr k => exact ⟨k, rfl⟩
    | inl x => exact absurd (ψ.injective (h.trans (hψl x).symm)) Sum.inr_ne_inl
  choose g hg using hψr
  have hg' : Function.Bijective g := by
    refine ⟨fun m m' h => Sum.inr_injective (ψ.injective (by rw [hg, hg, h])), fun k => ?_⟩
    obtain ⟨z, hz⟩ := ψ.surjective (.inr k)
    rcases z with x | m
    · exact absurd ((hψl x).symm.trans hz) Sum.inl_ne_inr
    · exact ⟨m, Sum.inr_injective ((hg m).symm.trans hz)⟩
  let e := (Equiv.ofBijective g hg').symm
  refine ⟨μ, e, fun z => ?_, fun f => hp (.inr f), fun f => ⟨⟨0, hp (.inr f)⟩, ?_⟩⟩
  swap
  · rw [Equiv.symm_apply_eq]
    exact Sum.inr_injective ((show ψ (.inr (.inr ⟨f, ⟨0, hp (.inr f)⟩⟩)) = .inr (rep f) from
      rfl).symm.trans (hg _))
  have he : ∀ z, ψ (Sum.map id e z) = z := by
    rintro (x | k)
    · exact hψl x
    · exact (hg _).trans (congrArg Sum.inr ((Equiv.ofBijective g hg').apply_symm_apply k))
  refine ψ.injective ?_
  rw [he]
  have hstep : ∀ q, pos (Sum.map (fun q => ⟨q.1, finRotate _ q.2⟩)
      (fun q => ⟨q.1, finRotate _ q.2⟩) q) = π (pos q) := by
    have key : ∀ (z : DiagramEdge D ⊕ K) (m : ℕ), Function.minimalPeriod π z = m →
        ∀ i : Fin m, (⇑π)^[(finRotate m i).val] z = π ((⇑π)^[i.val] z) := by
      intro z m hm i
      have hv : (finRotate m i).val = (i.val + 1) % m := by
        cases m with
        | zero => exact i.elim0
        | succ m => simp [finRotate_apply, Fin.val_add]
      subst hm
      rw [hv, ← Function.iterate_succ_apply' (⇑π), Function.iterate_mod_minimalPeriod_eq]
    rintro (⟨x, i⟩ | ⟨f, i⟩)
    · exact key _ _ (hx x).symm i
    · exact key _ _ rfl i
  obtain ⟨q, hq⟩ := μ.stationEquiv.symm.surjective (Sum.map id e z)
  rw [← hq, next_station]
  show pos (μ.stationEquiv (μ.stationEquiv.symm _)) = π z
  rw [Equiv.apply_symm_apply, hstep]
  congr 1
  have := he z
  rw [← hq] at this
  show pos q = z
  exact (congrArg (Equiv.ofBijective pos ⟨hinj, hsurj⟩)
    (μ.stationEquiv.apply_symm_apply q)).symm.trans this

end Canon.LinkHomology.KhovanovRozansky.Marking
