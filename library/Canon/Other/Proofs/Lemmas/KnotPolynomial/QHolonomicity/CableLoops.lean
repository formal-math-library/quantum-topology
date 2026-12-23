import Canon.Other.Proofs.KnotPolynomial.KauffmanBracket
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.ComponentVisits
import Canon.Other.Proofs.Lemmas.Knot.GridCable.Basic
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.CableModel
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.Close
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The loops of the cable model are the circles of the cable

The port and the start of a parallel have two neighbours each, so they can be passed over. What
remains are the circles of the state of the cable and, for each parallel that crosses nothing,
one loop, which the cable counts as a free circle.
-/

noncomputable section

namespace Canon

namespace QHolonomicity

open LinkDiagram

variable {D : LinkDiagram} {j : D.Component → ℕ}

theorem Parallel.iterate_fst (n : ℕ) (q : Parallel D j) :
    (Parallel.next^[n] q).1 = D.nextVisit^[n] q.1 :=
  (Function.Semiconj.iterate_right (f := Sigma.fst) (gb := D.nextVisit)
    (fun _ : Parallel D j => rfl) n).eq q

theorem Parallel.iterate_snd (n : ℕ) (q : Parallel D j) :
    ((Parallel.next^[n] q).2 : ℕ) = q.2 := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih]; rfl

/-- Some visit at or after the visit of a parallel crosses something. -/
abbrev ReachesCrossing (q : Parallel D j) : Prop :=
  ∃ n, 0 < D.crossedCopies j (D.nextVisit^[n] q.1)

open Classical in
/-- The parallel followed to the first visit, from its own on, that crosses something. -/
def firstAfter (q : Parallel D j) : Parallel D j :=
  if h : ReachesCrossing q then Parallel.next^[Nat.find h] q else q

theorem crossed_firstAfter {q : Parallel D j} (h : ReachesCrossing q) :
    0 < D.crossedCopies j (firstAfter q).1 := by
  classical
  rw [firstAfter, dif_pos h, Parallel.iterate_fst]
  exact Nat.find_spec h

theorem firstAfter_of_pos {q : Parallel D j} (h : 0 < D.crossedCopies j q.1) :
    firstAfter q = q := by
  classical
  rw [firstAfter, dif_pos ⟨0, h⟩, (Nat.find_eq_zero _).2 h]
  rfl

theorem reachesCrossing_next_iff {q : Parallel D j} (h : D.crossedCopies j q.1 = 0) :
    ReachesCrossing q.next ↔ ReachesCrossing q := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, by rwa [Function.iterate_succ_apply]⟩
  · rintro ⟨_ | n, hn⟩
    · rw [Function.iterate_zero_apply] at hn; omega
    · exact ⟨n, by rwa [Function.iterate_succ_apply] at hn⟩

theorem firstAfter_next {q : Parallel D j} (h : D.crossedCopies j q.1 = 0)
    (hq : ReachesCrossing q) : firstAfter q.next = firstAfter q := by
  classical
  have hq' := (reachesCrossing_next_iff h).2 hq
  have : Nat.find hq = Nat.find hq' + 1 := by
    rw [Nat.find_eq_iff]
    refine ⟨by rw [Function.iterate_succ_apply]; exact Nat.find_spec hq', fun k hk => ?_⟩
    obtain _ | k := k
    · simp [h]
    · rw [Function.iterate_succ_apply]
      exact Nat.find_min hq' (Nat.lt_of_succ_lt_succ hk)
  rw [firstAfter, firstAfter, dif_pos hq, dif_pos hq', this, Function.iterate_succ_apply]

theorem reachesCrossing_next_of_pos {q : Parallel D j} (h : 0 < D.crossedCopies j q.1) :
    ReachesCrossing q.next :=
  ⟨returnTime D.nextVisit (fun v => 0 < D.crossedCopies j v) q.1, by
    have := (returnTime_spec D.nextVisit (fun v => 0 < D.crossedCopies j v) h).1
    rwa [Function.iterate_succ_apply] at this⟩

/-- Where a parallel leaves a grid it is carried to the next visit that crosses something. -/
theorem firstAfter_next_of_pos {q : Parallel D j} (h : 0 < D.crossedCopies j q.1) :
    (firstAfter q.next).1 = (D.nextCrossed j ⟨q.1, h⟩).1 ∧
      ((firstAfter q.next).2 : ℕ) = q.2 := by
  classical
  have hq := reachesCrossing_next_of_pos h
  have hspec := returnTime_spec D.nextVisit (fun v => 0 < D.crossedCopies j v) h
  have : Nat.find hq = returnTime D.nextVisit (fun v => 0 < D.crossedCopies j v) q.1 := by
    rw [Nat.find_eq_iff]
    exact ⟨by simpa [Function.iterate_succ_apply, Parallel.next] using hspec.1,
      fun k hk => by simpa [Function.iterate_succ_apply, Parallel.next] using hspec.2 k hk⟩
  refine ⟨?_, ?_⟩
  · rw [firstAfter, dif_pos hq, Parallel.iterate_fst, this]
    exact (Function.iterate_succ_apply D.nextVisit _ q.1).symm
  · rw [firstAfter, dif_pos hq, Parallel.iterate_snd]
    rfl

/-- Where a parallel enters a grid. -/
def entryPoint (q : Parallel D j) (h : 0 < D.crossedCopies j q.1) : D.CableVisit j × Bool :=
  (⟨q.1, q.2, ⟨0, h⟩⟩, false)

theorem entryPoint_congr {q r : Parallel D j} (e : q = r) (h : 0 < D.crossedCopies j q.1) :
    entryPoint q h = entryPoint r (e ▸ h) := by
  subst e
  rfl

variable (D j)

theorem slotPoint_edge_symm (a : D.CableVisit j) :
    (D.cable j).edge ((slotPoint D j).symm (a, true)) =
      (slotPoint D j).symm (D.cableSuccessor j a, false) := by
  let pos : Fin (D.cable j).numCrossings → Bool :=
    fun x => D.isPositive ((D.cableNumbering j).symm x).1
  let E := (D.cableNumbering j).prodCongr (Equiv.refl Bool)
  have hs : ∀ (b : D.CableVisit j) (o : Bool), (slotPoint D j).symm (b, o) =
      (slotEquiv pos).symm (E ((D.cableVisitEquiv j).symm b), o) := fun _ _ => rfl
  rw [hs, hs]
  change (slotEquiv pos).symm (endSwap _ (slotEquiv pos ((slotEquiv pos).symm _))) = _
  rw [Equiv.apply_symm_apply]
  change (slotEquiv pos).symm (E ((D.cableVisitEquiv j).symm (D.cableSuccessor j
    (D.cableVisitEquiv j (E.symm (E ((D.cableVisitEquiv j).symm a)))))), false) = _
  rw [E.symm_apply_apply, Equiv.apply_symm_apply]

variable (B : Finset (Fin (D.cable j).numCrossings))

/-- Points on one loop of the model. -/
def modelSetoid : Setoid (ModelPoint D j) :=
  generatedSetoid modelEdge (modelPairing D j B)

theorem loops_eq_card_modelSetoid :
    Loops.loops modelEdge (modelPairing D j B) Finset.univ =
      Nat.card (Quotient (modelSetoid D j B)) := by
  refine card_quotient_eq_of_inverse Subtype.val (fun x => ⟨x, Finset.mem_univ x⟩) ?_ ?_
    (fun x => Setoid.refl' _ x) (fun y => Setoid.refl' _ y)
  · refine Setoid.eqvGen_le fun a b h => ?_
    exact .rel _ _ h
  · refine Setoid.eqvGen_le fun a b h => ?_
    exact .rel _ _ h

/-- Points on one circle of the state of the cable. -/
def circleSetoid : Setoid (Fin (D.cable j).numCrossings × Fin 4) :=
  generatedSetoid (D.cable j).edge ((D.cable j).smoothPartner B)

/-- The parallels of the components that meet crossings but cross nothing. -/
abbrev IdleParallel : Type :=
  Σ i : {i : D.Component // (∃ v, D.componentAt v = i) ∧
    ∀ v, D.componentAt v = i → D.crossedCopies j v = 0}, Fin (j i)

variable {D j}

open Classical in
theorem idle_of_not_reachesCrossing {q : Parallel D j} (h : ¬ ReachesCrossing q) :
    (∃ v, D.componentAt v = D.componentAt q.1) ∧
      ∀ v, D.componentAt v = D.componentAt q.1 → D.crossedCopies j v = 0 := by
  refine ⟨⟨q.1, rfl⟩, fun v hv => ?_⟩
  obtain ⟨n, hn⟩ := D.exists_iterate_nextVisit hv.symm
  by_contra hne
  refine h ⟨n, ?_⟩
  rw [hn]
  omega

open Classical in
/-- The circle or idle parallel on which a point of the model lies. -/
def toCircle : ModelPoint D j → Quotient (circleSetoid D j B) ⊕ IdleParallel D j
  | .inl (q, _) =>
    if h : ReachesCrossing q then
      .inl (Quotient.mk'' ((slotPoint D j).symm (entryPoint (firstAfter q) (crossed_firstAfter h))))
    else .inr ⟨⟨D.componentAt q.1, idle_of_not_reachesCrossing h⟩, q.2⟩
  | .inr a => .inl (Quotient.mk'' ((slotPoint D j).symm a))

variable {B}

theorem idleParallel_ext {a b : IdleParallel D j} (h : a.1.1 = b.1.1) (hk : (a.2 : ℕ) = b.2) :
    a = b := by
  obtain ⟨⟨i, hi⟩, k⟩ := a
  obtain ⟨⟨i', hi'⟩, k'⟩ := b
  obtain rfl : i = i' := h
  obtain rfl : k = k' := Fin.ext hk
  rfl

theorem toCircle_next {q : Parallel D j} (h : D.crossedCopies j q.1 = 0) (b b' : Bool) :
    toCircle B (.inl (q.next, b)) = toCircle B (.inl (q, b')) := by
  classical
  simp only [toCircle]
  by_cases hq : ReachesCrossing q
  · rw [dif_pos hq, dif_pos ((reachesCrossing_next_iff h).2 hq)]
    rw [entryPoint_congr (firstAfter_next h hq)]
  · rw [dif_neg hq, dif_neg (mt (reachesCrossing_next_iff h).1 hq)]
    exact congrArg Sum.inr (idleParallel_ext (D.componentAt_nextVisit q.1) rfl)

theorem toCircle_modelEdge (x : ModelPoint D j) :
    toCircle B (modelEdge x) = toCircle B x := by
  classical
  -- it is enough to look at starts and exits
  suffices h : (∀ q, toCircle B (modelEdge (.inl (q, true))) = toCircle B (.inl (q, true))) ∧
      ∀ a, toCircle B (modelEdge (.inr (a, true))) = toCircle B (.inr (a, true)) by
    have back : ∀ y, (∃ q, modelEdge y = .inl (q, true)) ∨ (∃ a, modelEdge y = .inr (a, true)) →
        toCircle B (modelEdge y) = toCircle B y := by
      rintro y (⟨q, e⟩ | ⟨a, e⟩)
      · have := h.1 q
        rw [← e, modelEdge_involutive y] at this
        exact this.symm
      · have := h.2 a
        rw [← e, modelEdge_involutive y] at this
        exact this.symm
    rcases x with ⟨q, _ | _⟩ | ⟨a, _ | _⟩
    · refine back _ ?_
      change (∃ r, lastPoint q.prev = _) ∨ ∃ a, lastPoint q.prev = _
      rw [lastPoint]
      split_ifs with hp
      · exact .inr ⟨_, rfl⟩
      · exact .inl ⟨_, rfl⟩
    · exact h.1 q
    · refine back _ ?_
      rw [modelEdge]
      split_ifs with hp
      · exact .inl ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩
    · exact h.2 a
  constructor
  · intro q
    rw [modelEdge]
    split_ifs with h
    · simp only [toCircle]
      rw [dif_pos (⟨0, h⟩ : ReachesCrossing q), entryPoint_congr (firstAfter_of_pos h)]
      rfl
    · exact toCircle_next (by omega) false true
  · intro a
    have hrel : Quotient.mk'' (s₁ := circleSetoid D j B)
        ((slotPoint D j).symm (D.cableSuccessor j a, false)) =
        Quotient.mk'' ((slotPoint D j).symm (a, true)) :=
      Quotient.sound' (.symm _ _ (.rel _ _ (.inl (slotPoint_edge_symm D j a))))
    rw [modelEdge]
    split_ifs with h
    · simp only [toCircle]
      rw [← hrel, show D.cableSuccessor j a = ⟨a.1, a.2.1, ⟨a.2.2 + 1, h⟩⟩ from dif_pos h]
    · simp only [toCircle]
      have h0 : 0 < D.crossedCopies j (⟨a.1, a.2.1⟩ : Parallel D j).1 := a.2.2.pos
      rw [dif_pos (reachesCrossing_next_of_pos h0), ← hrel]
      refine congrArg (fun z => Sum.inl (Quotient.mk'' ((slotPoint D j).symm (z, false)))) ?_
      obtain ⟨e1, e2⟩ := firstAfter_next_of_pos h0
      rw [show D.cableSuccessor j a = _ from dif_neg h]
      exact D.cableVisit_ext j e1 e2 rfl

theorem toCircle_modelPairing (x : ModelPoint D j) :
    toCircle B (modelPairing D j B x) = toCircle B x := by
  rcases x with ⟨q, b⟩ | a
  · rfl
  · simp only [modelPairing, toCircle, Equiv.symm_apply_apply]
    exact congrArg Sum.inl (Quotient.sound' (.symm _ _ (.rel _ _ (.inr rfl))))

theorem toCircle_eq_of_rel {x y : ModelPoint D j} (h : modelSetoid D j B x y) :
    toCircle B x = toCircle B y := by
  induction h with
  | rel a b h =>
    rcases h with rfl | rfl
    · exact (toCircle_modelEdge a).symm
    · exact (toCircle_modelPairing a).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i k => exact i.trans k

/-- A parallel that crosses nothing is on the loop of its continuation. -/
theorem modelSetoid_next {q : Parallel D j} (h : D.crossedCopies j q.1 = 0) :
    modelSetoid D j B (.inl (q, false)) (.inl (q.next, false)) := by
  refine .trans _ (.inl (q, true)) _ (.rel _ _ (.inr rfl)) (.rel _ _ (.inl ?_))
  rw [modelEdge, dif_neg (by omega)]

theorem modelSetoid_iterate (q : Parallel D j) : ∀ n,
    (∀ k < n, D.crossedCopies j (D.nextVisit^[k] q.1) = 0) →
      modelSetoid D j B (.inl (q, false)) (.inl (Parallel.next^[n] q, false))
  | 0, _ => Setoid.refl' _ _
  | n + 1, h => by
    rw [Function.iterate_succ_apply']
    refine Setoid.trans' _ (modelSetoid_iterate q n fun k hk => h k (by omega))
      (modelSetoid_next ?_)
    rw [Parallel.iterate_fst]
    exact h n (by omega)

theorem modelSetoid_entryPoint {q : Parallel D j} (h : ReachesCrossing q) (b : Bool) :
    modelSetoid D j B (.inl (q, b))
      (.inr (entryPoint (firstAfter q) (crossed_firstAfter h))) := by
  classical
  have e : firstAfter q = Parallel.next^[Nat.find h] q := dif_pos h
  have h1 : modelSetoid D j B (.inl (q, false)) (.inl (firstAfter q, false)) := by
    rw [e]
    exact modelSetoid_iterate q _ fun k hk => by
      have := Nat.find_min h hk
      omega
  refine Setoid.trans' _ ?_ (Setoid.trans' _ h1 (.trans _ (.inl (firstAfter q, true)) _
    (.rel _ _ (.inr rfl)) (.rel _ _ (.inl ?_))))
  · cases b
    · exact Setoid.refl' _ _
    · exact .rel _ _ (.inr rfl)
  · rw [modelEdge, dif_pos (crossed_firstAfter h)]
    rfl

variable (B) in
/-- A point of the model on a given loop. -/
def ofCircle : Quotient (circleSetoid D j B) ⊕ IdleParallel D j → Quotient (modelSetoid D j B)
  | .inl c => c.map' (fun x => .inr (slotPoint D j x)) (by
      intro u v huv
      refine (Setoid.eqvGen_le (s := (modelSetoid D j B).comap fun x => .inr (slotPoint D j x))
        ?_ : circleSetoid D j B ≤ _) huv
      rintro x _ (rfl | rfl)
      · -- the two ends of an edge of the cable
        suffices key : ∀ a, modelSetoid D j B (.inr (a, true))
            (.inr (D.cableSuccessor j a, false)) by
          show modelSetoid D j B (.inr (slotPoint D j x))
            (.inr (slotPoint D j ((D.cable j).edge x)))
          obtain ⟨a, _ | _, ha⟩ : ∃ a o, slotPoint D j x = (a, o) := ⟨_, _, rfl⟩
          · obtain ⟨a', rfl⟩ := (D.cableSuccessor j).surjective a
            have hx : x = (D.cable j).edge ((slotPoint D j).symm (a', true)) := by
              rw [slotPoint_edge_symm, ← ha, Equiv.symm_apply_apply]
            rw [ha, hx, (D.cable j).edge_edge, Equiv.apply_symm_apply]
            exact Setoid.symm' _ (key a')
          · have hx : x = (slotPoint D j).symm (a, true) := by rw [← ha, Equiv.symm_apply_apply]
            rw [ha, hx, slotPoint_edge_symm, Equiv.apply_symm_apply]
            exact key a
        intro a
        by_cases h : (a.2.2 : ℕ) + 1 < D.crossedCopies j a.1
        · refine .rel _ _ (.inl ?_)
          rw [modelEdge, dif_pos h,
            show D.cableSuccessor j a = ⟨a.1, a.2.1, ⟨a.2.2 + 1, h⟩⟩ from dif_pos h]
        · have h0 : 0 < D.crossedCopies j (⟨a.1, a.2.1⟩ : Parallel D j).1 := a.2.2.pos
          have hq := reachesCrossing_next_of_pos h0
          refine .trans _ (.inl (Parallel.next ⟨a.1, a.2.1⟩, false)) _ (.rel _ _ (.inl ?_)) ?_
          · rw [modelEdge, dif_neg h]
          · have e : (D.cableSuccessor j a, false) =
                entryPoint _ (crossed_firstAfter hq) := by
              obtain ⟨e1, e2⟩ := firstAfter_next_of_pos h0
              rw [show D.cableSuccessor j a = _ from dif_neg h]
              exact Prod.ext (D.cableVisit_ext j e1.symm e2.symm rfl) rfl
            rw [e]
            exact modelSetoid_entryPoint hq false
      · refine .rel _ _ (.inr ?_)
        simp [modelPairing, Equiv.symm_apply_apply])
  | .inr q => Quotient.mk'' (.inl
      (⟨q.1.2.1.choose, Fin.cast (congrArg j q.1.2.1.choose_spec).symm q.2⟩, false))

theorem ofCircle_toCircle (x : ModelPoint D j) :
    ofCircle B (toCircle B x) = Quotient.mk'' x := by
  classical
  rcases x with ⟨q, b⟩ | a
  · simp only [toCircle]
    split_ifs with h
    · simp only [ofCircle, Quotient.map'_mk'', Equiv.apply_symm_apply]
      exact Quotient.sound' (Setoid.symm' _ (modelSetoid_entryPoint h b))
    · -- the idle parallel is reached from any visit of its component
      simp only [ofCircle]
      refine Quotient.sound' ?_
      generalize_proofs he hc
      have hv : D.componentAt he.choose = D.componentAt q.1 := he.choose_spec
      obtain ⟨n, hn⟩ := D.exists_iterate_nextVisit hv.symm
      have hq : modelSetoid D j B (.inl (q, false)) (.inl (q, b)) := by
        cases b
        · exact Setoid.refl' _ _
        · exact .rel _ _ (.inr rfl)
      refine Setoid.trans' _ (Setoid.symm' _ ?_) hq
      convert modelSetoid_iterate q n (fun k _ => ?_) using 3
      · refine Parallel.ext ?_ ?_
        · rw [Parallel.iterate_fst, hn]
        · rw [Parallel.iterate_snd]; rfl
      · exact (idle_of_not_reachesCrossing h).2 _ (D.componentAt_iterate_nextVisit k q.1)
  · simp [toCircle, ofCircle]

theorem exists_toCircle_eq (c : Quotient (circleSetoid D j B) ⊕ IdleParallel D j) :
    ∃ x, toCircle B x = c := by
  classical
  rcases c with c | q
  · induction c using Quotient.inductionOn' with | _ x => ?_
    exact ⟨.inr (slotPoint D j x), by simp [toCircle]⟩
  · obtain ⟨v, hv⟩ := q.1.2.1
    refine ⟨.inl (⟨v, Fin.cast (congrArg j hv).symm q.2⟩, false), ?_⟩
    have h : ¬ ReachesCrossing (⟨v, Fin.cast (congrArg j hv).symm q.2⟩ : Parallel D j) := by
      rintro ⟨n, hn⟩
      rw [q.1.2.2 _ ((D.componentAt_iterate_nextVisit n v).trans hv)] at hn
      omega
    simp only [toCircle, dif_neg h]
    exact congrArg Sum.inr (idleParallel_ext hv rfl)

variable (D j B)

/-- The loops of the model are the circles of the state of the cable and the idle parallels. -/
theorem card_modelSetoid :
    Nat.card (Quotient (modelSetoid D j B)) =
      Nat.card (Quotient (circleSetoid D j B)) + Nat.card (IdleParallel D j) := by
  rw [← Nat.card_sum]
  refine Nat.card_eq_of_bijective
    (Quotient.lift (toCircle B) fun a b h => toCircle_eq_of_rel h) ⟨?_, ?_⟩
  · intro p q h
    induction p using Quotient.inductionOn with | _ a => ?_
    induction q using Quotient.inductionOn with | _ b => ?_
    have := congrArg (ofCircle B) h
    simpa [ofCircle_toCircle] using this
  · intro c
    obtain ⟨x, hx⟩ := exists_toCircle_eq c
    exact ⟨⟦x⟧, hx⟩

/-- The parallels of the components that no visit lies on. -/
def freeParallels : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => ∀ v, D.componentAt v ≠ i), j i

theorem freeParallels_eq_sum : freeParallels D j = ∑ k, j (Sum.inr k) := by
  rw [freeParallels]
  refine (Finset.sum_bij' (fun k _ => (Sum.inr k : D.Component))
    (fun i hi => ((D.forall_componentAt_ne_iff).1 (Finset.mem_filter.1 hi).2).choose)
    (fun k _ => ?_) (fun i _ => Finset.mem_univ _) (fun k _ => ?_) (fun i hi => ?_)
    fun _ _ => rfl).symm
  · exact Finset.mem_filter.2
      ⟨Finset.mem_univ _, D.forall_componentAt_ne_iff.2 ⟨k, rfl⟩⟩
  · generalize_proofs h
    exact (Sum.inr_injective h.choose_spec).symm
  · exact ((D.forall_componentAt_ne_iff).1 (Finset.mem_filter.1 hi).2).choose_spec.symm

/-- The loops of the model and the parallels of the components without crossings are the circles
of the state of the cable. -/
theorem loops_modelPairing :
    Loops.loops modelEdge (modelPairing D j B) Finset.univ + freeParallels D j =
      (D.cable j).stateCircles B := by
  classical
  have hidle : Nat.card (IdleParallel D j) + freeParallels D j =
      (D.cable j).numFreeCircles := by
    show _ = ∑ i ∈ Finset.univ.filter
      (fun i => ∀ v, D.componentAt v = i → D.crossedCopies j v = 0), j i
    rw [freeParallels, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter
      (fun i => ∀ v, D.componentAt v = i → D.crossedCopies j v = 0))
      (fun i => ∃ v, D.componentAt v = i)]
    congr 1
    · exact (Finset.sum_subtype _ (fun i => by simp [and_comm]) _).symm
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
      exact ⟨fun h => ⟨fun v hv => (h v hv).elim, h⟩, fun h => h.2⟩
  rw [loops_eq_card_modelSetoid, card_modelSetoid, UnorientedDiagram.stateCircles,
    numClassesUnder_eq_card_quotient (D.cable j).edge.injective
      ((D.cable j).smoothPartner_involutive B).injective, add_assoc, hidle]
  rfl

open LaurentPolynomial in
/-- The bracket of a cable as a sum over the loops of the model. -/
theorem kauffmanBracket_cable :
    (D.cable j).kauffmanBracket = circleValue ^ freeParallels D j *
      ∑ B : Finset (Fin (D.cable j).numCrossings),
        T (((D.cable j).numCrossings : ℤ) - 2 * B.card) *
          circleValue ^ Loops.loops modelEdge (modelPairing D j B) Finset.univ := by
  rw [UnorientedDiagram.kauffmanBracket, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← loops_modelPairing D j B, pow_add]
  ring

end QHolonomicity

end Canon
