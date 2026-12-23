import Canon.Other.Proofs.Lemmas.Knot.Cable.Timing
import Canon.Other.Proofs.Lemmas.Knot.WhiteheadDouble.CableOrder
import Canon.Other.Proofs.Lemmas.Knot.WhiteheadDouble.DoubleCode
import Canon.Other.Proofs.Lemmas.Knot.WhiteheadDouble.Strip

/-!
# The visits of the doubled diagram in the order along the pattern

The flattened pattern runs up the right parallel, turns back at the clasp, runs down the left one
and turns again. The doubled code leads from the exit of each visit to the entry of the next.

## Main definitions

* `Canon.DoublePattern.DoubleVisit`: the visits; `Canon.DoublePattern.visitTime` their parameters.
* `Canon.DoublePattern.visitAt`: the two visits of a crossing.

## Main results

* `Canon.DoublePattern.edge_exit`: the code follows the order of the parameters.
* `Canon.DoublePattern.sum_sign`: the signs add up to `-2` or `2` with the clasp.
-/

noncomputable section

open Set Function

namespace Canon.DoublePattern

open LinkDiagram

variable {D : LinkDiagram} {K : CutDiagram} (ψ : Fin K.numCrossings ≃ Fin D.numCrossings)
  (σ : Bool)

/-- A visit of the twofold cable, or one of the four passes through the clasp. -/
abbrev DoubleVisit (D : LinkDiagram) : Type :=
  ((Fin D.numCrossings × Bool) × Fin 2 × Fin 2) ⊕ Fin 4

/-- The visit of a cable crossing, in the doubled diagram. -/
def toCableVisit (u : (Fin D.numCrossings × Bool) × Fin 2 × Fin 2) :
    D.CableVisit fun _ => 2 :=
  ⟨u.1, u.2.1, u.2.2⟩

/-- The parameter of a visit, its level being given. -/
def visitTime (phase : (Fin D.numCrossings × Bool) × Fin 2 × Fin 2 → ℝ) : DoubleVisit D → ℝ :=
  Sum.elim (fun u => strandTime u.2.1 (phase u)) claspTimes

/-- The slot at which a visit is entered along the pattern: the left parallel is run backwards. -/
def entry : DoubleVisit D → Fin (K.whiteheadDouble σ).numCrossings × Fin 4 :=
  Sum.elim
    (fun u => K.doubleSlot σ
      (if u.2.1 = 1 then cableIn ψ u.1 u.2.1 u.2.2 else cableOut ψ u.1 u.2.1 u.2.2))
    fun j =>
      let r : Fin 4 := if σ then 0 else 1
      let x : Fin 2 × Fin 4 := ![(1, r + 1), (0, r + 2), (0, r + 3), (1, r)] j
      (K.doubleIndex (.inr x.1), x.2)

/-- The opposite slot, at which the visit is left. -/
def exit (u : DoubleVisit D) : Fin (K.whiteheadDouble σ).numCrossings × Fin 4 :=
  ((entry ψ σ u).1, (entry ψ σ u).2 + 2)

/-- The visit of a crossing of the doubled diagram from above (`true`) or from below. -/
def visitAt : ((Fin K.numCrossings × Fin 2 × Fin 2) ⊕ Fin 2) × Bool → DoubleVisit D
  | (.inl g, false) => .inl ((ψ g.1, false), g.2.1, g.2.2)
  | (.inl g, true) =>
    .inl ((ψ g.1, true), if D.isPositive (ψ g.1) then g.2.2.rev else g.2.2,
      if D.isPositive (ψ g.1) then g.2.1 else g.2.1.rev)
  | (.inr k, β) => .inr (![![1, 2], ![3, 0]] k (if β = σ then 1 else 0))

/-- Whether a crossing of the doubled diagram is positive, the pattern giving the directions. -/
def isPositiveAt : (Fin K.numCrossings × Fin 2 × Fin 2) ⊕ Fin 2 → Bool :=
  Sum.elim (fun g => D.isPositive (ψ g.1) ^^
      decide (g.2.1 ≠ if D.isPositive (ψ g.1) then g.2.2.rev else g.2.2))
    fun _ => !σ

/-- The half turn that brings the slot `0` of a crossing of the pattern to that of the code. -/
def turnAt (g : (Fin K.numCrossings × Fin 2 × Fin 2) ⊕ Fin 2) : Bool :=
  decide ((entry ψ σ (visitAt ψ σ (g, false))).2 = 2)

lemma visitAt_injective : Injective (visitAt ψ σ) := by
  rintro ⟨g, β⟩ ⟨g', β'⟩ h
  rcases g with ⟨c, a, b⟩ | k <;> rcases g' with ⟨c', a', b'⟩ | k'
  · cases β <;> cases β' <;> simp [visitAt] at h
    all_goals obtain ⟨rfl, h1, h2⟩ := h
    all_goals
      revert h1 h2
      cases D.isPositive (ψ c) <;> simp <;> revert a a' b b' <;> decide
  · cases β <;> cases β' <;> simp [visitAt] at h
  · cases β <;> cases β' <;> simp [visitAt] at h
  · revert h
    simp only [visitAt, Sum.inr.injEq]
    revert k k' β β'
    cases σ <;> simp

lemma visitAt_surjective : Surjective (visitAt ψ σ) := by
  rintro (⟨⟨c, β⟩, k, p⟩ | j)
  · obtain ⟨c, rfl⟩ := ψ.surjective c
    cases β
    · exact ⟨(.inl (c, k, p), false), rfl⟩
    · exact ⟨(.inl (c, if D.isPositive (ψ c) then p else p.rev,
        if D.isPositive (ψ c) then k.rev else k), true), by
        cases h : D.isPositive (ψ c) <;> simp [visitAt, h]⟩
  · have : ∀ (σ : Bool) (j : Fin 4), ∃ (k : Fin 2) (β : Bool),
        ![![(1 : Fin 4), 2], ![3, 0]] k (if β = σ then 1 else 0) = j := by decide
    obtain ⟨k, β, h⟩ := this σ j
    exact ⟨(.inr k, β), congrArg Sum.inr h⟩

/-- The other visit at a crossing of the cable is that of the cable. -/
lemma cableMate_visitAt (g : Fin K.numCrossings × Fin 2 × Fin 2) (β : Bool) :
    ∃ u u', visitAt ψ σ (.inl g, β) = .inl u ∧ visitAt ψ σ (.inl g, !β) = .inl u' ∧
      cableMate (toCableVisit u) = toCableVisit u' ∧ u.1 = (ψ g.1, β) := by
  obtain ⟨c, a, b⟩ := g
  let q : D.CableCrossing fun _ => 2 :=
    ⟨ψ c, a, if D.isPositive (ψ c) then b.rev else b⟩
  have happ : ∀ (c' : Fin D.numCrossings) (a b : Fin 2),
      D.cableVisitEquiv (fun _ => 2) (⟨c', a, b⟩, false) =
        toCableVisit ((c', false), a, D.crossingOrder c' false b) ∧
      D.cableVisitEquiv (fun _ => 2) (⟨c', a, b⟩, true) =
        toCableVisit ((c', true), b, D.crossingOrder c' true a) := fun _ _ _ => ⟨rfl, rfl⟩
  have key : ∀ β', ∃ u, visitAt ψ σ (.inl (c, a, b), β') = .inl u ∧
      toCableVisit u = D.cableVisitEquiv (fun _ => 2) (q, β') ∧ u.1 = (ψ c, β') := fun β' => by
    cases β' <;> refine ⟨_, rfl, ?_, rfl⟩
    · refine Eq.trans ?_ (happ _ _ _).1.symm
      refine congrArg toCableVisit (Prod.ext rfl (Prod.ext rfl ?_))
      cases h : D.isPositive (ψ c) <;> simp [crossingOrder, h]
    · refine Eq.trans ?_ (happ _ _ _).2.symm
      refine congrArg toCableVisit (Prod.ext rfl (Prod.ext rfl ?_))
      cases h : D.isPositive (ψ c) <;> simp [crossingOrder, h]
  obtain ⟨u, hu, hu', hv⟩ := key β
  obtain ⟨u', hw, hw', -⟩ := key !β
  refine ⟨u, u', hu, hw, ?_, hv⟩
  rw [hu', hw', cableMate, Equiv.symm_apply_apply]

/-- The entry of a visit is the slot of the crossing code at which it comes in, turned. -/
theorem entry_visitAt (g : (Fin K.numCrossings × Fin 2 × Fin 2) ⊕ Fin 2) (β : Bool) :
    entry ψ σ (visitAt ψ σ (g, β)) = (K.doubleIndex g,
      (if β then (if isPositiveAt ψ σ g then 3 else 1) else 0) +
        if turnAt ψ σ g then 2 else 0) := by
  rcases g with ⟨c, a, b⟩ | k
  · have hpt : ∀ β, (∃ u, visitAt ψ σ (.inl (c, a, b), β) = .inl u ∧
        u.1 = (ψ c, β) ∧ cablePoint ψ u.1 u.2.1 u.2.2 = (c, a, b) ∧
        u.2.1 = if β then (if D.isPositive (ψ c) then b.rev else b) else a) := fun β => by
      cases β <;> refine ⟨_, rfl, rfl, ?_, rfl⟩ <;> cases h : D.isPositive (ψ c) <;>
        simp [cablePoint, visitPoint, h]
    have hentry : ∀ β, entry ψ σ (visitAt ψ σ (.inl (c, a, b), β)) =
        (K.doubleIndex (.inl (c, a, b)),
          if (if β then (if D.isPositive (ψ c) then b.rev else b) else a) = 1
          then D.inSlot (ψ c) β else D.outSlot (ψ c) β) := fun β => by
      obtain ⟨u, hu, hv, hp, hk⟩ := hpt β
      rw [hu]
      simp only [entry, Sum.elim_inl, ← hk]
      rw [hv] at hp
      split_ifs <;> simp only [cableIn, cableOut, hv, hp, CutDiagram.doubleSlot_grid] <;> rfl
    have ht : turnAt ψ σ (.inl (c, a, b)) =
        decide ((if a = 1 then D.inSlot (ψ c) false else D.outSlot (ψ c) false) = 2) :=
      congrArg (fun z : Fin (K.whiteheadDouble σ).numCrossings × Fin 4 => decide (z.2 = 2))
        (hentry false)
    rw [hentry β, ht]
    refine Prod.ext rfl ?_
    simp only [isPositiveAt, Sum.elim_inl, inSlot, outSlot]
    generalize D.isPositive (ψ c) = pos
    cases pos <;> cases β <;> fin_cases a <;> fin_cases b <;> simp
  · cases σ <;> fin_cases k <;> cases β <;>
      simp [entry, visitAt, turnAt, isPositiveAt] <;> rfl

variable {ψ σ} {x : Fin D.numCrossings × Bool → ℝ} (h : IsCutOrder D K ψ x)
  {phase : (Fin D.numCrossings × Bool) × Fin 2 × Fin 2 → ℝ}
  (habs : ∀ u, |phase u| ≤ 1 / 10)
  (hmono : ∀ v w k p q, IsBefore x (v, p) (w, q) → phase (v, k, p) < phase (w, k, q))

include h in
lemma isBefore_trichotomy (a b : (Fin D.numCrossings × Bool) × Fin 2) :
    a = b ∨ IsBefore x a b ∨ IsBefore x b a := by
  obtain ⟨v, p⟩ := a
  obtain ⟨w, q⟩ := b
  rcases lt_trichotomy (x v) (x w) with hlt | heq | hgt
  · exact .inr (.inl (.inl hlt))
  · obtain rfl := h.injective heq
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · exact .inr (.inl (.inr ⟨rfl, hlt⟩))
    · exact .inl rfl
    · exact .inr (.inr (.inr ⟨rfl, hgt⟩))
  · exact .inr (.inr (.inl hgt))

lemma strandTime_lt_iff {a a' : ℝ} (ha : |a| ≤ 1 / 10) (ha' : |a'| ≤ 1 / 10) :
    (strandTime 1 a < strandTime 1 a' ↔ a < a') ∧
      (strandTime 0 a < strandTime 0 a' ↔ a' < a) := by
  have key : ∀ {y z : ℝ}, |y| ≤ 1 / 10 → |z| ≤ 1 / 10 →
      (DoubledCircle.timeOfSin (3 * y / 2) < DoubledCircle.timeOfSin (3 * z / 2) ↔ y < z) := by
    intro y z hy hz
    have h1 := abs_le.1 hy
    have h2 := abs_le.1 hz
    refine ⟨fun hl => not_le.1 fun hle => ?_, fun hl =>
      DoubledCircle.timeOfSin_lt (by linarith) (by linarith) (by linarith)⟩
    rcases hle.eq_or_lt with rfl | hlt
    · exact lt_irrefl _ hl
    · exact lt_asymm hl (DoubledCircle.timeOfSin_lt (by linarith) (by linarith) (by linarith))
  refine ⟨?_, ?_⟩
  · rw [← key ha ha']; simp [strandTime]
  · rw [← key ha' ha]; simp [strandTime]

include habs in
lemma visitTime_order (u : (Fin D.numCrossings × Bool) × Fin 2 × Fin 2) :
    u.2.1 = 0 ∧ claspTimes 1 < visitTime phase (.inl u) ∧
        visitTime phase (.inl u) < claspTimes 2 ∨
      u.2.1 = 1 ∧ claspTimes 3 < visitTime phase (.inl u) ∧
        visitTime phase (.inl u) < claspTimes 0 + 1 := by
  obtain ⟨v, k, p⟩ := u
  obtain ⟨-, h1, h2, -, h3, h4⟩ := times_order (habs (v, k, p))
  match k with
  | 0 => exact .inl ⟨rfl, h1, h2⟩
  | 1 => exact .inr ⟨rfl, h3, h4⟩

lemma claspTimes_lt : claspTimes 0 < claspTimes 1 ∧ claspTimes 1 < claspTimes 2 ∧
    claspTimes 2 < claspTimes 3 ∧ claspTimes 3 < claspTimes 0 + 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := times_order (a := 0) (by norm_num)
  exact ⟨h0, h1.trans h2, h3, h4.trans h5⟩

lemma strictMono_claspTimes : StrictMono claspTimes := Fin.strictMono_iff_lt_succ.2 fun j => by
  obtain ⟨h0, h1, h2, -⟩ := claspTimes_lt
  fin_cases j <;> assumption

include habs in
/-- The parameters lie in one period. -/
lemma visitTime_mem (u : DoubleVisit D) :
    visitTime phase u ∈ Ico (claspTimes 0) (claspTimes 0 + 1) := by
  obtain ⟨h0, h1, h2, h3⟩ := claspTimes_lt
  rcases u with u | j
  · rcases visitTime_order habs u with ⟨-, a, b⟩ | ⟨-, a, b⟩ <;>
      exact ⟨by linarith, by linarith⟩
  · fin_cases j <;> simp [visitTime] <;> constructor <;> linarith

include h habs hmono in
/-- Distinct visits have distinct parameters. -/
lemma visitTime_injective : Injective (visitTime phase : DoubleVisit D → ℝ) := by
  obtain ⟨h0, h1, h2, h3⟩ := claspTimes_lt
  have hc := strictMono_claspTimes
  rintro (u | j) (u' | j') e
  · obtain ⟨v, k, p⟩ := u
    obtain ⟨w, k', q⟩ := u'
    obtain rfl : k = k' := by
      rcases visitTime_order habs (v, k, p) with ⟨hk, a, b⟩ | ⟨hk, a, b⟩ <;>
        rcases visitTime_order habs (w, k', q) with ⟨hk', a', b'⟩ | ⟨hk', a', b'⟩
      all_goals first | exact hk.trans hk'.symm | (exfalso; linarith)
    rcases isBefore_trichotomy h (v, p) (w, q) with he | hlt | hlt
    · obtain ⟨rfl, rfl⟩ : v = w ∧ p = q := Prod.ext_iff.1 he
      rfl
    all_goals
      have hphase := hmono _ _ k _ _ hlt
      simp only [visitTime, Sum.elim_inl] at e
      exfalso
      match k with
      | 0 =>
        have := ((strandTime_lt_iff (habs _) (habs _)).2).2 hphase
        linarith
      | 1 =>
        have := ((strandTime_lt_iff (habs _) (habs _)).1).2 hphase
        linarith
  · exfalso
    rcases visitTime_order habs u with ⟨-, a, b⟩ | ⟨-, a, b⟩ <;>
      fin_cases j' <;> simp [visitTime] at e a b <;> linarith
  · exfalso
    rcases visitTime_order habs u' with ⟨-, a, b⟩ | ⟨-, a, b⟩ <;>
      fin_cases j <;> simp [visitTime] at e a b <;> linarith
  · exact congrArg Sum.inr (hc.injective e)

include h habs hmono in
/-- The code leads from the exit of a visit to the entry of the next one along the pattern. -/
theorem edge_exit {u w : DoubleVisit D}
    (hno : ∀ z, visitTime phase z ∉ Ioo (visitTime phase u) (visitTime phase w))
    (hlt : visitTime phase u < visitTime phase w ∨
      (∀ z, visitTime phase z ≤ visitTime phase u) ∧
        ∀ z, visitTime phase w ≤ visitTime phase z) :
    (K.whiteheadDouble σ).edge (exit ψ σ u) = entry ψ σ w := by
  obtain ⟨h0, h1, h2, h3⟩ := claspTimes_lt
  set T := visitTime phase (D := D)
  have hT : ∀ j, T (.inr j) = claspTimes j := fun j => rfl
  have hTL : ∀ v k p, T (.inl (v, k, p)) = strandTime k (phase (v, k, p)) := fun v k p => rfl
  -- the two turns and the code on a parallel
  have hexit : ∀ v k p, exit ψ σ (.inl (v, k, p)) =
      K.doubleSlot σ (if k = 1 then cableOut ψ v k p else cableIn ψ v k p) := fun v k p => by
    have hs : D.inSlot v.1 v.2 + 2 = D.outSlot v.1 v.2 :=
      (outSlot_eq_inSlot_add_two v).symm
    have hs' : D.outSlot v.1 v.2 + 2 = D.inSlot v.1 v.2 := by
      rw [outSlot_eq_inSlot_add_two v]
      generalize D.inSlot v.1 v.2 = s
      clear * -; revert s; decide
    simp only [exit, entry, Sum.elim_inl]
    split_ifs <;> simp [cableIn, cableOut, CutDiagram.doubleSlot_grid, hs, hs'] <;> rfl
  have hedge : ∀ z z', K.cableStep 2 z = z' →
      (K.whiteheadDouble σ).edge (K.doubleSlot σ z) = K.doubleSlot σ z' := fun z z' e => by
    rw [K.edge_doubleSlot, CutDiagram.cableEdge_apply, e]
  have hedge' : ∀ z z', K.cableStep 2 z = z' →
      (K.whiteheadDouble σ).edge (K.doubleSlot σ z') = K.doubleSlot σ z := fun z z' e => by
    rw [← hedge z z' e, UnorientedDiagram.edge_edge]
  have hE : ∀ j : Fin 4, ((j = 0 → exit ψ σ (D := D) (.inr j) =
      (K.doubleIndex (.inr 1), (if σ then 0 else 1) + 3)) ∧ (j = 1 → exit ψ σ (D := D) (.inr j) =
      K.doubleSlot σ (.inr (.inl 0))) ∧ (j = 2 → exit ψ σ (D := D) (.inr j) =
      (K.doubleIndex (.inr 0), (if σ then 0 else 1) + 1)) ∧ (j = 3 → exit ψ σ (D := D) (.inr j) =
      K.doubleSlot σ (.inr (.inr 1)))) ∧ ((j = 0 → entry ψ σ (D := D) (.inr j) =
      K.doubleSlot σ (.inr (.inl 1))) ∧ (j = 2 → entry ψ σ (D := D) (.inr j) =
      K.doubleSlot σ (.inr (.inr 0)))) := fun j => by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> rintro rfl <;> cases σ <;>
      simp [exit, entry, CutDiagram.doubleSlot_box, CutDiagram.claspSlot] <;> rfl
  have hc := strictMono_claspTimes
  -- neighbours among the passes
  have hbetween : ∀ z, T u < T z → T z < T w → False := fun z a b => hno z ⟨a, b⟩
  have hLt : ∀ v k p v' p', IsBefore x (v, p) (v', p') →
      if k = 1 then T (.inl (v, k, p)) < T (.inl (v', k, p'))
      else T (.inl (v', k, p')) < T (.inl (v, k, p)) := fun v k p v' p' hb => by
    simp only [hTL]
    match k with
    | 0 => exact ((strandTime_lt_iff (habs _) (habs _)).2).2 (hmono _ _ _ _ _ hb)
    | 1 => exact ((strandTime_lt_iff (habs _) (habs _)).1).2 (hmono _ _ _ _ _ hb)
  rcases hlt with hlt | ⟨hmax, hmin⟩
  swap
  · -- round the end of the period
    obtain rfl : w = .inr 0 := by
      apply visitTime_injective h habs hmono
      exact le_antisymm (hmin (.inr 0)) (visitTime_mem habs w).1
    rw [(hE 0).2.1 rfl]
    rcases u with ⟨v, k, p⟩ | j
    · rcases visitTime_order habs (v, k, p) with ⟨-, -, b⟩ | ⟨hk, -, -⟩
      · have := hmax (.inr 3)
        simp only [hT] at this
        exact absurd b (by simp only [T] at this ⊢; linarith)
      obtain rfl : k = 1 := hk
      rw [hexit, if_pos rfl]
      refine hedge' _ _ (h.cableStep_bottom 1 fun v' r hb => ?_)
      have h5 := hLt v 1 p v' r hb
      rw [if_pos rfl] at h5
      exact (hmax (.inl (v', 1, r))).not_gt h5
    · obtain rfl : j = 3 := by
        have := hmax (.inr 3)
        simp only [hT] at this
        fin_cases j <;> simp at this ⊢ <;> linarith
      rw [(hE 3).1.2.2.2 rfl]
      refine hedge' _ _ (h.cableStep_none 1 ⟨fun v => ?_⟩)
      rcases visitTime_order habs (v, 1, 0) with ⟨hk, -, -⟩ | ⟨-, a, -⟩
      · simp at hk
      · exact absurd (hmax (.inl (v, 1, 0))) (by simp only [hT, T] at *; linarith)
  rcases u with ⟨v, k, p⟩ | j
  · rcases visitTime_order habs (v, k, p) with ⟨hk, a, b⟩ | ⟨hk, a, b⟩ <;>
      obtain rfl : k = _ := hk
    · -- down the left parallel
      rw [hexit, if_neg (by decide)]
      rcases w with ⟨v', k', p'⟩ | j'
      · rcases visitTime_order habs (v', k', p') with ⟨hk', a', b'⟩ | ⟨hk', a', b'⟩ <;>
          obtain rfl : k' = _ := hk'
        · rw [show entry ψ σ (.inl (v', (0 : Fin 2), p')) = K.doubleSlot σ (cableOut ψ v' 0 p')
            from rfl]
          refine hedge' _ _ (h.cableStep_out 0 ?_ fun v'' r ⟨e1, e2⟩ => ?_)
          · rcases isBefore_trichotomy h (v', p') (v, p) with he | hb | hb
            · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
              exact absurd hlt (lt_irrefl _)
            · exact hb
            · have := hLt v 0 p v' p' hb
              rw [if_neg (by decide)] at this
              exact absurd hlt this.not_gt
          · have := hLt _ 0 _ _ _ e1
            have := hLt _ 0 _ _ _ e2
            simp only [show ((0 : Fin 2) = 1) = False by decide, if_false] at *
            exact hbetween (.inl (v'', 0, r)) (by assumption) (by assumption)
        · exact (hbetween (.inr 2) (by rwa [hT]) (by simp only [hT, T] at *; linarith)).elim
      · obtain rfl : j' = 2 := by
          by_contra hne
          simp only [hT, T] at hlt a b
          have h2j : (2 : Fin 4) < j' := by
            have := hc.lt_iff_lt.1 (a.trans hlt)
            omega
          exact hbetween (.inr 2) b (hc h2j)
        rw [(hE 2).2.2 rfl]
        refine hedge' _ _ (h.cableStep_top 0 fun v' r hb => ?_)
        have := hLt v' 0 r v p hb
        rw [if_neg (by decide)] at this
        rcases visitTime_order habs (v', (0 : Fin 2), r) with ⟨-, -, b'⟩ | ⟨hk', -, -⟩
        · exact hbetween (.inl (v', 0, r)) this b'
        · simp at hk'
    · -- up the right parallel
      rw [hexit, if_pos rfl]
      rcases w with ⟨v', k', p'⟩ | j'
      · rcases visitTime_order habs (v', k', p') with ⟨hk', a', b'⟩ | ⟨hk', a', b'⟩ <;>
          obtain rfl : k' = _ := hk'
        · exact absurd hlt (by simp only [T] at *; linarith)
        · rw [show entry ψ σ (.inl (v', (1 : Fin 2), p')) = K.doubleSlot σ (cableIn ψ v' 1 p')
            from rfl]
          refine hedge _ _ (h.cableStep_out 1 ?_ fun v'' r ⟨e1, e2⟩ => ?_)
          · rcases isBefore_trichotomy h (v, p) (v', p') with he | hb | hb
            · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
              exact absurd hlt (lt_irrefl _)
            · exact hb
            · have := hLt v' 1 p' v p hb
              rw [if_pos rfl] at this
              exact absurd hlt this.not_gt
          · have := hLt _ 1 _ _ _ e1
            have := hLt _ 1 _ _ _ e2
            simp only [if_true] at *
            exact hbetween (.inl (v'', 1, r)) (by assumption) (by assumption)
      · exact absurd hlt (by simp only [hT, T] at *; fin_cases j' <;> simp <;> linarith)
  · fin_cases j
    · -- the cap
      obtain rfl : w = .inr 1 := by
        by_contra hne
        rcases w with ⟨v', k', p'⟩ | j'
        · rcases visitTime_order habs (v', k', p') with ⟨-, a', -⟩ | ⟨-, a', -⟩ <;>
            exact hbetween (.inr 1) (by rwa [hT, hT]) (by simp only [hT, T] at *; linarith)
        · have h01 := (hc.lt_iff_lt (a := 0) (b := j')).1 hlt
          have h1j : (1 : Fin 4) < j' := by
            have : j' ≠ 1 := fun e => hne (congrArg Sum.inr e)
            omega
          exact hbetween (.inr 1) h0 (hc h1j)
      exact (((congrArg _ ((hE 0).1.1 rfl)).trans (congrArg _ (K.edge_cap σ).symm)).trans
        (UnorientedDiagram.edge_edge _ _)).trans (by cases σ <;> rfl)
    · -- from the clasp down the left parallel
      refine (congrArg _ ((hE 1).1.2.1 rfl)).trans ?_
      rcases w with ⟨v', k', p'⟩ | j'
      · rcases visitTime_order habs (v', k', p') with ⟨hk', a', b'⟩ | ⟨hk', a', b'⟩ <;>
          obtain rfl : k' = _ := hk'
        · rw [show entry ψ σ (.inl (v', (0 : Fin 2), p')) = K.doubleSlot σ (cableOut ψ v' 0 p')
            from rfl]
          refine hedge _ _ (h.cableStep_bottom 0 fun v'' r hb => ?_)
          have := hLt v' 0 p' v'' r hb
          rw [if_neg (by decide)] at this
          rcases visitTime_order habs (v'', (0 : Fin 2), r) with ⟨-, a'', -⟩ | ⟨hk'', -, -⟩
          · exact hbetween (.inl (v'', 0, r)) a'' this
          · simp at hk''
        · exact (hbetween (.inr 2) (by simp only [hT]; exact h1)
            (by simp only [hT, T] at *; linarith)).elim
      · obtain rfl : j' = 2 := by
          by_contra hne
          have h12 := (hc.lt_iff_lt (a := 1) (b := j')).1 hlt
          exact hbetween (.inr 2) h1 (hc (show (2 : Fin 4) < j' by omega))
        rw [(hE 2).2.2 rfl]
        refine hedge _ _ (h.cableStep_none 0 ⟨fun v => ?_⟩)
        rcases visitTime_order habs (v, (0 : Fin 2), 0) with ⟨-, a', b'⟩ | ⟨hk', -, -⟩
        · exact hbetween _ a' b'
        · simp at hk'
    · -- the cup
      obtain rfl : w = .inr 3 := by
        by_contra hne
        rcases w with ⟨v', k', p'⟩ | j'
        · rcases visitTime_order habs (v', k', p') with ⟨-, -, b'⟩ | ⟨-, a', -⟩
          · exact absurd hlt (by simp only [hT, T] at *; simp; linarith)
          · exact hbetween (.inr 3) (by simp only [hT]; exact h2) (by simpa only [hT] using a')
        · have h23 := (hc.lt_iff_lt (a := 2) (b := j')).1 hlt
          have : j' ≠ 3 := fun e => hne (congrArg Sum.inr e)
          omega
      exact ((congrArg _ ((hE 2).1.2.2.1 rfl)).trans (K.edge_cup σ)).trans (by cases σ <;> rfl)
    · -- from the clasp up the right parallel
      refine (congrArg _ ((hE 3).1.2.2.2 rfl)).trans ?_
      rcases w with ⟨v', k', p'⟩ | j'
      · rcases visitTime_order habs (v', k', p') with ⟨hk', a', b'⟩ | ⟨hk', a', b'⟩ <;>
          obtain rfl : k' = _ := hk'
        · exact absurd hlt (by simp only [hT, T] at *; simp; linarith)
        · rw [show entry ψ σ (.inl (v', (1 : Fin 2), p')) = K.doubleSlot σ (cableIn ψ v' 1 p')
            from rfl]
          refine hedge _ _ (h.cableStep_top 1 fun v'' r hb => ?_)
          have := hLt v'' 1 r v' p' hb
          rw [if_pos rfl] at this
          rcases visitTime_order habs (v'', (1 : Fin 2), r) with ⟨hk'', -, -⟩ | ⟨-, a'', -⟩
          · simp at hk''
          · exact hbetween (.inl (v'', 1, r)) a'' this
      · simp only [hT] at hlt
        fin_cases j' <;> simp at hlt <;> linarith

variable (ψ σ) in
/-- The signs add up to minus two or two with the clasp. -/
theorem sum_sign :
    ∑ g, (if isPositiveAt (D := D) ψ σ g then (1 : ℤ) else -1) = if σ then -2 else 2 := by
  have key : ∀ p : Bool, ∑ y : Fin 2 × Fin 2,
      (if p ^^ decide (y.1 ≠ if p then y.2.rev else y.2) then (1 : ℤ) else -1) = 0 := by decide
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [isPositiveAt, Sum.elim_inl, Sum.elim_inr, key, Finset.sum_const_zero, zero_add]
  cases σ <;> rfl

end Canon.DoublePattern
