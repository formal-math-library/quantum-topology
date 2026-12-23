import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Contraction
import Canon.Other.Proofs.Lemmas.Knot.Slots

/-!
# States in which a circle counts minus two

At a crossing the three ways of joining the four edge-ends in pairs (the two smoothings and the
strands going straight through) give circle numbers `m`, `m - 1`, `m - 1`. So with the value `-2`
for a circle the three contributions cancel, and the sum over the states of any set of crossings
collapses to the term in which their strands go straight through.

If only `c` is smoothed, the pairing with `m` circles is straight passage when two components meet
at `c`, and the oriented smoothing when one component crosses itself there.
-/

open Finset

namespace Canon

namespace UnorientedDiagram

variable (D : UnorientedDiagram)

/-- The three pairings of four slots: `0` and `1` are the two smoothings, `2` is straight
passage. -/
def pairing : Fin 3 → Fin 4 → Fin 4 := ![![1, 0, 3, 2], ![3, 2, 1, 0], ![2, 3, 0, 1]]

/-- No pairing fixes a slot. -/
theorem pairing_ne : ∀ i s, pairing i s ≠ s := by decide

/-- One of the three pairings of the slots at each crossing. -/
def resolve (π : Fin D.numCrossings → Fin 3) (x : Fin D.numCrossings × Fin 4) :
    Fin D.numCrossings × Fin 4 :=
  (x.1, pairing (π x.1) x.2)

/-- The number of circles of a resolution, free circles left out. -/
noncomputable def resolveCircles (π : Fin D.numCrossings → Fin 3) : ℕ :=
  Nat.card (Quotient (generatedSetoid D.edge (D.resolve π)))

/-- The arcs of a resolution outside the crossing `c`. -/
abbrev outsideSetoid (π : Fin D.numCrossings → Fin 3) (c : Fin D.numCrossings) :
    Setoid (Fin D.numCrossings × Fin 4) :=
  generatedSetoid D.edge fun x => if x.1 = c then x else D.resolve π x

/-- A resolution pairs the slots. -/
theorem resolve_involutive (π : Fin D.numCrossings → Fin 3) :
    Function.Involutive (D.resolve π) := by
  rintro ⟨c, s⟩
  simp only [resolve, Prod.mk.injEq, true_and]
  generalize π c = j
  revert s j
  decide

/-- A resolution fixes no slot. -/
theorem resolve_ne (π : Fin D.numCrossings → Fin 3) (x : Fin D.numCrossings × Fin 4) :
    D.resolve π x ≠ x := fun h => pairing_ne _ _ (congrArg Prod.snd h)

/-- Straight passage everywhere joins opposite slots. -/
theorem resolve_const_two : D.resolve (fun _ => 2) = D.opposite := funext fun ⟨c, s⟩ => by
  simp only [opposite, resolve, Prod.mk.injEq, true_and]
  revert s; decide

/-- The arcs outside `c` stop exactly at the slots of `c`. -/
theorem isStopAt_outside (π : Fin D.numCrossings → Fin 3) (c : Fin D.numCrossings) :
    IsStopAt (D.resolve π) (fun x => if x.1 = c then x else D.resolve π x)
      (fun s : Fin 4 => (c, s)) where
  kept _ := if_pos rfl
  other x hx := if_neg fun h => hx ⟨x.2, Prod.ext h.symm rfl⟩
  map_kept s := ⟨pairing (π c) s, rfl⟩

/-- Arcs outside `c` lie on circles of every resolution that differs only at `c`. -/
theorem outsideSetoid_le (π : Fin D.numCrossings → Fin 3) (c : Fin D.numCrossings) (j : Fin 3) :
    D.outsideSetoid π c ≤ generatedSetoid D.edge (D.resolve (Function.update π c j)) := by
  refine Setoid.eqvGen_le ?_
  rintro x y (rfl | rfl)
  · exact .rel _ _ (Or.inl rfl)
  · by_cases h : x.1 = c
    · simp only [h, if_true]; exact .refl _
    · exact .rel _ _ (Or.inr (by simp [resolve, h]))

/-- A relation that holds the arcs outside `c` and the pairs of `j` at `c` holds the resolution
by `j` at `c`. -/
theorem le_of_outsideSetoid_le {π : Fin D.numCrossings → Fin 3} {c : Fin D.numCrossings} {j : Fin 3}
    {S : Setoid (Fin D.numCrossings × Fin 4)} (hS : D.outsideSetoid π c ≤ S)
    (hs : ∀ s, S (c, s) (c, pairing j s)) :
    generatedSetoid D.edge (D.resolve (Function.update π c j)) ≤ S := by
  refine Setoid.eqvGen_le ?_
  rintro x y (rfl | rfl)
  · exact hS (.rel _ _ (Or.inl rfl))
  · obtain ⟨d, s⟩ := x
    by_cases h : d = c
    · subst h; simpa [resolve] using hs s
    · simpa [resolve, h] using hS (.rel _ _ (Or.inr rfl) :
        D.outsideSetoid π c (d, s) (if d = c then (d, s) else D.resolve π (d, s)))

/-- The arcs outside `c` do not depend on the resolution at `c`. -/
theorem outsideSetoid_update (π : Fin D.numCrossings → Fin 3) (c : Fin D.numCrossings) (j : Fin 3) :
    D.outsideSetoid (Function.update π c j) c = D.outsideSetoid π c := by
  unfold outsideSetoid
  congr 1
  funext x
  by_cases h : x.1 = c <;> simp [resolve, h]

/-- At each crossing one of the pairings joins the ends of the arcs outside, and it has one circle
more than each of the two others. -/
theorem exists_resolveCircles_update (π : Fin D.numCrossings → Fin 3) (c : Fin D.numCrossings) :
    ∃ i, (∀ s, D.outsideSetoid π c (c, s) (c, pairing i s)) ∧
      ∀ j, j ≠ i → D.resolveCircles (Function.update π c j) + 1 =
        D.resolveCircles (Function.update π c i) := by
  classical
  set g := fun x => if x.1 = c then x else D.resolve π x with hg
  set R := D.outsideSetoid π c
  set m := Nat.card (Quotient R)
  have mate : ∀ s, ∃! t, t ≠ s ∧ R (c, s) (c, t) :=
    (D.isStopAt_outside π c).existsUnique_exit (Prod.mk_right_injective c) D.edge_edge D.edge_ne
      (D.resolve_involutive π) (D.resolve_ne π)
  choose μ hμ hμu using mate
  have hinv : ∀ s, μ (μ s) = s := fun s =>
    (hμu (μ s) s ⟨(hμ s).1.symm, R.symm' (hμ s).2⟩).symm
  obtain ⟨i, hi⟩ : ∃ i, pairing i = μ := by
    have h0 : ∀ k : Fin 4, k ≠ 0 → ∃ i, pairing i 0 = k := by decide
    have h1 : ∀ i s t, s ≠ 0 → s ≠ pairing i 0 → t ≠ s → t ≠ 0 → t ≠ pairing i 0 →
        pairing i s = t := by decide
    have h2 : ∀ i, pairing i (pairing i 0) = 0 := by decide
    obtain ⟨i, hi⟩ := h0 (μ 0) (hμ 0).1
    refine ⟨i, funext fun s => ?_⟩
    by_cases hs : s = 0
    · rw [hs, hi]
    by_cases hs' : s = pairing i 0
    · rw [hs', h2, hi, hinv]
    refine h1 i s (μ s) hs hs' (hμ s).1 (fun h => hs' ?_) (fun h => hs ?_)
    · rw [hi, ← h, hinv]
    · rw [← hinv s, h, hi, hinv]
  have hle := D.outsideSetoid_le π c
  have heq : D.resolveCircles (Function.update π c i) = m :=
    congrArg (fun S : Setoid _ => Nat.card (Quotient S))
      ((D.le_of_outsideSetoid_le le_rfl fun s => hi ▸ (hμ s).2).antisymm (hle i))
  refine ⟨i, fun s => hi ▸ (hμ s).2, fun j hj => ?_⟩
  rw [heq]
  set S := generatedSetoid D.edge (D.resolve (Function.update π c j))
  have hrel : S (c, 0) (c, pairing j 0) := .rel _ _ (Or.inr (by simp [resolve]))
  have h1 : Nat.card (Quotient S) < m := by
    refine Setoid.card_quotient_lt_of_rel (hle j) (fun h => hj ?_) hrel
    have hμ0 : pairing j 0 = pairing i 0 := hi ▸ hμu 0 _ ⟨pairing_ne j 0, h⟩
    have hinj : ∀ a b, pairing a 0 = pairing b 0 → a = b := by decide
    exact hinj _ _ hμ0
  set T := R ⊔ Relation.EqvGen.setoid fun x y => x = (c, 0) ∧ y = (c, pairing j 0)
  have hT : ∀ s, T (c, 0) (c, s) := by
    have hp : T (c, 0) (c, pairing j 0) :=
      (le_sup_right : _ ≤ T) (Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩)
    have hm : ∀ s, T (c, s) (c, pairing i s) := fun s => (le_sup_left : R ≤ T) (hi ▸ (hμ s).2)
    intro s
    have : ∀ i j s, j ≠ i → s = 0 ∨ s = pairing i 0 ∨ s = pairing j 0 ∨
        s = pairing i (pairing j 0) := by decide
    rcases this i j s hj with rfl | rfl | rfl | rfl
    exacts [T.refl' _, hm 0, hp, T.trans' hp (hm _)]
  have h2 := Setoid.card_quotient_le_add_one (R := R) (R' := S) (c, 0) (c, pairing j 0)
    (D.le_of_outsideSetoid_le le_sup_left fun s => T.trans' (T.symm' (hT s)) (hT _))
  change Nat.card (Quotient S) + 1 = m
  omega

/-- The relation that the three resolutions at `c` share. -/
theorem resolveCircles_update_sum (π : Fin D.numCrossings → Fin 3) (c : Fin D.numCrossings) :
    ∑ j, (-2 : ℤ) ^ D.resolveCircles (Function.update π c j) = 0 := by
  obtain ⟨i, -, hi⟩ := D.exists_resolveCircles_update π c
  rw [← Finset.add_sum_erase univ _ (mem_univ i)]
  have h3 : ∀ j ∈ univ.erase i, (-2 : ℤ) ^ D.resolveCircles (Function.update π c j) =
      (-2) ^ (D.resolveCircles (Function.update π c i) - 1) := fun j hj => by
    rw [← hi j (ne_of_mem_erase hj)]; simp
  rw [sum_congr rfl h3, sum_const, card_erase_of_mem (mem_univ i)]
  obtain ⟨j, hj⟩ := exists_ne i
  rw [← hi j hj]
  simp [pow_succ]
  ring

/-- With `-2` for every circle, the sum over the smoothings of the crossings in `S` is, up to
sign, the term in which these crossings go straight through. -/
theorem sum_powerset_neg_two_pow_resolveCircles (S : Finset (Fin D.numCrossings)) :
    ∀ π : Fin D.numCrossings → Fin 3,
      ∑ B ∈ S.powerset, (-2 : ℤ) ^ D.resolveCircles
          (fun c => if c ∈ S then if c ∈ B then 1 else 0 else π c) =
        (-1) ^ S.card * (-2) ^ D.resolveCircles fun c => if c ∈ S then 2 else π c := by
  induction S using Finset.induction with
  | empty => simp
  | @insert c S hc ih =>
    intro π
    have e : (fun d => if d ∈ insert c S then (2 : Fin 3) else π d) =
        fun d => if d ∈ S then 2 else Function.update π c 2 d := funext fun d => by
      by_cases h : d = c <;> simp [h, hc]
    rw [sum_powerset_insert hc, ← sum_add_distrib, card_insert_of_notMem hc, pow_succ', e,
      mul_assoc, ← ih (Function.update π c 2), mul_sum]
    refine sum_congr rfl fun B hB => ?_
    have hcB : c ∉ B := fun h => hc (mem_powerset.1 hB h)
    set p := fun d => if d ∈ S then if d ∈ B then (1 : Fin 3) else 0 else π d
    have e0 : (fun d => if d ∈ insert c S then if d ∈ B then (1 : Fin 3) else 0 else π d) =
        Function.update p c 0 := funext fun d => by by_cases h : d = c <;> simp [p, h, hcB]
    have e1 : (fun d => if d ∈ insert c S then if d ∈ insert c B then (1 : Fin 3) else 0 else π d) =
        Function.update p c 1 := funext fun d => by by_cases h : d = c <;> simp [p, h]
    have e2 : (fun d => if d ∈ S then if d ∈ B then (1 : Fin 3) else 0
        else Function.update π c 2 d) = Function.update p c 2 := funext fun d => by
      by_cases h : d = c <;> simp [p, h, hc]
    have h := D.resolveCircles_update_sum p c
    rw [Fin.sum_univ_three, ← e0, ← e1, ← e2] at h
    linarith

/-- The circles of a state as those of a resolution. -/
theorem stateCircles_eq_resolveCircles (B : Finset (Fin D.numCrossings)) :
    D.stateCircles B =
      D.resolveCircles (fun c => if c ∈ B then 1 else 0) + D.numFreeCircles := by
  rw [stateCircles_eq, resolveCircles]
  have hB : D.smoothPartner B = D.resolve fun c => if c ∈ B then 1 else 0 := funext fun x => by
    by_cases h : x.1 ∈ B <;> simp [resolve, pairing, smoothPartner, h]
  rw [stateSetoid, hB]

/-- The components as the circles of straight passage everywhere. -/
theorem numComponents_eq_resolveCircles :
    D.numComponents = D.resolveCircles (fun _ => 2) + D.numFreeCircles := by
  rw [numComponents, resolveCircles, resolve_const_two,
    numClassesUnder_eq_card_quotient D.edge_injective D.opposite_involutive.injective]

/-- With `-2` for every circle, the sum over the states is, up to the sign `(-1) ^ n`, the term
of the components. -/
theorem sum_neg_two_pow_stateCircles :
    ∑ B : Finset (Fin D.numCrossings), (-2 : ℤ) ^ D.stateCircles B =
      (-1) ^ D.numCrossings * (-2) ^ D.numComponents := by
  classical
  have h := D.sum_powerset_neg_two_pow_resolveCircles univ (fun _ => 2)
  simp only [powerset_univ, card_univ, Fintype.card_fin, mem_univ, if_true] at h
  simp_rw [D.stateCircles_eq_resolveCircles, D.numComponents_eq_resolveCircles, pow_add,
    ← sum_mul, h]
  ring

/-- With `-2` for every circle, the sum over the states in which `c` is smoothed by `B` is, up
to sign, the term in which only `c` is so smoothed and the other crossings go straight through. -/
theorem sum_filter_mem_neg_two_pow_stateCircles (c : Fin D.numCrossings) :
    ∑ B ∈ (univ : Finset (Finset (Fin D.numCrossings))).filter (c ∈ ·),
        (-2 : ℤ) ^ D.stateCircles B =
      (-1) ^ (D.numCrossings - 1) *
        (-2) ^ (D.resolveCircles (Function.update (fun _ => 2) c 1) + D.numFreeCircles) := by
  classical
  have h := D.sum_powerset_neg_two_pow_resolveCircles (univ.erase c) (fun _ => 1)
  rw [card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin,
    show (fun d => if d ∈ univ.erase c then (2 : Fin 3) else 1) =
      Function.update (fun _ => 2) c 1 from funext fun d => by
        by_cases h : d = c <;> simp [h]] at h
  rw [pow_add, ← mul_assoc, ← h, sum_mul]
  refine sum_nbij' (fun B => B.erase c) (insert c) (fun B _ => ?_) (fun B _ => by simp)
    (fun B hB => insert_erase (by simpa using hB)) (fun B hB => erase_insert fun hc => by
      simpa using (mem_powerset.1 hB) hc) fun B hB => ?_
  · exact mem_powerset.2 (erase_subset_erase _ (subset_univ B))
  · rw [D.stateCircles_eq_resolveCircles, pow_add]
    congr
    funext d
    by_cases h : d = c <;> simp_all

/-- If only `c` is smoothed and two components meet there, they become one. -/
theorem resolveCircles_update_add_one_of_not_rel {c : Fin D.numCrossings}
    (hc : ¬ generatedSetoid D.edge D.opposite (c, 0) (c, 1)) :
    D.resolveCircles (Function.update (fun _ => 2) c 1) + 1 = D.resolveCircles fun _ => 2 := by
  obtain ⟨i, hi, hm⟩ := D.exists_resolveCircles_update (fun _ => 2) c
  have hle : D.outsideSetoid (fun _ => 2) c ≤ generatedSetoid D.edge D.opposite := by
    have := (D.isStopAt_outside (fun _ => 2) c).le (f := D.edge)
    rw [resolve_const_two] at this
    simpa only [outsideSetoid, resolve_const_two] using this
  obtain rfl : i = 2 := by
    by_contra h2
    refine hc ?_
    have h0 := hle (hi 0)
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact h0
    · exact .trans _ _ _ h0 (.rel _ _ (Or.inr (by simp [opposite, pairing])))
  simpa [Function.update_eq_self] using hm 1 (by decide)

end UnorientedDiagram

namespace LinkDiagram

variable (D : LinkDiagram)

/-- If only `c` is smoothed and a component crosses itself there, the smoothing along the
orientation cuts it in two and the other one keeps the number of components. -/
theorem resolveCircles_update_of_rel {c : Fin D.numCrossings}
    (hc : generatedSetoid D.edge D.opposite (c, 0) (c, 1)) :
    D.resolveCircles (Function.update (fun _ => 2) c 1) =
      D.resolveCircles (fun _ => 2) + if D.isPositive c then 0 else 1 := by
  obtain ⟨i, hi, hm⟩ := D.exists_resolveCircles_update (fun _ => 2) c
  have H := D.isStopAt_outside (fun _ => 2) c
  have uniq := H.existsUnique_exit (f := D.edge) (Prod.mk_right_injective c) D.edge_edge
    D.edge_ne (D.resolve_involutive _) (D.resolve_ne _) 0
  have h2 : i ≠ 2 := by
    rintro rfl
    have hle : generatedSetoid D.edge D.opposite ≤ D.outsideSetoid (fun _ => 2) c := by
      refine Setoid.eqvGen_le ?_
      rintro ⟨d, s⟩ y (rfl | rfl)
      · exact .rel _ _ (Or.inl rfl)
      · rw [← UnorientedDiagram.resolve_const_two]
        by_cases h : d = c
        · subst h; exact hi s
        · exact .rel _ _ (Or.inr (by simp [h]))
    exact absurd (uniq.unique ⟨by decide, hle hc⟩ ⟨UnorientedDiagram.pairing_ne _ _, hi 0⟩) (by decide)
  have hcol := H.colour_exit (f := D.edge) (col := D.isOutgoing) (Prod.mk_right_injective c)
    D.edge_edge D.edge_ne (D.resolve_involutive _) (D.resolve_ne _) D.isOutgoing_edge
    (fun x => by rw [UnorientedDiagram.resolve_const_two]; exact D.isOutgoing_opposite x)
    (UnorientedDiagram.pairing_ne i 0) (hi 0)
  obtain rfl : i = if D.isPositive c then 0 else 1 := by
    simp only [isOutgoing] at hcol
    generalize D.isPositive c = p at hcol ⊢
    clear hi hm
    revert hcol h2 i p
    decide
  have h := hm 2 (Ne.symm h2)
  rw [Function.update_eq_self] at h
  cases hp : D.isPositive c
  · simp [hp] at h ⊢
    omega
  · have h' := hm 1 (by simp [hp])
    simp [hp] at h h' ⊢
    omega

end LinkDiagram

end Canon
