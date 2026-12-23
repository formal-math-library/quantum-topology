import Canon.Other.Proofs.Knot.Diagram.Reidemeister
import Canon.Other.Proofs.Knot.Virtual.Basic
import Canon.Other.Proofs.Lemmas.Knot.GaussCircles

/-!
# Moves of diagrams and moves of their Gauss diagrams

A Reidemeister move of oriented codes induces a move of the Gauss diagrams, planar or not.
-/

namespace Canon

namespace GaussDiagram

variable (G : GaussDiagram)

private lemma disjoint_swap {α : Type*} [DecidableEq α] {w x y z : α} (h₁ : w ≠ y) (h₂ : w ≠ z)
    (h₃ : x ≠ y) (h₄ : x ≠ z) : (Equiv.swap w x).Disjoint (Equiv.swap y z) := by
  intro v
  by_cases hw : v = w
  · exact Or.inr (hw ▸ Equiv.swap_apply_of_ne_of_ne h₁ h₂)
  by_cases hx : v = x
  · exact Or.inr (hx ▸ Equiv.swap_apply_of_ne_of_ne h₃ h₄)
  exact Or.inl (Equiv.swap_apply_of_ne_of_ne hw hx)

lemma triangleSwap_involutive {a b c : Fin G.numArrows}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Function.Involutive (G.triangleSwap a b c) := fun x => by
  have hAB : Commute (Equiv.swap (a, true) (b, true)) (Equiv.swap (a, false) (c, true)) :=
    (disjoint_swap (by simp) (by simp [hac]) (by simp) (by simp [hbc])).commute
  have hABC : Commute (Equiv.swap (a, true) (b, true) * Equiv.swap (a, false) (c, true))
      (Equiv.swap (b, false) (c, false)) := by
    refine Commute.mul_left (disjoint_swap ?_ ?_ ?_ ?_).commute (disjoint_swap ?_ ?_ ?_ ?_).commute
      <;> simp [hab, hac, hbc, hbc.symm]
  have hA : ∀ p q : Fin G.numArrows × Bool, Equiv.swap p q * Equiv.swap p q = 1 := Equiv.swap_mul_self
  have h : G.triangleSwap a b c * G.triangleSwap a b c = 1 := by
    rw [GaussDiagram.triangleSwap, hABC.symm.mul_mul_mul_comm, hAB.symm.mul_mul_mul_comm,
      hA, hA, hA, one_mul, one_mul]
  have h' := Equiv.Perm.ext_iff.1 h x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at h'
  exact h'

/-- A third move keeps the number of circles, and joins no two of them. -/
theorem IsThirdMove.numCircles_eq {G G' : GaussDiagram} (h : G.IsThirdMove G') :
    G.numCircles = G'.numCircles := by
  obtain ⟨p, q, r, hpq, hqr, hpr, -, -, -, -, -, -, -, -, hiso⟩ := h
  refine (numCircles_congr (G' := { G with
    next := G.triangleSwap p q r * G.next * G.triangleSwap p q r })
    (G.triangleSwap p q r) (fun x => ?_) rfl).trans hiso.numCircles_eq
  show G.triangleSwap p q r (G.next (G.triangleSwap p q r (G.triangleSwap p q r x))) = _
  rw [G.triangleSwap_involutive hpq hqr hpr]

/-- Virtual equivalence keeps the number of circles. -/
theorem IsVirtuallyEquivalent.numCircles_eq {G G' : GaussDiagram}
    (h : G.IsVirtuallyEquivalent G') : G.numCircles = G'.numCircles := by
  induction h with
  | rel G G' hr =>
    rcases hr with hr | ⟨_, _, _, he⟩ | ⟨_, _, _, _, _, _, he⟩ | hr
    · exact hr.numCircles_eq
    · exact he.1.symm
    · exact he.1.symm
    · exact hr.numCircles_eq
  | refl G => rfl
  | symm G G' _ ih => exact ih.symm
  | trans G G' G'' _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end GaussDiagram

namespace LinkDiagram

variable {D D' : LinkDiagram}

private lemma exists_first_return (S : Finset (Fin D.numCrossings))
    {p : Fin D.numCrossings × Bool} (hp : p.1 ∉ S) :
    ∃ k : ℕ, 0 < k ∧ (D.gaussDiagram.next^[k] p).1 ∉ S ∧
      ∀ j : ℕ, 0 < j → j < k → (D.gaussDiagram.next^[j] p).1 ∈ S := by
  classical
  have hex : ∃ k : ℕ, 0 < k ∧ (D.gaussDiagram.next^[k] p).1 ∉ S := by
    refine ⟨orderOf D.gaussDiagram.next, orderOf_pos _, ?_⟩
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
    exact hp
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j hj hjk => ?_⟩
  by_contra h
  exact Nat.find_min hex hjk ⟨hj, h⟩

/-- Going straight through erased crossings from a slot leads only to the slots met along the
circle of the Gauss diagram up to the next crossing that stays. -/
private lemma eq_of_mem_closure (S : Finset (Fin D.numCrossings))
    {p q : Fin D.numCrossings × Bool} {k : ℕ} (hk : 0 < k) (hp : p.1 ∉ S)
    (hk' : (D.gaussDiagram.next^[k] p).1 ∉ S)
    (hj : ∀ j : ℕ, 0 < j → j < k → (D.gaussDiagram.next^[j] p).1 ∈ S)
    (hq : q.1 ∉ S)
    (h : (q.1, D.inSlot q.1 q.2) ∈
      closureUnder D.edge (D.passThrough S) (p.1, D.outSlot p.1 p.2)) :
    D.gaussDiagram.next^[k] p = q := by
  let f : ℕ → Fin D.numCrossings × Bool := fun j => D.gaussDiagram.next^[j] p
  have f0 : f 0 = p := rfl
  have edge_out : ∀ v, D.edge (v.1, D.outSlot v.1 v.2) =
      ((D.gaussDiagram.next v).1, D.inSlot (D.gaussDiagram.next v).1 (D.gaussDiagram.next v).2) :=
    fun v => D.edge_outSlot v.1 v.2
  have fsucc : ∀ j, D.gaussDiagram.next (f j) = f (j + 1) := fun j =>
    (Function.iterate_succ_apply' _ _ _).symm
  let C : Set (Fin D.numCrossings × Fin 4) :=
    {x | ∃ j, (j < k ∧ x = ((f j).1, D.outSlot (f j).1 (f j).2)) ∨
      (0 < j ∧ j ≤ k ∧ x = ((f j).1, D.inSlot (f j).1 (f j).2))}
  have hedge : ∀ x ∈ C, D.edge x ∈ C := by
    rintro x ⟨j, ⟨hjk, rfl⟩ | ⟨hj0, hjk, rfl⟩⟩
    · exact ⟨j + 1, Or.inr ⟨by omega, hjk, (edge_out (f j)).trans
        (congrArg (fun v : Fin D.numCrossings × Bool => (v.1, D.inSlot v.1 v.2)) (fsucc j))⟩⟩
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      refine ⟨i, Or.inl ⟨by omega, ?_⟩⟩
      have := congrArg D.edge (edge_out (f i))
      rw [D.edge_edge, fsucc] at this
      exact this.symm
  have hpass : ∀ x ∈ C, D.passThrough S x ∈ C := by
    rintro x ⟨j, ⟨hjk, rfl⟩ | ⟨hj0, hjk, rfl⟩⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [UnorientedDiagram.passThrough, if_neg (by exact hp)]
        exact ⟨0, Or.inl ⟨hk, rfl⟩⟩
      · rw [UnorientedDiagram.passThrough, if_pos (by exact hj j hj0 hjk)]
        exact ⟨j, Or.inr ⟨hj0, hjk.le, D.opposite_outSlot _ _⟩⟩
    · rcases hjk.eq_or_lt with rfl | hjk'
      · rw [UnorientedDiagram.passThrough, if_neg (by exact hk')]
        exact ⟨j, Or.inr ⟨hj0, le_rfl, rfl⟩⟩
      · rw [UnorientedDiagram.passThrough, if_pos (by exact hj j hj0 hjk')]
        exact ⟨j, Or.inl ⟨hjk', by rw [← D.opposite_outSlot, D.opposite_involutive]⟩⟩
  have hC : ∀ m : ℕ, ∀ x ∈ ((fun T : Finset _ => T ∪ T.image D.edge ∪
      T.image (D.passThrough S))^[m] {(p.1, D.outSlot p.1 p.2)}), x ∈ C := by
    intro m
    induction m with
    | zero =>
      intro x hx
      obtain rfl := Finset.mem_singleton.1 hx
      exact ⟨0, Or.inl ⟨hk, rfl⟩⟩
    | succ m ih =>
      intro x hx
      rw [Function.iterate_succ_apply'] at hx
      simp only [Finset.mem_union, Finset.mem_image] at hx
      rcases hx with (hx | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
      · exact ih x hx
      · exact hedge y (ih y hy)
      · exact hpass y (ih y hy)
  have same : ∀ (v w : Fin D.numCrossings × Bool) (sv sw : Fin 4),
      (v.1, sv) = (w.1, sw) → D.visitOfSlot (v.1, sv) = D.visitOfSlot (w.1, sw) :=
    fun _ _ _ _ h => congrArg _ h
  obtain ⟨j, ⟨hjk, he⟩ | ⟨hj0, hjk, he⟩⟩ := hC _ _ h
  · have h1 := congrArg D.isOutgoing he
    rw [D.isOutgoing_inSlot, D.isOutgoing_outSlot] at h1
    cases h1
  · have h1 := same _ _ _ _ he
    rw [D.visitOfSlot_inSlot, D.visitOfSlot_inSlot] at h1
    have h2 : j = k := by
      by_contra hne
      exact hq ((congrArg Prod.fst h1) ▸ hj j hj0 (lt_of_le_of_ne hjk hne))
    exact h2 ▸ h1.symm

/-- Erasing crossings of a code erases arrows of its Gauss diagram. -/
theorem isErasure_gaussDiagram {S : Finset (Fin D.numCrossings)}
    {e : Fin D'.numCrossings → Fin D.numCrossings}
    (h : D.IsErasure S D'.toUnorientedDiagram e)
    (hs : ∀ x, D'.isPositive x = D.isPositive (e x)) :
    D.gaussDiagram.IsErasure D'.gaussDiagram S := by
  obtain ⟨he, hr, hcl, hn⟩ := h
  refine ⟨by rw [D.numCircles_gaussDiagram, D'.numCircles_gaussDiagram, hn], ⟨e, he⟩, hr, hs,
    fun (x : Fin D'.numCrossings × Bool) => ?_⟩
  have hmem : ∀ y, e y ∉ S := fun y => (hr _).1 ⟨y, rfl⟩
  obtain ⟨k, hk, hk', hj⟩ := exists_first_return (D := D) S (p := Prod.map e id x) (hmem x.1)
  refine ⟨k, hk, ?_, hj⟩
  have hout : ∀ v : Fin D'.numCrossings × Bool,
      D'.outSlot v.1 v.2 = D.outSlot (e v.1) v.2 ∧ D'.inSlot v.1 v.2 = D.inSlot (e v.1) v.2 := by
    intro v
    exact ⟨by simp [outSlot, hs], by simp [inSlot, hs]⟩
  have h1 := hcl (x.1, D'.outSlot x.1 x.2)
  rw [show D'.edge ((x : Fin D'.numCrossings × Bool).1, D'.outSlot x.1 x.2) = _ from
    D'.edge_outSlot x.1 x.2] at h1
  refine eq_of_mem_closure S hk (hmem x.1) hk' hj (hmem _) ?_
  show (e (D'.gaussDiagram.next x).1, D.inSlot (e (D'.gaussDiagram.next x).1)
    (D'.gaussDiagram.next x).2) ∈
      closureUnder D.edge (D.passThrough S) (e x.1, D.outSlot (e x.1) x.2)
  rw [← (hout (D'.gaussDiagram.next x)).2, ← (hout x).1]
  exact h1

private lemma next_visitOfSlot {x y : Fin D.numCrossings × Fin 4} (h : D.edge x = y)
    (ho : D.isOutgoing x = true) :
    D.gaussDiagram.next (D.visitOfSlot x) = D.visitOfSlot y := by
  have hx := D.eq_slot_of_isOutgoing x
  rw [ho, if_pos rfl] at hx
  rw [← h]
  exact (congrArg (fun z => D.visitOfSlot (D.edge z)) hx).symm

private lemma next_visitOfSlot_cases {x y : Fin D.numCrossings × Fin 4} (h : D.edge x = y) :
    (D.isOutgoing x = true ∧ D.isOutgoing y = false ∧
      D.gaussDiagram.next (D.visitOfSlot x) = D.visitOfSlot y) ∨
    (D.isOutgoing x = false ∧ D.isOutgoing y = true ∧
      D.gaussDiagram.next (D.visitOfSlot y) = D.visitOfSlot x) := by
  have h2 : D.isOutgoing y = !D.isOutgoing x := h ▸ D.edge_outgoing x
  cases ho : D.isOutgoing x
  · rw [ho] at h2
    exact Or.inr ⟨rfl, h2, next_visitOfSlot (h ▸ D.edge_edge x) h2⟩
  · rw [ho] at h2
    exact Or.inl ⟨rfl, h2, next_visitOfSlot h ho⟩

/-- A first Reidemeister move gives a first move of Gauss diagrams. -/
theorem isFirstMove_gaussDiagram (h : D.IsReidemeisterOne D') :
    D.gaussDiagram.IsFirstMove D'.gaussDiagram := by
  obtain ⟨c, s, e, hk, he, hs⟩ := h
  rcases next_visitOfSlot_cases hk with ⟨-, -, hn⟩ | ⟨-, -, hn⟩
  · refine ⟨c, (D.visitOfSlot (c, s)).2, hn.trans ?_, isErasure_gaussDiagram he hs⟩
    fin_cases s <;> rfl
  · refine ⟨c, (D.visitOfSlot (c, s + 1)).2, hn.trans ?_, isErasure_gaussDiagram he hs⟩
    fin_cases s <;> rfl

private lemma bigon_values : ∀ (p q : Bool) (s t : Fin 4), (s : ℕ) % 2 = (t : ℕ) % 2 →
    ![false, q, true, !q] t = !(![false, p, true, !p] s) →
    ![false, q, true, !q] (t + 1) = !(![false, p, true, !p] (s + 3)) →
    p ≠ q ∧ ![false, true, false, true] (t + 1) = ![false, true, false, true] (s + 3) ∧
      ![false, true, false, true] t = ![false, true, false, true] s ∧
      ![false, true, false, true] (s + 3) = !(![false, true, false, true] s) := by
  decide

/-- A second Reidemeister move gives a second move of Gauss diagrams. -/
theorem isSecondMove_gaussDiagram (h : D.IsReidemeisterTwo D') :
    D.gaussDiagram.IsSecondMove D'.gaussDiagram := by
  obtain ⟨c, d, s, t, e, ⟨hcd, h1, h2, hst⟩, he, hs⟩ := h
  have o1 : D.isOutgoing (d, t) = !D.isOutgoing (c, s) := h1 ▸ D.edge_outgoing (c, s)
  have o2 : D.isOutgoing (d, t + 1) = !D.isOutgoing (c, s + 3) :=
    h2 ▸ D.edge_outgoing (c, s + 3)
  obtain ⟨hne, v2, v1, v3⟩ := bigon_values _ _ s t hst o1 o2
  have hd : D.visitOfSlot (d, t) = (d, ![false, true, false, true] s) := Prod.ext rfl v1
  have hd' : D.visitOfSlot (d, t + 1) = (d, !(![false, true, false, true] s)) :=
    Prod.ext rfl (v2.trans v3)
  have hc' : D.visitOfSlot (c, s + 3) = (c, !(![false, true, false, true] s)) :=
    Prod.ext rfl v3
  have a1 : D.gaussDiagram.AreAdjacent (c, ![false, true, false, true] s)
      (d, ![false, true, false, true] s) := by
    rcases next_visitOfSlot_cases h1 with ⟨-, -, hn⟩ | ⟨-, -, hn⟩
    · rw [hd] at hn; exact Or.inl hn
    · rw [hd] at hn; exact Or.inr hn
  have a2 : D.gaussDiagram.AreAdjacent (c, !(![false, true, false, true] s))
      (d, !(![false, true, false, true] s)) := by
    rcases next_visitOfSlot_cases h2 with ⟨-, -, hn⟩ | ⟨-, -, hn⟩
    · rw [hc', hd'] at hn; exact Or.inl hn
    · rw [hc', hd'] at hn; exact Or.inr hn
  refine ⟨c, d, hcd, hne, ?_, ?_, isErasure_gaussDiagram he hs⟩
  · cases hv : ![false, true, false, true] s <;> rw [hv] at a1 a2
    · exact a2
    · exact a1
  · cases hv : ![false, true, false, true] s <;> rw [hv] at a1 a2
    · exact a1
    · exact a2

open Equiv (swap)

private lemma slot_cases : ∀ p s : Fin 4, s = p ∨ s = p + 2 ∨
    (s ≠ p ∧ s ≠ p + 2 ∧
      ![false, true, false, true] s = !(![false, true, false, true] p)) := by
  decide

private lemma slot_add_two : ∀ (p : Bool) (s : Fin 4),
    ![false, true, false, true] (s + 2) = ![false, true, false, true] s ∧
      ![false, p, true, !p] (s + 2) = !(![false, p, true, !p] s) ∧ s + 2 + 2 = s ∧ s + 2 ≠ s := by
  decide

/-- On one strand of a slide the two slot swaps induce the swap of the two visits and keep the
directions. -/
theorem pairSwap_spec {c d : Fin D.numCrossings} (hcd : c ≠ d) (p q : Fin 4)
    (ho : D.isOutgoing (d, q) = !D.isOutgoing (c, p)) (z : Fin D.numCrossings × Fin 4) :
    D.visitOfSlot ((swap (c, p + 2) (d, q) * swap (c, p) (d, q + 2)) z) =
        swap (D.visitOfSlot (c, p)) (D.visitOfSlot (d, q)) (D.visitOfSlot z) ∧
      D.isOutgoing ((swap (c, p + 2) (d, q) * swap (c, p) (d, q + 2)) z) = D.isOutgoing z := by
  obtain ⟨x, r⟩ := z
  rw [Equiv.Perm.mul_apply]
  have v2 : ∀ (y : Fin D.numCrossings) (k : Fin 4),
      D.visitOfSlot (y, k + 2) = D.visitOfSlot (y, k) :=
    fun y k => Prod.ext rfl (slot_add_two (D.isPositive y) k).1
  have o2 : ∀ (y : Fin D.numCrossings) (k : Fin 4),
      D.isOutgoing (y, k + 2) = !D.isOutgoing (y, k) :=
    fun y k => (slot_add_two (D.isPositive y) k).2.1
  have hne : ∀ {i j : Fin 4}, ((c, i) : Fin D.numCrossings × Fin 4) ≠ (d, j) :=
    fun h => hcd (congrArg Prod.fst h)
  have hn2 : ∀ k : Fin 4, k + 2 ≠ k := fun k => (slot_add_two true k).2.2.2
  by_cases hxc : x = c
  · subst hxc
    rcases slot_cases p r with rfl | rfl | ⟨h1, h2, h3⟩
    · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne.symm
        (fun h => hn2 q (congrArg Prod.snd h)), v2, Equiv.swap_apply_left, o2, ho]
      simp
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hn2 p (congrArg Prod.snd h)) hne,
        Equiv.swap_apply_left, v2, Equiv.swap_apply_left, o2, ho]
      exact ⟨rfl, rfl⟩
    · have h5 : D.visitOfSlot (x, r) ≠ D.visitOfSlot (x, p) := fun h => by
        have h6 : (!(![false, true, false, true] p)) = ![false, true, false, true] p :=
          h3.symm.trans (congrArg Prod.snd h)
        revert h6
        cases ![false, true, false, true] p <;> decide
      rw [Equiv.swap_apply_of_ne_of_ne (fun h => h1 (congrArg Prod.snd h)) hne,
        Equiv.swap_apply_of_ne_of_ne (fun h => h2 (congrArg Prod.snd h)) hne,
        Equiv.swap_apply_of_ne_of_ne h5
          (fun h : D.visitOfSlot (x, r) = D.visitOfSlot (d, q) => hcd (congrArg Prod.fst h))]
      exact ⟨rfl, rfl⟩
  · have hxc' : ∀ {i j : Fin 4}, ((x, i) : Fin D.numCrossings × Fin 4) ≠ (c, j) :=
      fun h => hxc (congrArg Prod.fst h)
    have hv : D.visitOfSlot (x, r) ≠ D.visitOfSlot (c, p) :=
      fun h => hxc (congrArg Prod.fst h)
    by_cases hxd : x = d
    · subst hxd
      rcases slot_cases q r with rfl | rfl | ⟨h1, h2, h3⟩
      · rw [Equiv.swap_apply_of_ne_of_ne hxc' (fun h => hn2 r (congrArg Prod.snd h).symm),
          Equiv.swap_apply_right, v2, Equiv.swap_apply_right, o2, ho]
        exact ⟨rfl, rfl⟩
      · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne
          (fun h => hn2 p (congrArg Prod.snd h).symm) hne, v2, Equiv.swap_apply_right, o2, ho]
        simp
      · have h5 : D.visitOfSlot (x, r) ≠ D.visitOfSlot (x, q) := fun h => by
          have h6 : (!(![false, true, false, true] q)) = ![false, true, false, true] q :=
            h3.symm.trans (congrArg Prod.snd h)
          revert h6
          cases ![false, true, false, true] q <;> decide
        rw [Equiv.swap_apply_of_ne_of_ne hxc' (fun h => h2 (congrArg Prod.snd h)),
          Equiv.swap_apply_of_ne_of_ne hxc' (fun h => h1 (congrArg Prod.snd h)),
          Equiv.swap_apply_of_ne_of_ne hv h5]
        exact ⟨rfl, rfl⟩
    · have hxd' : ∀ {i j : Fin 4}, ((x, i) : Fin D.numCrossings × Fin 4) ≠ (d, j) :=
        fun h => hxd (congrArg Prod.fst h)
      rw [Equiv.swap_apply_of_ne_of_ne hxc' hxd', Equiv.swap_apply_of_ne_of_ne hxc' hxd',
        Equiv.swap_apply_of_ne_of_ne hv
          (fun h : D.visitOfSlot (x, r) = D.visitOfSlot (d, q) => hxd (congrArg Prod.fst h))]
      exact ⟨rfl, rfl⟩

private lemma gaussDiagram_next_apply (v : Fin D.numCrossings × Bool) :
    D.gaussDiagram.next v = D.visitOfSlot (D.edge (v.1, D.outSlot v.1 v.2)) := rfl

private lemma triangle_orders : ∀ (p q r : Bool) (s t u : Fin 4),
    (s : ℕ) % 2 = 1 → (t : ℕ) % 2 = 1 →
    ![false, q, true, !q] t = !(![false, p, true, !p] s) →
    ![false, r, true, !r] u = !(![false, q, true, !q] (t + 1)) →
    ![false, p, true, !p] (s + 3) = !(![false, r, true, !r] (u + 1)) →
    ![false, true, false, true] s = true ∧ ![false, true, false, true] t = true ∧
    ![false, true, false, true] (s + 3) = false ∧ ![false, true, false, true] (t + 1) = false ∧
    ![false, true, false, true] (u + 1) = !(![false, true, false, true] u) ∧
    (if ![false, true, false, true] u then
      (![false, q, true, !q] (t + 1) = ![false, p, true, !p] (s + 3) ↔ q = p) ∧
        ((!(![false, p, true, !p] s)) = ![false, q, true, !q] (t + 1) ↔ p = r)
    else
      (![false, p, true, !p] (s + 3) = ![false, q, true, !q] (t + 1) ↔ p = q) ∧
        (![false, p, true, !p] s = ![false, p, true, !p] (s + 3) ↔ q = r)) := by
  decide

/-- The swaps of a third move in the two cyclic orders of a triangle. -/
theorem triangleSwap_eq (G : GaussDiagram) {a b c : Fin G.numArrows}
    (hab : a ≠ b) (hca : c ≠ a) (x : Fin G.numArrows × Bool) :
    G.triangleSwap b a c x =
        swap (a, true) (b, true) (swap (b, false) (c, true) (swap (c, false) (a, false) x)) ∧
      G.triangleSwap a b c x =
        swap (a, true) (b, true) (swap (b, false) (c, false) (swap (c, true) (a, false) x)) := by
  have d1 : Equiv.Perm.Disjoint (swap (a, false) (c, true)) (swap (b, false) (c, false)) := by
    intro y
    by_cases h1 : y = (a, false)
    · subst h1
      exact Or.inr (Equiv.swap_apply_of_ne_of_ne (by simp [hab]) (by simp [hca.symm]))
    by_cases h2 : y = (c, true)
    · subst h2
      exact Or.inr (Equiv.swap_apply_of_ne_of_ne (by simp) (by simp))
    exact Or.inl (Equiv.swap_apply_of_ne_of_ne h1 h2)
  constructor
  · simp only [GaussDiagram.triangleSwap, Equiv.Perm.mul_apply]
    rw [Equiv.swap_comm (b, true), Equiv.swap_comm (a, false)]
  · simp only [GaussDiagram.triangleSwap, Equiv.Perm.mul_apply]
    have := congrArg (fun P : Equiv.Perm _ => P x) d1.commute.eq
    simp only [Equiv.Perm.mul_apply] at this
    rw [this, Equiv.swap_comm (c, true)]

/-- A third Reidemeister move gives a third move of Gauss diagrams. -/
theorem isThirdMove_gaussDiagram (h : D.IsReidemeisterThree D') :
    D.gaussDiagram.IsThirdMove D'.gaussDiagram := by
  obtain ⟨hfree, a, b, c, s, t, u, e, ⟨hab, hbc, hca, h1, h2, h3, hs, ht⟩, hsign, hedge⟩ := h
  have o1 : D.isOutgoing (b, t) = !D.isOutgoing (a, s) := h1 ▸ D.edge_outgoing (a, s)
  have o2 : D.isOutgoing (c, u) = !D.isOutgoing (b, t + 1) := h2 ▸ D.edge_outgoing (b, t + 1)
  have o3 : D.isOutgoing (a, s + 3) = !D.isOutgoing (c, u + 1) :=
    h3 ▸ D.edge_outgoing (c, u + 1)
  obtain ⟨vs, vt, vs3, vt1, vu1, hord⟩ := triangle_orders _ _ _ s t u hs ht o1 o2 o3
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin D.numCrossings × Bool), σ =
      swap (D.visitOfSlot (a, s)) (D.visitOfSlot (b, t)) *
        (swap (D.visitOfSlot (b, t + 1)) (D.visitOfSlot (c, u)) *
          swap (D.visitOfSlot (c, u + 1)) (D.visitOfSlot (a, s + 3))) := ⟨_, rfl⟩
  have hslide : ∀ z, D.visitOfSlot (D.triangleSlide a b c s t u z) = σ (D.visitOfSlot z) ∧
      D.isOutgoing (D.triangleSlide a b c s t u z) = D.isOutgoing z := by
    intro z
    obtain ⟨p1, p2⟩ := pairSwap_spec hca (u + 1) (s + 3) o3 z
    have e1 : s + 3 + 2 = s + 1 ∧ u + 1 + 2 = u + 3 ∧ t + 1 + 2 = t + 3 := by
      simp only [add_assoc]
      exact ⟨rfl, rfl, rfl⟩
    rw [e1.1, e1.2.1] at p1 p2
    obtain ⟨q1, q2⟩ := pairSwap_spec hbc (t + 1) u o2
      ((swap (c, u + 3) (a, s + 3) * swap (c, u + 1) (a, s + 1)) z)
    rw [e1.2.2] at q1 q2
    obtain ⟨r1, r2⟩ := pairSwap_spec hab s t o1
      ((swap (b, t + 3) (c, u) * swap (b, t + 1) (c, u + 2))
        ((swap (c, u + 3) (a, s + 3) * swap (c, u + 1) (a, s + 1)) z))
    rw [q1, p1] at r1
    rw [q2, p2] at r2
    rw [hσ, UnorientedDiagram.triangleSlide]
    simp only [Equiv.Perm.mul_apply] at r1 r2 ⊢
    exact ⟨r1, r2⟩
  have hout' : ∀ v : Fin D.numCrossings × Bool,
      D'.outSlot (e v.1) v.2 = D.outSlot v.1 v.2 := by
    intro v
    simp [outSlot, hsign]
  have hv' : ∀ z : Fin D.numCrossings × Fin 4,
      D'.visitOfSlot (Prod.map e id z) = Prod.map e id (D.visitOfSlot z) := fun z => rfl
  have hiso : ∀ y : Fin D.numCrossings × Bool,
      D'.gaussDiagram.next (Prod.map e id (σ y)) = Prod.map e id (σ (D.gaussDiagram.next y)) := by
    intro y
    obtain ⟨hz1, hz2⟩ := hslide (y.1, D.outSlot y.1 y.2)
    rw [D.isOutgoing_outSlot] at hz2
    rw [D.visitOfSlot_outSlot] at hz1
    have hz := D.eq_slot_of_isOutgoing (D.triangleSlide a b c s t u (y.1, D.outSlot y.1 y.2))
    rw [hz2, if_pos rfl] at hz
    have h4 : ((e (σ y).1), D'.outSlot (e (σ y).1) (σ y).2) =
        Prod.map e id (D.triangleSlide a b c s t u (y.1, D.outSlot y.1 y.2)) := by
      generalize D.triangleSlide a b c s t u (y.1, D.outSlot y.1 y.2) = w at hz hz1 ⊢
      rw [hout', ← hz1]
      exact (congrArg (Prod.map e id) hz).symm
    refine (gaussDiagram_next_apply (D := D') (Prod.map e id (σ y))).trans ?_
    rw [gaussDiagram_next_apply (D := D) y]
    refine (congrArg (fun z => D'.visitOfSlot (D'.edge z)) h4).trans ?_
    rw [← hedge, hv', (hslide _).1]
  have w1 : D.visitOfSlot (a, s) = (a, true) := Prod.ext rfl vs
  have w2 : D.visitOfSlot (b, t) = (b, true) := Prod.ext rfl vt
  have w3 : D.visitOfSlot (a, s + 3) = (a, false) := Prod.ext rfl vs3
  have w4 : D.visitOfSlot (b, t + 1) = (b, false) := Prod.ext rfl vt1
  rw [w1, w2, w3, w4] at hσ
  cases hu : ![false, true, false, true] u
  · have w5 : D.visitOfSlot (c, u) = (c, false) := Prod.ext rfl hu
    have w6 : D.visitOfSlot (c, u + 1) = (c, true) :=
      Prod.ext rfl (by show ![false, true, false, true] (u + 1) = true; rw [vu1, hu]; rfl)
    rw [w5, w6] at hσ
    rw [hu, if_neg Bool.false_ne_true] at hord
    have hT : ∀ x, D.gaussDiagram.triangleSwap a b c x = σ x := fun x => by
      rw [(triangleSwap_eq D.gaussDiagram hab hca x).2, hσ]; rfl
    refine ⟨a, b, c, hab, hbc, hca.symm, D.isOutgoing (a, s), D.isOutgoing (a, s + 3),
      D.isOutgoing (b, t + 1), ?_, ?_, ?_, hord.1, hord.2, hfree.symm, e, hsign, fun x => ?_⟩
    · rcases next_visitOfSlot_cases h1 with ⟨ho, -, hn⟩ | ⟨ho, -, hn⟩ <;>
        · rw [w1, w2] at hn; rw [ho]; exact hn
    · rcases next_visitOfSlot_cases h3 with ⟨-, ho, hn⟩ | ⟨-, ho, hn⟩ <;>
        · rw [w3, w6] at hn; rw [ho]; exact hn
    · rcases next_visitOfSlot_cases h2 with ⟨ho, -, hn⟩ | ⟨ho, -, hn⟩ <;>
        · rw [w4, w5] at hn; rw [ho]; exact hn
    · obtain ⟨y, rfl⟩ := σ.surjective x
      refine (hiso y).trans (congrArg (Prod.map e id) ?_)
      show σ (D.gaussDiagram.next y) = D.gaussDiagram.triangleSwap a b c
        (D.gaussDiagram.next (D.gaussDiagram.triangleSwap a b c (σ y)))
      have hinv : D.gaussDiagram.triangleSwap a b c (σ y) = y := by
        rw [← hT y]
        exact D.gaussDiagram.triangleSwap_involutive hab hbc hca.symm y
      rw [hinv, hT]
  · have w5 : D.visitOfSlot (c, u) = (c, true) := Prod.ext rfl hu
    have w6 : D.visitOfSlot (c, u + 1) = (c, false) :=
      Prod.ext rfl (by show ![false, true, false, true] (u + 1) = false; rw [vu1, hu]; rfl)
    rw [w5, w6] at hσ
    rw [hu, if_pos rfl] at hord
    have hT : ∀ x, D.gaussDiagram.triangleSwap b a c x = σ x := fun x => by
      rw [(triangleSwap_eq D.gaussDiagram hab hca x).1, hσ]; rfl
    refine ⟨b, a, c, hab.symm, hca.symm, hbc, !D.isOutgoing (a, s), D.isOutgoing (b, t + 1),
      D.isOutgoing (a, s + 3), ?_, ?_, ?_, hord.1, hord.2, hfree.symm, e, hsign, fun x => ?_⟩
    · rcases next_visitOfSlot_cases h1 with ⟨ho, -, hn⟩ | ⟨ho, -, hn⟩ <;>
        · rw [w1, w2] at hn; rw [ho]; exact hn
    · rcases next_visitOfSlot_cases h2 with ⟨ho, -, hn⟩ | ⟨ho, -, hn⟩ <;>
        · rw [w4, w5] at hn; rw [ho]; exact hn
    · rcases next_visitOfSlot_cases h3 with ⟨-, ho, hn⟩ | ⟨-, ho, hn⟩ <;>
        · rw [w3, w6] at hn; rw [ho]; exact hn
    · obtain ⟨y, rfl⟩ := σ.surjective x
      refine (hiso y).trans (congrArg (Prod.map e id) ?_)
      show σ (D.gaussDiagram.next y) = D.gaussDiagram.triangleSwap b a c
        (D.gaussDiagram.next (D.gaussDiagram.triangleSwap b a c (σ y)))
      have hinv : D.gaussDiagram.triangleSwap b a c (σ y) = y := by
        rw [← hT y]
        exact D.gaussDiagram.triangleSwap_involutive hab.symm hca.symm hbc y
      rw [hinv, hT]

/-- Isomorphic codes have isomorphic Gauss diagrams. -/
theorem isIso_gaussDiagram (h : D.IsIso D') : D.gaussDiagram.IsIso D'.gaussDiagram := by
  obtain ⟨hf, e, hs, he⟩ := h
  refine ⟨hf, e, hs, fun (x : Fin D.numCrossings × Bool) => ?_⟩
  refine (gaussDiagram_next_apply (D := D') (Prod.map e id x)).trans ?_
  have h1 : ((e x.1), D'.outSlot (e x.1) x.2) = Prod.map e id (x.1, D.outSlot x.1 x.2) := by
    simp [outSlot, hs]
  refine (congrArg (fun z => D'.visitOfSlot (D'.edge z)) h1).trans ?_
  rw [← he]
  rfl

/-- Codes joined by Reidemeister moves have virtually equivalent Gauss diagrams. -/
theorem isVirtuallyEquivalent_gaussDiagram (h : D.ReidemeisterEquiv D') :
    D.gaussDiagram.IsVirtuallyEquivalent D'.gaussDiagram := by
  induction h with
  | rel E E' hr =>
    rcases hr with hr | ⟨E₁, E₂, h₁, h₂, -, -, hm⟩
    · exact .rel _ _ (Or.inl (isIso_gaussDiagram hr))
    · have key : ∀ {F F' : LinkDiagram},
          F.IsReidemeisterOne F' ∨ F.IsReidemeisterTwo F' ∨ F.IsReidemeisterThree F' →
          F.gaussDiagram.IsVirtuallyEquivalent F'.gaussDiagram := fun hF => .rel _ _ <| by
        rcases hF with hF | hF | hF
        · exact Or.inr (Or.inl (isFirstMove_gaussDiagram hF))
        · exact Or.inr (Or.inr (Or.inl (isSecondMove_gaussDiagram hF)))
        · exact Or.inr (Or.inr (Or.inr (isThirdMove_gaussDiagram hF)))
      have mid : E₁.gaussDiagram.IsVirtuallyEquivalent E₂.gaussDiagram :=
        hm.elim key fun hF => .symm _ _ (key hF)
      exact .trans _ _ _ (.rel _ _ (Or.inl (isIso_gaussDiagram h₁)))
        (.trans _ _ _ mid (.symm _ _ (.rel _ _ (Or.inl (isIso_gaussDiagram h₂)))))
  | refl E => exact .refl _
  | symm E E' _ ih => exact .symm _ _ ih
  | trans E E' E'' _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

end LinkDiagram

end Canon
