import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Algebra
import Canon.Other.Proofs.Lemmas.Knot.ResolutionSum
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TangleStateSum.StackedBox

/-!
# State sums with boxes and straight crossings

A picture consists of crossings, further ends paired by `π₀` and a box, joined by an involution
`f`. In its state sum the crossings of a set `S` let their strands through and all others are
smoothed. A crossing fed by two neighbouring top ends of the box can be moved into the box, where
it becomes a combination of the identity and a cap-cup.
-/

noncomputable section

namespace Canon.BoxSum

open Finset CategoryTheory

variable {C Q P : Type*}

/-- The pairing of the slots by a choice of one of the three pairings at each crossing. -/
def slotPairing (σ : C → Fin 3) (x : C × Fin 4) : C × Fin 4 :=
  (x.1, UnorientedDiagram.pairing (σ x.1) x.2)

/-- The pairing of all points of a picture. -/
abbrev pairs (σ : C → Fin 3) (π₀ : Q → Q) (π : P → P) :
    ((C × Fin 4) ⊕ Q) ⊕ P → ((C × Fin 4) ⊕ Q) ⊕ P :=
  Sum.map (Sum.map (slotPairing σ) π₀) π

/-- The number of circles of a resolved picture. -/
def circles (f : ((C × Fin 4) ⊕ Q) ⊕ P → ((C × Fin 4) ⊕ Q) ⊕ P) (σ : C → Fin 3) (π₀ : Q → Q)
    (π : P → P) : ℕ :=
  Nat.card (Quotient (generatedSetoid f (pairs σ π₀ π)))

variable [Fintype C] [DecidableEq C] {R : Type*} [CommRing R]

/-- The pairing at each crossing in the state `B` with the crossings in `S` straight. -/
def stateMark (S B : Finset C) (c : C) : Fin 3 :=
  if c ∈ S then 2 else if c ∈ B then 1 else 0

/-- The sum over the smoothings of the crossings outside `S`, with weights `a` and `b` for the two
smoothings and `d` for a circle. -/
def boxSum (a b d : R) (f : ((C × Fin 4) ⊕ Q) ⊕ P → ((C × Fin 4) ⊕ Q) ⊕ P) (S : Finset C)
    (π₀ : Q → Q) (π : P → P) : R :=
  ∑ B ∈ Sᶜ.powerset, a ^ (Sᶜ.card - B.card) * b ^ B.card * d ^ circles f (stateMark S B) π₀ π

omit [Fintype C] in
theorem stateMark_insert {S B : Finset C} {c : C} (hc : c ∉ S) (hB : c ∉ B) :
    stateMark S B = Function.update (stateMark (insert c S) B) c 0 ∧
      stateMark S (insert c B) = Function.update (stateMark (insert c S) B) c 1 := by
  constructor <;> funext x <;> by_cases hx : x = c
  all_goals first
    | (subst hx; simp [stateMark, hc, hB])
    | simp [stateMark, hx]

/-- The states split by the smoothing at a crossing. -/
theorem boxSum_split {a b d : R} {f : ((C × Fin 4) ⊕ Q) ⊕ P → ((C × Fin 4) ⊕ Q) ⊕ P}
    {S : Finset C} {π₀ : Q → Q} {π : P → P} {c : C} (hc : c ∉ S) :
    boxSum a b d f S π₀ π = ∑ B ∈ (insert c S)ᶜ.powerset,
      a ^ ((insert c S)ᶜ.card - B.card) * b ^ B.card *
        (a * d ^ circles f (Function.update (stateMark (insert c S) B) c 0) π₀ π +
          b * d ^ circles f (Function.update (stateMark (insert c S) B) c 1) π₀ π) := by
  have hS : Sᶜ = insert c (insert c S)ᶜ := by ext x; by_cases hx : x = c <;> simp [hx, hc]
  rw [boxSum, hS, sum_powerset_insert (by simp), ← sum_add_distrib]
  refine sum_congr rfl fun B hB => ?_
  rw [mem_powerset] at hB
  have hcB : c ∉ B := fun h => by simpa using hB h
  have hle : B.card ≤ (insert c S)ᶜ.card := card_le_card hB
  obtain ⟨h0, h1⟩ := stateMark_insert hc hcB
  rw [h0, h1, card_insert_of_notMem (by simp), card_insert_of_notMem hcB,
    show (insert c S)ᶜ.card + 1 - B.card = (insert c S)ᶜ.card - B.card + 1 by omega,
    Nat.succ_sub_succ_eq_sub, pow_succ, pow_succ]
  ring

/-- Points joined by edges, by passing straight through the crossings in `S` and by the pairings
at the other ends. -/
def through (f : ((C × Fin 4) ⊕ Q) ⊕ P → ((C × Fin 4) ⊕ Q) ⊕ P) (S : Finset C) (π₀ : Q → Q)
    (π : P → P) : Setoid (((C × Fin 4) ⊕ Q) ⊕ P) :=
  generatedSetoid f
    (Sum.map (Sum.map (fun x : C × Fin 4 => if x.1 ∈ S then (x.1, x.2 + 2) else x) π₀) π)

section Absorb

variable [DecidableEq Q] {n m : ℕ}

/-- The exchange of the exits of the crossing `c` with two top ends of the box. -/
def exitSwap (c : C) (r : Fin 4) (i i' : Fin m) :
    Equiv.Perm (((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ Fin m)) :=
  Equiv.swap (.inr (.inr i)) (.inl (.inl (c, r + 3))) *
    Equiv.swap (.inr (.inr i')) (.inl (.inl (c, r + 2)))

/-- The picture with the crossing `c` at the top ends `i`, `i'` moved into the box: its exits
change places with these ends, and the crossing is left by itself. -/
def absorb (f : Equiv.Perm (((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ Fin m))) (c : C) (r : Fin 4)
    (i i' : Fin m) : Equiv.Perm (((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ Fin m)) :=
  exitSwap c r i i' * f * (exitSwap c r i i')⁻¹

variable {f : Equiv.Perm (((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ Fin m))} {c : C} {r : Fin 4} {i i' : Fin m}

omit [Fintype C] in
theorem absorb_involutive (hf : Function.Involutive f) (c : C) (r : Fin 4) (i i' : Fin m) :
    Function.Involutive (absorb f c r i i') := fun x => by
  simp [absorb, Equiv.Perm.mul_apply, hf _]

omit [Fintype C] in
theorem absorb_ne (hf : ∀ x, f x ≠ x) (c : C) (r : Fin 4) (i i' : Fin m) (x) :
    absorb f c r i i' x ≠ x := fun h => by
  refine hf ((exitSwap c r i i')⁻¹ x) ((exitSwap c r i i').injective ?_)
  exact h.trans (Equiv.apply_symm_apply _ _).symm

omit [Fintype C] in
theorem exitSwap_involutive (hne : i ≠ i') :
    Function.Involutive (exitSwap (Q := Q) (n := n) c r i i') := fun x => by
  simp only [exitSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  have h32 : r + 3 ≠ r + 2 := by clear * -; revert r; decide
  split_ifs <;> simp_all

omit [Fintype C] in
theorem exitSwap_apply (hne : i ≠ i') :
    exitSwap (Q := Q) (n := n) c r i i' (.inr (.inr i)) = .inl (.inl (c, r + 3)) ∧
      exitSwap (Q := Q) (n := n) c r i i' (.inr (.inr i')) = .inl (.inl (c, r + 2)) ∧
      exitSwap (Q := Q) (n := n) c r i i' (.inl (.inl (c, r + 3))) = .inr (.inr i) ∧
      exitSwap (Q := Q) (n := n) c r i i' (.inl (.inl (c, r + 2))) = .inr (.inr i') := by
  have h32 : r + 3 ≠ r + 2 := by clear * -; revert r; decide
  simp [exitSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_def, hne, h32, h32.symm, hne.symm]

omit [Fintype C] in
theorem exitSwap_apply_of_ne {x : ((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ Fin m)}
    (h₁ : x ≠ .inr (.inr i)) (h₂ : x ≠ .inr (.inr i')) (h₃ : x ≠ .inl (.inl (c, r + 3)))
    (h₄ : x ≠ .inl (.inl (c, r + 2))) : exitSwap c r i i' x = x := by
  simp [exitSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_def, h₁, h₂, h₃, h₄]

/-- A point by itself adds one class. -/
theorem card_quotient_sum_unit {α : Type*} [Finite α] (f g : α → α) :
    Nat.card (Quotient (generatedSetoid (Sum.map f id) (Sum.map g id) : Setoid (α ⊕ Unit))) =
      Nat.card (Quotient (generatedSetoid f g)) + 1 := by
  set S : Setoid (α ⊕ Unit) := generatedSetoid (Sum.map f id) (Sum.map g id)
  have e₁ : S ≤ Setoid.ker (Sum.map (Quotient.mk (generatedSetoid f g)) id) := by
    refine Setoid.eqvGen_le ?_
    rintro (x | u) b (rfl | rfl)
    · exact congrArg Sum.inl (Quotient.sound (.rel _ _ (.inl rfl)))
    · exact congrArg Sum.inl (Quotient.sound (.rel _ _ (.inr rfl)))
    · rfl
    · rfl
  have e₂ : generatedSetoid f g ≤ S.comap Sum.inl :=
    Setoid.eqvGen_le fun x y hxy => .rel _ _ (hxy.imp (congrArg Sum.inl) (congrArg Sum.inl))
  rw [show (1 : ℕ) = Nat.card Unit from Nat.card_unique.symm, ← Nat.card_sum]
  exact Nat.card_congr
    { toFun := Quotient.lift (Sum.map (Quotient.mk _) id) fun _ _ hab => e₁ hab
      invFun := Sum.elim (Quotient.map' Sum.inl fun _ _ hab => e₂ hab)
        fun u => Quotient.mk _ (Sum.inr u)
      left_inv := by
        intro q; induction q using Quotient.inductionOn with | _ a => ?_
        cases a <;> rfl
      right_inv := by
        rintro (q | u)
        · induction q using Quotient.inductionOn with | _ a => ?_
          rfl
        · rfl }

theorem four_slots : ∀ r q : Fin 4, q = r ∨ q = r + 1 ∨ q = r + 2 ∨ q = r + 3 := by decide

theorem slot_ne : ∀ r : Fin 4, r + 3 ≠ r + 2 ∧ r + 3 ≠ r ∧ r + 3 ≠ r + 1 ∧ r + 2 ≠ r ∧
    r + 2 ≠ r + 1 ∧ r + 1 ≠ r := by decide

theorem pairing_smoothing : ∀ (j : Fin 3) (r : Fin 4), j ≠ 2 →
    (UnorientedDiagram.pairing j r = r + 1 → UnorientedDiagram.pairing j (r + 1) = r ∧
      UnorientedDiagram.pairing j (r + 2) = r + 3 ∧ UnorientedDiagram.pairing j (r + 3) = r + 2) ∧
    (UnorientedDiagram.pairing j r = r + 3 → UnorientedDiagram.pairing j (r + 1) = r + 2 ∧
      UnorientedDiagram.pairing j (r + 2) = r + 1 ∧ UnorientedDiagram.pairing j (r + 3) = r) := by
  decide

theorem pairing_two : ∀ r : Fin 4, UnorientedDiagram.pairing 2 r = r + 2 := by decide

/-- The circles of a picture and of the one with a crossing moved into the box, where the
smoothing `j` becomes the matching `E`. -/
theorem circles_absorb [Finite Q] (hf : Function.Involutive f) (hii : (i : ℕ) + 1 = i')
    (h₁ : f (.inr (.inr i)) = .inl (.inl (c, r)))
    (h₂ : f (.inr (.inr i')) = .inl (.inl (c, r + 1)))
    (σm : C → Fin 3) (π₀ : Q → Q) (D : PlanarMatching n m) {j : Fin 3} {E : PlanarMatching m m}
    (hE : j ≠ 2 ∧
      ((UnorientedDiagram.pairing j r = r + 1 ∧ E = PlanarMatching.capCup ⟨i, by omega⟩) ∨
        (UnorientedDiagram.pairing j r = r + 3 ∧ E = PlanarMatching.id m))) :
    circles f (Function.update σm c j) π₀ D.partner + 1 =
      circles (absorb f c r i i') (Function.update σm c 2) π₀ (D.comp E).partner +
        D.loopCount E := by
  classical
  have hne : i ≠ i' := fun h => by rw [h] at hii; omega
  obtain ⟨σ_top, σ_top', σ_exit, σ_exit'⟩ := exitSwap_apply (Q := Q) (n := n) (c := c) (r := r) hne
  obtain ⟨r32, r30, r31, r20, r21, r10⟩ := slot_ne r
  set σ := exitSwap (Q := Q) (n := n) c r i i'
  set f' := absorb f c r i i'
  have hσσ : Function.Involutive σ := exitSwap_involutive hne
  have hf' : ∀ x, f' x = σ (f (σ x)) := fun x => by
    show σ (f (σ⁻¹ x)) = _
    rw [Equiv.Perm.inv_def, σ.symm_apply_eq.2 (hσσ x).symm]
  have σ_in : σ (.inl (.inl (c, r))) = .inl (.inl (c, r)) :=
    exitSwap_apply_of_ne (by simp) (by simp) (by simp [r30.symm]) (by simp [r20.symm])
  have σ_in' : σ (.inl (.inl (c, r + 1))) = .inl (.inl (c, r + 1)) :=
    exitSwap_apply_of_ne (by simp) (by simp) (by simp [r31.symm]) (by simp [r21.symm])
  have σ_slot : ∀ d q, d ≠ c → σ (.inl (.inl (d, q))) = .inl (.inl (d, q)) := fun d q hd =>
    exitSwap_apply_of_ne (by simp) (by simp) (by simp [hd]) (by simp [hd])
  have σ_end : ∀ q, σ (.inl (.inr q)) = .inl (.inr q) := fun q =>
    exitSwap_apply_of_ne (by simp) (by simp) (by simp) (by simp)
  have σ_bot : ∀ q, σ (.inr (.inl q)) = .inr (.inl q) := fun q =>
    exitSwap_apply_of_ne (by simp) (by simp) (by simp) (by simp)
  have σ_up : ∀ q, q ≠ i → q ≠ i' → σ (.inr (.inr q)) = .inr (.inr q) := fun q h h' =>
    exitSwap_apply_of_ne (by simp [h]) (by simp [h']) (by simp) (by simp)
  have f_in : f (.inl (.inl (c, r))) = .inr (.inr i) := by rw [← h₁, hf]
  have f_in' : f (.inl (.inl (c, r + 1))) = .inr (.inr i') := by rw [← h₂, hf]
  -- the crossing is left by itself
  have at_c : ∀ q, ∃ q', f' (.inl (.inl (c, q))) = .inl (.inl (c, q')) := by
    intro q
    rcases four_slots r q with e | e | e | e <;> subst q
    · exact ⟨r + 3, by rw [hf', σ_in, f_in, σ_top]⟩
    · exact ⟨r + 2, by rw [hf', σ_in', f_in', σ_top']⟩
    · exact ⟨r + 1, by rw [hf', σ_exit', h₂, σ_in']⟩
    · exact ⟨r, by rw [hf', σ_exit, h₁, σ_in]⟩
  set g := pairs (Function.update σm c j) π₀ D.partner
  set h := Sum.map (slotPairing (Function.update σm c 2)) π₀
  rw [circles, circles, ← StackedBox.card_quotient_eq (f := ⇑f') (h := h) (D₁ := D) (D₂ := E),
    ← card_quotient_sum_unit]
  set B := StackedBox.setoid (⇑f') h D E
  set S : Setoid ((((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ Fin m)) ⊕ Unit) :=
    generatedSetoid (Sum.map f id) (Sum.map g id)
  have sedge : ∀ x, S (.inl x) (.inl (f x)) := fun x => .rel _ _ (.inl rfl)
  have spair : ∀ x, S (.inl x) (.inl (g x)) := fun x => .rel _ _ (.inr rfl)
  have stack : ∀ {u w}, (PlanarMatching.stackSetoid D E).r u w → B (.inr u) (.inr w) :=
    fun huw => StackedBox.rel_stack huw
  -- the arcs of the upper matching
  have uother : ∀ q : Fin m, q ≠ i → q ≠ i' →
      E.partner (.inl q) = .inr q ∧ E.partner (.inr q) = .inl q := by
    intro q hq hq'
    obtain ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := hE
    · have h0 : (q : ℕ) ≠ i := fun e => hq (Fin.ext e)
      have h0' : (q : ℕ) ≠ i + 1 := fun e => hq' (Fin.ext (e.trans hii))
      exact ⟨by simp [PlanarMatching.capCup, PlanarMatching.capCupPartner, Fin.ext_iff, h0, h0'],
        by simp [PlanarMatching.capCup, PlanarMatching.capCupPartner, Fin.ext_iff, h0, h0']⟩
    · exact ⟨rfl, rfl⟩
  have ucases :
      (UnorientedDiagram.pairing j r = r + 1 ∧ E.partner (.inl i) = .inl i' ∧
          E.partner (.inl i') = .inl i ∧ E.partner (.inr i) = .inr i' ∧
          E.partner (.inr i') = .inr i) ∨
        (UnorientedDiagram.pairing j r = r + 3 ∧ E.partner (.inl i) = .inr i ∧
          E.partner (.inl i') = .inr i' ∧ E.partner (.inr i) = .inl i ∧
          E.partner (.inr i') = .inl i') := by
    obtain ⟨-, ⟨hp, rfl⟩ | ⟨hp, rfl⟩⟩ := hE
    · refine .inl ⟨hp, ?_, ?_, ?_, ?_⟩ <;>
        simp [PlanarMatching.capCup, PlanarMatching.capCupPartner, Equiv.swap_apply_def,
          Fin.ext_iff, hii]
    · exact .inr ⟨hp, rfl, rfl, rfl, rfl⟩
  -- from the stacked picture to the picture
  let F : ((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ (Fin m ⊕ Fin m)) →
      (((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ Fin m)) ⊕ Unit :=
    Sum.elim
      (fun v => match v with
        | .inl x => if x.1 = c then .inr () else .inl (.inl (.inl x))
        | .inr q => .inl (.inl (.inr q)))
      (Sum.elim (fun q => .inl (.inr (.inl q)))
        (Sum.elim (fun q => .inl (.inr (.inr q))) fun q => .inl (σ (.inr (.inr q)))))
  let AtC : ((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ Fin m) → Prop :=
    fun x => ∃ q, x = .inl (.inl (c, q))
  have F_at : ∀ x, AtC x → F (StackedBox.outerPoint x) = .inr () := by
    rintro _ ⟨q, rfl⟩
    simp [F, StackedBox.outerPoint]
  have F_out : ∀ x, ¬AtC x → F (StackedBox.outerPoint x) = .inl (σ x) := by
    rintro ((⟨d, q⟩ | q) | (q | q)) hx
    · have hd : d ≠ c := fun e => hx ⟨q, by rw [e]⟩
      simp [F, StackedBox.outerPoint, hd, σ_slot d q hd]
    · simp [F, StackedBox.outerPoint, σ_end]
    · simp [F, StackedBox.outerPoint, PlanarMatching.outer, σ_bot]
    · simp [F, StackedBox.outerPoint, PlanarMatching.outer]
  -- the upper arcs in the picture
  let U : Fin m ⊕ Fin m → (((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ Fin m)) ⊕ Unit :=
    fun v => F (.inr (.inr v))
  have gslot : ∀ q, S (.inl (.inl (.inl (c, q))))
      (.inl (.inl (.inl (c, UnorientedDiagram.pairing j q)))) := fun q => by
    simpa [g, slotPairing] using spair (.inl (.inl (c, q)))
  have hupper : ∀ v, S (U v) (U (E.partner v)) := by
    have t₁ : S (U (.inl i)) (.inl (.inl (.inl (c, r)))) := h₁ ▸ sedge (.inr (.inr i))
    have t₁' : S (U (.inl i')) (.inl (.inl (.inl (c, r + 1)))) := h₂ ▸ sedge (.inr (.inr i'))
    have t₂ : U (.inr i) = .inl (.inl (.inl (c, r + 3))) := by simp [U, F, σ_top]
    have t₂' : U (.inr i') = .inl (.inl (.inl (c, r + 2))) := by simp [U, F, σ_top']
    have s₀ := gslot r
    have s₁ := gslot (r + 1)
    have s₃ := gslot (r + 3)
    rintro (q | q)
    all_goals
      by_cases hq : q = i
      · subst q
        rcases ucases with ⟨hp, e1, -, e3, -⟩ | ⟨hp, e1, -, e3, -⟩
        · rw [hp] at s₀
          rw [((pairing_smoothing j r hE.1).1 hp).2.2] at s₃
          first
            | (rw [e1]; exact S.trans' t₁ (S.trans' s₀ (S.symm' t₁')))
            | (rw [e3, t₂, t₂']; exact s₃)
        · rw [hp] at s₀
          first
            | (rw [e1, t₂]; exact S.trans' t₁ s₀)
            | (rw [e3, t₂]; exact S.symm' (S.trans' t₁ s₀))
      by_cases hq' : q = i'
      · subst q
        rcases ucases with ⟨hp, -, e2, -, e4⟩ | ⟨hp, -, e2, -, e4⟩
        · rw [hp] at s₀
          rw [((pairing_smoothing j r hE.1).1 hp).2.2] at s₃
          first
            | (rw [e2]; exact S.trans' t₁' (S.trans' (S.symm' s₀) (S.symm' t₁)))
            | (rw [e4, t₂, t₂']; exact S.symm' s₃)
        · rw [((pairing_smoothing j r hE.1).2 hp).1] at s₁
          first
            | (rw [e2, t₂']; exact S.trans' t₁' s₁)
            | (rw [e4, t₂']; exact S.symm' (S.trans' t₁' s₁))
      have hid : U (.inr q) = U (.inl q) := by simp [U, F, σ_up q hq hq']
      first
        | (rw [(uother q hq hq').1, hid])
        | (rw [(uother q hq hq').2, hid])
  have hFle : B ≤ S.comap F := by
    refine StackedBox.le_of_steps (fun x => ?_) (fun v => ?_) (fun u => ?_) fun u => ?_
    · show S (F _) (F _)
      by_cases hx : AtC x
      · obtain ⟨q, rfl⟩ := hx
        obtain ⟨q', hq'⟩ := at_c q
        rw [hq', F_at _ ⟨q, rfl⟩, F_at _ ⟨q', rfl⟩]
      · have hx' : ¬AtC (f' x) := by
          rintro ⟨q, hq⟩
          obtain ⟨q', hq'⟩ := at_c q
          rw [← hq, absorb_involutive hf] at hq'
          exact hx ⟨q', hq'⟩
        rw [F_out _ hx, F_out _ hx', hf', hσσ]
        exact sedge _
    · rcases v with ⟨d, q⟩ | q
      · show S (F _) (F _)
        by_cases hd : d = c
        · simp [F, h, slotPairing, hd]
        · simpa [F, g, h, slotPairing, hd] using spair (.inl (.inl (d, q)))
      · exact spair (.inl (.inr q))
    · show S (F _) (F _)
      rcases u with q | q | q
      · have := spair (.inr (.inl q))
        cases hq : D.partner (.inl q) <;>
          simpa [F, g, PlanarMatching.lowerStep, hq] using this
      · have := spair (.inr (.inr q))
        cases hq : D.partner (.inr q) <;>
          simpa [F, g, PlanarMatching.lowerStep, hq] using this
      · exact .refl _
    · rcases u with q | v
      · exact .refl _
      · exact hupper v
  -- from the picture to the stacked picture
  let G : (((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ Fin m)) ⊕ Unit →
      ((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ (Fin m ⊕ Fin m)) :=
    Sum.elim
      (Sum.elim
        (fun v => match v with
          | .inl x =>
            if x.1 = c then
              if x.2 = r then .inr (.inr (.inl i)) else if x.2 = r + 1 then .inr (.inr (.inl i'))
              else if x.2 = r + 3 then .inr (.inr (.inr i)) else .inr (.inr (.inr i'))
            else .inl (.inl x)
          | .inr q => .inl (.inr q))
        fun v => .inr (v.map id Sum.inl))
      fun _ => .inl (.inl (c, 0))
  have G₀ : G (.inl (.inl (.inl (c, r)))) = .inr (.inr (.inl i)) := by simp [G]
  have G₁ : G (.inl (.inl (.inl (c, r + 1)))) = .inr (.inr (.inl i')) := by simp [G, r10]
  have G₂ : G (.inl (.inl (.inl (c, r + 2)))) = .inr (.inr (.inr i')) := by
    simp [G, r20, r21, r32.symm]
  have G₃ : G (.inl (.inl (.inl (c, r + 3)))) = .inr (.inr (.inr i)) := by simp [G, r30, r31]
  have G_mid : ∀ q : Fin m, q ≠ i → q ≠ i' →
      B (.inr (.inr (.inl q))) (.inr (.inr (.inr q))) := fun q hq hq' => by
    have := PlanarMatching.stackSetoid_rel_upper D E (.inl q)
    rw [(uother q hq hq').1] at this
    exact stack this
  have G_norm : ∀ x, x ≠ .inl (.inl (c, r)) → x ≠ .inl (.inl (c, r + 1)) →
      x ≠ .inr (.inr i) → x ≠ .inr (.inr i') →
      B (G (.inl x)) (StackedBox.outerPoint (σ x)) := by
    intro x x₀ x₁ x₂ x₃
    rcases x with (⟨d, q⟩ | q) | (q | q)
    · by_cases hd : d = c
      · subst d
        rcases four_slots r q with e | e | e | e <;> subst q
        · exact absurd rfl x₀
        · exact absurd rfl x₁
        · rw [G₂, σ_exit']; exact .refl _
        · rw [G₃, σ_exit]; exact .refl _
      · rw [σ_slot d q hd]; simp [G, hd, StackedBox.outerPoint]
    · rw [σ_end]; exact .refl _
    · rw [σ_bot]; exact .refl _
    · have hq : q ≠ i := fun e => x₂ (by rw [e])
      have hq' : q ≠ i' := fun e => x₃ (by rw [e])
      rw [σ_up q hq hq']
      exact G_mid q hq hq'
  have hGle : S ≤ B.comap G := by
    refine Setoid.eqvGen_le ?_
    rintro (x | u) b (rfl | rfl)
    · show B (G (.inl x)) (G (.inl (f x)))
      by_cases x₀ : x = .inl (.inl (c, r))
      · subst x; rw [f_in, G₀]; exact .refl _
      by_cases x₁ : x = .inl (.inl (c, r + 1))
      · subst x; rw [f_in', G₁]; exact .refl _
      by_cases x₂ : x = .inr (.inr i)
      · subst x; rw [h₁, G₀]; exact .refl _
      by_cases x₃ : x = .inr (.inr i')
      · subst x; rw [h₂, G₁]; exact .refl _
      refine B.trans' (G_norm x x₀ x₁ x₂ x₃) (B.trans' (StackedBox.rel_outside (σ x)) ?_)
      rw [hf', hσσ]
      refine B.symm' (G_norm (f x) (fun e => x₂ ?_) (fun e => x₃ ?_) (fun e => x₀ ?_)
        fun e => x₁ ?_)
      · rw [← hf x, e, f_in]
      · rw [← hf x, e, f_in']
      · rw [← hf x, e, h₁]
      · rw [← hf x, e, h₂]
    · show B (G (.inl x)) (G (.inl (g x)))
      rcases x with (⟨d, q⟩ | q) | v
      · by_cases hd : d = c
        · subst d
          have hg : g (.inl (.inl (c, q))) =
              .inl (.inl (c, UnorientedDiagram.pairing j q)) := by simp [g, slotPairing]
          rw [hg]
          have u0 := stack (PlanarMatching.stackSetoid_rel_upper D E (.inl i))
          have u1 := stack (PlanarMatching.stackSetoid_rel_upper D E (.inl i'))
          have u2 := stack (PlanarMatching.stackSetoid_rel_upper D E (.inr i))
          have u3 := stack (PlanarMatching.stackSetoid_rel_upper D E (.inr i'))
          rcases ucases with ⟨hp, e1, e2, e3, e4⟩ | ⟨hp, e1, e2, e3, e4⟩
          · obtain ⟨p1, p2, p3⟩ := (pairing_smoothing j r hE.1).1 hp
            rw [e1] at u0; rw [e2] at u1; rw [e3] at u2; rw [e4] at u3
            rcases four_slots r q with e | e | e | e <;> subst q <;>
              simp only [hp, p1, p2, p3, G₀, G₁, G₂, G₃] <;> assumption
          · obtain ⟨p1, p2, p3⟩ := (pairing_smoothing j r hE.1).2 hp
            rw [e1] at u0; rw [e2] at u1; rw [e3] at u2; rw [e4] at u3
            rcases four_slots r q with e | e | e | e <;> subst q <;>
              simp only [hp, p1, p2, p3, G₀, G₁, G₂, G₃] <;> assumption
        · simpa [G, g, h, slotPairing, hd] using
            StackedBox.rel_pairing (f := ⇑f') (h := h) (D₁ := D) (D₂ := E) (.inl (d, q))
      · exact StackedBox.rel_pairing (Sum.inr q)
      · exact stack (PlanarMatching.stackSetoid_rel_lower D E v)
    · exact .refl _
    · exact .refl _
  have inside : ∀ q, B (.inl (.inl (c, q))) (.inl (.inl (c, r))) := by
    have s2 : ∀ q, B (.inl (.inl (c, q))) (.inl (.inl (c, q + 2))) := fun q => by
      simpa [h, slotPairing, pairing_two] using
        StackedBox.rel_pairing (f := ⇑f') (h := h) (D₁ := D) (D₂ := E) (.inl (c, q))
    have s3 : B (.inl (.inl (c, r + 3))) (.inl (.inl (c, r))) := by
      have := StackedBox.rel_outside (f := ⇑f') (h := h) (D₁ := D) (D₂ := E)
        (.inl (.inl (c, r + 3)))
      rw [hf', σ_exit, h₁, σ_in] at this
      exact this
    intro q
    rcases four_slots r q with e | e | e | e <;> subst q
    · exact .refl _
    · have := s2 (r + 1)
      rw [add_assoc, show (1 : Fin 4) + 2 = 3 from rfl] at this
      exact B.trans' this s3
    · exact B.symm' (s2 r)
    · exact s3
  refine (card_quotient_eq_of_inverse F G hFle hGle (fun a => ?_) fun x => ?_).symm
  · rcases a with (⟨d, q⟩ | q) | (q | q | q)
    · by_cases hd : d = c
      · subst d
        simpa [F, G] using B.trans' (inside 0) (B.symm' (inside q))
      · simp [F, G, hd]
    · exact .refl _
    · exact .refl _
    · exact .refl _
    · show B (G (.inl (σ (.inr (.inr q))))) _
      by_cases hq : q = i
      · subst q; rw [σ_top, G₃]
      by_cases hq' : q = i'
      · subst q; rw [σ_top', G₂]
      rw [σ_up q hq hq']
      exact G_mid q hq hq'
  · rcases x with ((⟨d, q⟩ | q) | (q | q)) | u
    · by_cases hd : d = c
      · subst d
        rcases four_slots r q with e | e | e | e <;> subst q
        · rw [G₀]; exact h₁ ▸ sedge _
        · rw [G₁]; exact h₂ ▸ sedge _
        · rw [G₂]; simp [F, σ_top']
        · rw [G₃]; simp [F, σ_top]
      · simp [F, G, hd]
    · exact .refl _
    · exact .refl _
    · exact .refl _
    · simp [F, G]

variable (a b d : R)

/-- The state sum as a linear function of what fills the box. -/
def boxEval (f : ((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ Fin m) → ((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ Fin m))
    (S : Finset C) (π₀ : Q → Q) : (TLCat.of d n ⟶ TLCat.of d m) →ₗ[R] R :=
  (TL.basis d n m).constr R fun D => boxSum a b d f S π₀ D.partner

omit [DecidableEq Q] in
@[simp]
theorem boxEval_diagram
    (f : ((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ Fin m) → ((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ Fin m))
    (S : Finset C) (π₀ : Q → Q) (D : PlanarMatching n m) :
    boxEval a b d f S π₀ (TL.diagram d D) = boxSum a b d f S π₀ D.partner := by
  rw [boxEval, ← TL.basis_apply, Module.Basis.constr_basis]

/-- A crossing at two top ends of the box moves into the box. -/
theorem boxEval_absorb [Finite Q] (hf : Function.Involutive f) (hii : (i : ℕ) + 1 = i')
    (h₁ : f (.inr (.inr i)) = .inl (.inl (c, r)))
    (h₂ : f (.inr (.inr i')) = .inl (.inl (c, r + 1))) {S : Finset C} (hc : c ∉ S) (π₀ : Q → Q)
    (w : TLCat.of d n ⟶ TLCat.of d m) :
    d * boxEval a b d f S π₀ w =
      boxEval a b d (absorb f c r i i') (insert c S) π₀ (w ≫
        ((if (r : ℕ) % 2 = 0 then b else a) • 𝟙 (TLCat.of d m) +
          (if (r : ℕ) % 2 = 0 then a else b) •
            TL.diagram d (PlanarMatching.capCup ⟨i, by omega⟩))) := by
  have hlt : (i : ℕ) < m - 1 := by omega
  induction (TL.basis d n m).mem_span w using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, mul_add, hx, hy, Preadditive.add_comp, map_add]
  | smul t x _ hx =>
    rw [map_smul, smul_eq_mul, mul_left_comm, hx, Linear.smul_comp, map_smul, smul_eq_mul]
  | mem _ hD =>
    obtain ⟨D, rfl⟩ := hD
    simp only [TL.basis_apply, Preadditive.comp_add, Linear.comp_smul, Category.comp_id,
      TL.diagram_comp, map_add, map_smul, boxEval_diagram, smul_eq_mul]
    rw [boxSum_split hc, mul_sum, boxSum, boxSum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun B hB => ?_
    set σm := stateMark (insert c S) B
    have h2 : Function.update σm c 2 = σm :=
      Function.update_eq_self_iff.2 (by simp [σm, stateMark])
    have hid := fun j hj => circles_absorb (j := j) hf hii h₁ h₂ σm π₀ D
      (E := PlanarMatching.id m) hj
    have hcap := fun j hj => circles_absorb (j := j) hf hii h₁ h₂ σm π₀ D
      (E := PlanarMatching.capCup ⟨i, hlt⟩) hj
    simp only [h2, PlanarMatching.comp_id, PlanarMatching.loopCount_id_right, add_zero] at hid hcap
    by_cases hr : (r : ℕ) % 2 = 0
    · have e₁ := hcap 0 ⟨by decide, .inl ⟨by clear * - hr; revert r; decide, trivial⟩⟩
      have e₀ := hid 1 ⟨by decide, .inr ⟨by clear * - hr; revert r; decide, trivial⟩⟩
      have q₁ := congrArg (d ^ ·) e₁
      have q₀ := congrArg (d ^ ·) e₀
      simp only [pow_add, pow_one] at q₀ q₁
      simp only [hr, if_true]
      linear_combination a ^ ((insert c S)ᶜ.card - B.card) * b ^ B.card * (b * q₀ + a * q₁)
    · have e₀ := hid 0 ⟨by decide, .inr ⟨by clear * - hr; revert r; decide, trivial⟩⟩
      have e₁ := hcap 1 ⟨by decide, .inl ⟨by clear * - hr; revert r; decide, trivial⟩⟩
      have q₁ := congrArg (d ^ ·) e₁
      have q₀ := congrArg (d ^ ·) e₀
      simp only [pow_add, pow_one] at q₀ q₁
      simp only [hr, if_false]
      linear_combination a ^ ((insert c S)ᶜ.card - B.card) * b ^ B.card * (a * q₀ + b * q₁)

end Absorb

end Canon.BoxSum
