/-
Passages without a crossing on the loops of a state.
-/
import Canon.Lemmas.Virtual.Arrow.CycleSums
import Canon.Lemmas.Reidemeister.GaussMoves

/-!
# Straight nodes on the loops of a state

The loops of a state run along the arcs between consecutive passages and along the splices at the
passages.  A passage at which the splice goes straight on without weight is the same as no
passage: taking it out of the successor permutation gives the same loops, and a component that
loses all its passages is one loop without weight.  This serves deleted arrows and virtual
crossings alike.

* `Virtual.Arrow.passageArcs`: the arcs of a successor permutation of passages.
* `Virtual.Arrow.loopSums_skipList`: the loops after straight passages are taken out.
* `Virtual.Arrow.loopSums_of_straight`: the loops of the passages that stay.
* `Virtual.Arrow.numCycles_of_straight`: the components of the passages that stay.
-/

open Equiv Finset Reidemeister

namespace Virtual.Arrow

variable {P P₀ : Type*}

/-- The arcs between consecutive passages, as a pairing of the sides of the passages: the side
after a passage is joined to the side before the next one. -/
def passageArcs (σ : Perm P) : Perm (P × Bool) where
  toFun x := if x.2 then (σ x.1, false) else (σ.symm x.1, true)
  invFun x := if x.2 then (σ x.1, false) else (σ.symm x.1, true)
  left_inv x := by rcases x with ⟨p, b⟩; cases b <;> simp
  right_inv x := by rcases x with ⟨p, b⟩; cases b <;> simp

/-- The arc after a passage. -/
@[simp] theorem passageArcs_true (σ : Perm P) (p : P) :
    passageArcs σ (p, true) = (σ p, false) := rfl

/-- The arc before a passage. -/
@[simp] theorem passageArcs_false (σ : Perm P) (p : P) :
    passageArcs σ (p, false) = (σ.symm p, true) := rfl

/-- The arcs form an involution. -/
theorem passageArcs_involutive (σ : Perm P) : Function.Involutive (passageArcs σ) := by
  rintro ⟨p, b⟩
  cases b <;> simp

/-- No arc has one end only. -/
theorem passageArcs_ne (σ : Perm P) (z : P × Bool) : passageArcs σ z ≠ z := by
  obtain ⟨p, b⟩ := z
  cases b <;> simp [Prod.ext_iff]

section Skip

variable [DecidableEq P] [Fintype P]

omit [Fintype P] in
/-- Removing a weightless straight node from the arcs takes the passage out of the successor
permutation. -/
theorem smoothNode_passageArcs (σ : Perm P) {δ : Perm (P × Bool)} {q : P}
    (hδ : δ (q, false) = (q, true)) :
    smoothNode (passageArcs σ) δ (q, false) = passageArcs (Reidemeister.skipPoint σ q) := by
  ext1 z
  have hsymm : (Reidemeister.skipPoint σ q).symm = fun p => σ.symm (Equiv.swap q (σ q) p) := by
    funext p
    rw [Equiv.symm_apply_eq]
    simp [Reidemeister.skipPoint]
  obtain ⟨p, b⟩ := z
  have hinj : Function.Injective (fun u : P => (u, true)) := fun u v h => congrArg Prod.fst h
  simp only [smoothNode, Perm.mul_apply, passageArcs_false, hδ]
  cases b
  · rw [swap_apply_of_ne_of_ne (x := ((p, false) : P × Bool)) (by simp) (by simp),
      passageArcs_false, passageArcs_false, hsymm]
    simp only [← σ.symm.injective.swap_apply, Equiv.symm_apply_apply]
    refine (hinj.swap_apply _ _ _).trans ?_
    rw [Equiv.swap_comm]
  · rw [show swap (σ.symm q, true) (q, true) (p, true) = (swap (σ.symm q) q p, true) from
        hinj.swap_apply _ _ _, passageArcs_true, passageArcs_true,
      swap_apply_of_ne_of_ne (by simp) (by simp)]
    simp [Reidemeister.skipPoint, ← σ.injective.swap_apply, Equiv.swap_comm]

/-- Taking out straight weightless passages one after the other keeps the loops; each passage
that was not alone on its component leaves a loop of its own, which weighs nothing. -/
theorem loopSums_skipList (σ : Perm P) {δ : Perm (P × Bool)} (hδ : Function.Involutive δ)
    {w : P × Bool → ℤ} (R : List P) (hR : ∀ q ∈ R, δ (q, false) = (q, true))
    (hw : ∀ q ∈ R, ∀ b, w (q, b) = 0) :
    loopSums (passageArcs (skipList σ R)) δ w +
        Multiset.replicate (2 * skipCount σ R) 0 =
      loopSums (passageArcs σ) δ w + Multiset.replicate (2 * R.length) 0 := by
  induction R with
  | nil => rfl
  | cons q l ih =>
    have ih' := ih (fun q' hq => hR q' (List.mem_cons_of_mem _ hq))
      fun q' hq => hw q' (List.mem_cons_of_mem _ hq)
    have hq := hR q List.mem_cons_self
    have hlen : 2 * (q :: l).length = 2 * l.length + 2 := by rw [List.length_cons]; ring
    show loopSums (passageArcs (Reidemeister.skipPoint (skipList σ l) q)) δ w +
        Multiset.replicate (2 * (skipCount σ l + if skipList σ l q = q then 1 else 0)) 0 = _
    by_cases hfix : skipList σ l q = q
    · have hsame : Reidemeister.skipPoint (skipList σ l) q = skipList σ l :=
        Equiv.ext fun z => by simp [Reidemeister.skipPoint, hfix]
      rw [if_pos hfix, hsame, hlen, show 2 * (skipCount σ l + 1) = 2 * skipCount σ l + 2 by ring,
        Multiset.replicate_add, Multiset.replicate_add, ← add_assoc, ← add_assoc, ih']
    · rw [if_neg hfix, add_zero, ← smoothNode_passageArcs _ hq,
        loopSums_smoothNode (passageArcs_involutive _) (passageArcs_ne _) hδ
          (by rw [hq]; simp) (hw q List.mem_cons_self false)
          (by rw [hq]; exact hw q List.mem_cons_self true)
          (by
            rw [hq, passageArcs_false]
            intro h
            exact hfix ((Equiv.symm_apply_eq _).1 (congrArg Prod.fst h)).symm),
        Multiset.cons_add, Multiset.cons_add, ih', hlen, Multiset.replicate_add,
        Multiset.replicate_succ, Multiset.replicate_succ, Multiset.replicate_zero, ← add_assoc,
        Multiset.add_cons, Multiset.add_cons, add_zero]

/-- Taking out a point that is not fixed cuts it off as a cycle of its own. -/
theorem numCycles_skipPoint (σ : Perm P) {q : P} (h : σ q ≠ q) :
    Diagram.numCycles (Reidemeister.skipPoint σ q) = Diagram.numCycles σ + 1 := by
  have hp : σ (σ.symm q) = q := σ.apply_symm_apply q
  have heq : σ * Equiv.swap (σ.symm q) q = Reidemeister.skipPoint σ q := by
    rw [Reidemeister.skipPoint, Equiv.mul_swap_eq_swap_mul, hp]
  have := congrArg Multiset.card
    (cycleSums_removePoint (g := fun _ => 0) (g' := fun _ => 0) hp h rfl rfl fun _ _ _ => rfl)
  rwa [Multiset.card_cons, card_cycleSums, card_cycleSums, heq] at this

/-- Taking out points cuts off one cycle for each of them that was not alone on its cycle. -/
theorem numCycles_skipList (σ : Perm P) (R : List P) :
    Diagram.numCycles (skipList σ R) + skipCount σ R = Diagram.numCycles σ + R.length := by
  induction R with
  | nil => rfl
  | cons q l ih =>
    show Diagram.numCycles (Reidemeister.skipPoint (skipList σ l) q) +
      (skipCount σ l + if skipList σ l q = q then 1 else 0) = _
    rw [List.length_cons]
    by_cases hfix : skipList σ l q = q
    · have hsame : Reidemeister.skipPoint (skipList σ l) q = skipList σ l :=
        Equiv.ext fun z => by simp [Reidemeister.skipPoint, hfix]
      rw [if_pos hfix, hsame]
      omega
    · rw [if_neg hfix, numCycles_skipPoint _ hfix]
      omega

omit [Fintype P] in
/-- A point that has been taken out is fixed. -/
theorem skipList_apply_of_mem (σ : Perm P) {R : List P} {q : P} (hq : q ∈ R) :
    skipList σ R q = q := by
  induction R with
  | nil => simp at hq
  | cons z l ih =>
    show Reidemeister.skipPoint (skipList σ l) z q = q
    by_cases hz : q = z
    · rw [hz]
      exact skipPoint_self _ _
    · have h := ih (by simpa [hz] using hq)
      rw [skipPoint_apply_of_ne _ (by rw [h]; exact hz) hz, h]

variable [DecidableEq P₀] [Fintype P₀] {σ : Perm P} {R : List P} {σ₀ : Perm P₀} {ι : P₀ → P}

omit [DecidableEq P₀] in
/-- The number of passages that stay and of those taken out. -/
theorem card_eq_add_length (hnd : R.Nodup) (hι : Function.Injective ι)
    (hrange : ∀ q, q ∈ R ↔ ∀ x, ι x ≠ q) :
    Fintype.card P = Fintype.card P₀ + R.length := by
  have h : (univ.image ι) = R.toFinsetᶜ := by
    ext q
    simp only [mem_image, mem_univ, true_and, mem_compl, List.mem_toFinset, hrange]
    push Not
    rfl
  have := congrArg Finset.card h
  rw [card_image_of_injective _ hι, card_univ, card_compl,
    List.toFinset_card_of_nodup hnd] at this
  have h' : R.length ≤ Fintype.card P := hnd.length_le_card
  omega

/-- **Straight passages can be left out.**  Let the passages of `R` be straight and weightless and
let `σ₀` be the successor permutation of the others.  The loops are those of the others, and one
weightless loop for each component that lies in `R`. -/
theorem loopSums_of_straight (hnd : R.Nodup) (hι : Function.Injective ι)
    (hrange : ∀ q, q ∈ R ↔ ∀ x, ι x ≠ q) (hσ : ∀ x, skipList σ R (ι x) = ι (σ₀ x))
    {δ : Perm (P × Bool)} {w : P × Bool → ℤ} {δ₀ : Perm (P₀ × Bool)} {w₀ : P₀ × Bool → ℤ}
    (hδ : Function.Involutive δ) (hR : ∀ q ∈ R, δ (q, false) = (q, true))
    (hw : ∀ q ∈ R, ∀ b, w (q, b) = 0)
    (hδ₀ : ∀ z, δ (Prod.map ι id z) = Prod.map ι id (δ₀ z))
    (hw₀ : ∀ z, w (Prod.map ι id z) = w₀ z) :
    loopSums (passageArcs σ) δ w =
      loopSums (passageArcs σ₀) δ₀ w₀ + Multiset.replicate (2 * skipCount σ R) 0 := by
  have h := loopSums_skipList σ hδ R hR hw
  have hα : ∀ z, passageArcs (skipList σ R) (Prod.map ι id z) =
      Prod.map ι id (passageArcs σ₀ z) := by
    rintro ⟨x, b⟩
    cases b
    · refine Prod.ext ((Equiv.symm_apply_eq _).2 ?_) rfl
      show ι x = skipList σ R (ι (σ₀.symm x))
      rw [hσ, Equiv.apply_symm_apply]
    · exact Prod.ext (hσ x) rfl
  have hout : ∀ z : P × Bool, z ∉ Set.range (Prod.map ι (id : Bool → Bool)) → z.1 ∈ R := by
    intro z hz
    rw [hrange]
    intro x hx
    exact hz ⟨(x, z.2), Prod.ext hx rfl⟩
  have hfix : ∀ q ∈ R, ∀ b, passageArcs (skipList σ R) (q, b) = (q, !b) := by
    intro q hq b
    cases b
    · exact Prod.ext ((Equiv.symm_apply_eq _).2 (skipList_apply_of_mem σ hq).symm) rfl
    · exact Prod.ext (skipList_apply_of_mem σ hq) rfl
  have hemb : loopSums (passageArcs (skipList σ R)) δ w =
      loopSums (passageArcs σ₀) δ₀ w₀ +
        Multiset.replicate (Fintype.card (P × Bool) - Fintype.card (P₀ × Bool)) 0 := by
    rw [loopSums, loopSums]
    refine (cycleSums_of_embedding ⟨Prod.map ι id, hι.prodMap Function.injective_id⟩
      (φ := δ * passageArcs (skipList σ R)) (ψ := δ₀ * passageArcs σ₀) (fun z => ?_)
      (fun z hz => ?_)
      fun z hz => ?_).trans ?_
    · show δ (passageArcs (skipList σ R) (Prod.map ι id z)) = _
      rw [hα, hδ₀]
      rfl
    · obtain ⟨q, b⟩ := z
      have hq := hout _ hz
      rw [Perm.mul_apply, hfix q hq]
      cases b
      · exact (congrArg δ (hR q hq).symm).trans (hδ (q, false))
      · exact hR q hq
    · obtain ⟨q, b⟩ := z
      have hq := hout _ hz
      show w (passageArcs (skipList σ R) (q, b)) = 0
      rw [hfix q hq]
      exact hw q hq _
    · congr 1
      exact cycleSums_congr rfl fun z => (congrArg w (hα z)).trans (hw₀ _)
  have hcard : Fintype.card (P × Bool) - Fintype.card (P₀ × Bool) = 2 * R.length := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
      card_eq_add_length hnd hι hrange]
    omega
  rw [hemb, hcard, add_right_comm] at h
  exact (add_right_cancel h).symm

/-- The components are those of the passages that stay and those that lie in `R`. -/
theorem numCycles_of_straight (hnd : R.Nodup) (hι : Function.Injective ι)
    (hrange : ∀ q, q ∈ R ↔ ∀ x, ι x ≠ q) (hσ : ∀ x, skipList σ R (ι x) = ι (σ₀ x)) :
    Diagram.numCycles σ = Diagram.numCycles σ₀ + skipCount σ R := by
  have hemb := congrArg Multiset.card (cycleSums_of_embedding (⟨ι, hι⟩ : P₀ ↪ P)
    (φ := skipList σ R) (ψ := σ₀) (g := fun _ => 0) hσ
    (fun q hq => skipList_apply_of_mem σ ((hrange q).2 fun x hx => hq ⟨x, hx⟩)) fun _ _ => rfl)
  rw [Multiset.card_add, card_cycleSums, card_cycleSums, Multiset.card_replicate,
    card_eq_add_length hnd hι hrange] at hemb
  have := numCycles_skipList σ R
  omega

end Skip

end Virtual.Arrow
