import Canon.Other.Proofs.Braid.Closure
import Canon.Other.Proofs.Lemmas.Knot.SwitchSet

/-!
# Reversing letters of a braid word

Reversing the exponents of some letters of a braid word switches the crossings of these letters in
the diagram of its closure.
-/

namespace Canon

/-- The braid word in which a letter changes its exponent when the switch governing it is thrown. -/
def switchedWord {n : ℕ} {ι : Type*} [DecidableEq ι] (l : List (Fin (n - 1) × Option ι × Bool))
    (U : Finset ι) : BraidWord n :=
  l.map fun g => (g.1, g.2.1.elim false (fun p => decide (p ∈ U)) ^^ g.2.2)

namespace BraidWord

variable {n : ℕ} (w : BraidWord n)

/-- The word with the exponents of the letters in `T` reversed. -/
def flipAt (T : Finset (Fin w.length)) : BraidWord n :=
  List.ofFn fun c => ((w.get c).1, decide (c ∈ T) ^^ (w.get c).2)

lemma length_flipAt (T : Finset (Fin w.length)) : (w.flipAt T).length = w.length :=
  List.length_ofFn

lemma formPerm_map {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    ∀ (l : List α) (x : α), (l.map e).formPerm (e x) = e (l.formPerm x)
  | [], x => by simp
  | [a], x => by simp
  | a :: b :: l, x => by
    rw [List.map_cons, List.map_cons, List.formPerm_cons_cons, List.formPerm_cons_cons,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← List.map_cons, formPerm_map e (b :: l) x]
    exact e.injective.swap_apply a b _

variable (T : Finset (Fin w.length))

/-- The numbering of the letters of the reversed word. -/
def flipEquiv : Fin w.length ≃ Fin (w.flipAt T).length := finCongr (w.length_flipAt T).symm

lemma get_flipEquiv (c : Fin w.length) :
    (w.flipAt T).get (w.flipEquiv T c) = ((w.get c).1, decide (c ∈ T) ^^ (w.get c).2) := by
  simp only [flipAt, flipEquiv, List.get_eq_getElem, List.getElem_ofFn]
  rfl

lemma touches_flipEquiv (c : Fin w.length) (p : Fin n) :
    (w.flipAt T).Touches (w.flipEquiv T c) p ↔ w.Touches c p := by
  simp only [Touches, get_flipEquiv]

lemma nextCrossing_flipEquiv (p : Fin n) (c : Fin w.length) :
    (w.flipAt T).nextCrossing p (w.flipEquiv T c) = w.flipEquiv T (w.nextCrossing p c) := by
  have h : ((List.finRange (w.flipAt T).length).filter fun c => (w.flipAt T).Touches c p) =
      ((List.finRange w.length).filter fun c => w.Touches c p).map (w.flipEquiv T) := by
    rw [show List.finRange (w.flipAt T).length =
      (List.finRange w.length).map (w.flipEquiv T) from List.ext_getElem (by simp [length_flipAt])
        fun i h₁ h₂ => by simp [flipEquiv], List.filter_map]
    congr 2
    funext c
    simp [touches_flipEquiv]
  rw [nextCrossing, h, formPerm_map]
  rfl

/-- Reversing letters keeps the positions that no letter touches. -/
theorem numFreeCircles_flipAt :
    (w.flipAt T).closureDiagram.numFreeCircles = w.closureDiagram.numFreeCircles := by
  show (Finset.univ.filter fun p => ∀ c, ¬ (w.flipAt T).Touches c p).card =
    (Finset.univ.filter fun p => ∀ c, ¬ w.Touches c p).card
  refine congrArg Finset.card (Finset.filter_congr fun p _ => ?_)
  rw [← (w.flipEquiv T).forall_congr_right (q := fun c => ¬ (w.flipAt T).Touches c p)]
  simp only [touches_flipEquiv]

/-- A reversed letter is a switched crossing. -/
theorem isPositive_flipEquiv (c : Fin w.length) :
    (w.flipAt T).closureDiagram.isPositive (w.flipEquiv T c) =
      (w.closureDiagram.switchSet T).isPositive c := by
  refine (congrArg Prod.snd (w.get_flipEquiv T c)).trans ?_
  show (decide (c ∈ T) ^^ (w.get c).2) = if c ∈ T then !(w.get c).2 else (w.get c).2
  by_cases h : c ∈ T <;> simp [h]

/-- The slots of the reversed word lie where those of the switched crossings do. -/
theorem slotPos_flipEquiv (c : Fin w.length) (s : Fin 4) :
    (w.flipAt T).slotPos (w.flipEquiv T c, s) =
        w.slotPos (c, s + w.closureDiagram.switchTurn T c) ∧
      (w.flipAt T).slotIsOut (w.flipEquiv T c, s) =
        w.slotIsOut (c, s + w.closureDiagram.switchTurn T c) := by
  have hturn : ∀ t b : Bool, ∀ s : Fin 4,
      slotIsRight (t ^^ b) s =
          slotIsRight b (s + if t then (if b then 3 else 1) else 0) ∧
        ![false, t ^^ b, true, !(t ^^ b)] s =
          ![false, b, true, !b] (s + if t then (if b then 3 else 1) else 0) := by decide
  obtain ⟨h₁, h₂⟩ := hturn (decide (c ∈ T)) (w.get c).2 s
  have hk : w.closureDiagram.switchTurn T c =
      if decide (c ∈ T) then (if (w.get c).2 then 3 else 1) else 0 := by
    by_cases h : c ∈ T
    · rw [decide_eq_true h]; exact if_pos h
    · rw [decide_eq_false h]; exact if_neg h
  simp only [slotPos, slotIsOut, get_flipEquiv, hk, h₁, h₂, and_self]

/-- The edges of the reversed word are those of the switched closure. -/
theorem map_edge_flipEquiv (x : Fin w.length × Fin 4) :
    Prod.map (w.flipEquiv T) id ((w.closureDiagram.switchSet T).edge x) =
      (w.flipAt T).closureDiagram.edge (Prod.map (w.flipEquiv T) id x) := by
  set k := w.closureDiagram.switchTurn T
  have hslot : ∀ t b o r : Bool,
      slotAt (t ^^ b) o r + (if t then (if b then 3 else 1) else 0) = slotAt b o r := by decide
  have hk : ∀ c : Fin w.length,
      k c = if decide (c ∈ T) then (if (w.get c).2 then 3 else 1) else 0 := fun c => by
    by_cases h : c ∈ T
    · rw [decide_eq_true h]; exact if_pos h
    · rw [decide_eq_false h]; exact if_neg h
  have hat : ∀ (c : Fin w.length) (o r : Bool),
      slotAt (decide (c ∈ T) ^^ (w.get c).2) o r + k c = slotAt (w.get c).2 o r := fun c o r => by
    rw [hk]; exact hslot _ _ o r
  obtain ⟨c, s⟩ := x
  show Prod.map (w.flipEquiv T) id ((w.closureDiagram.rotateSlots k).symm
      (w.closureEdge (c, s + k c))) = (w.flipAt T).closureEdge (w.flipEquiv T c, s)
  obtain ⟨hp, ho⟩ : (w.flipAt T).slotPos (w.flipEquiv T c, s) = w.slotPos (c, s + k c) ∧
      (w.flipAt T).slotIsOut (w.flipEquiv T c, s) = w.slotIsOut (c, s + k c) :=
    w.slotPos_flipEquiv T c s
  have hsymm : ((w.flipAt T).nextCrossing (w.slotPos (c, s + k c))).symm (w.flipEquiv T c) =
      w.flipEquiv T ((w.nextCrossing (w.slotPos (c, s + k c))).symm c) := by
    rw [Equiv.symm_apply_eq, nextCrossing_flipEquiv]; erw [Equiv.apply_symm_apply]
  simp only [closureEdge, hp, ho]
  cases hout : w.slotIsOut (c, s + k c)
  all_goals
    simp only [if_true, Bool.false_eq_true, if_false, nextCrossing_flipEquiv, hsymm]
    refine Prod.ext rfl ?_
    show (slotAt _ _ _ - k _ : Fin 4) = slotAt _ _ _
    rw [get_flipEquiv, ← hat, add_sub_cancel_right]

/-- Reversing letters switches their crossings in the closure. -/
theorem isIso_closureDiagram_flipAt :
    (w.closureDiagram.switchSet T).IsIso (w.flipAt T).closureDiagram :=
  ⟨(w.numFreeCircles_flipAt T).symm, w.flipEquiv T, w.isPositive_flipEquiv T,
    w.map_edge_flipEquiv T⟩

end BraidWord

end Canon
