import Canon.Other.Proofs.Lemmas.Braid.Closure.Switch
import Canon.Other.Proofs.Lemmas.Braid.Closure.DeleteLetter
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.AddCircle
import Canon.Other.Proofs.Lemmas.Knot.SmoothingIso
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanBraid.Contraction
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanBraid.Moves

/-!
# Smoothings of closed braid diagrams

Switching a letter of a closed-up word reverses its exponent and the `A`-smoothing of a positive
letter deletes it, as long as every position keeps a crossing. The `B`-smoothing is a cup-cap.
It swallows a letter of the same index as a curl, and two of them around a positive letter of the
next index reduce to one with a curl.
-/

namespace Canon

namespace BraidWord

open BraidGroup UnorientedDiagram

variable {n : ℕ} {w w' : BraidWord n}

/-- Every position has a crossing. -/
def IsFull (w : BraidWord n) : Prop :=
  ∀ p, ∃ c, w.Touches c p

theorem IsFull.cons (h : IsFull w) (a : Fin (n - 1) × Bool) : IsFull (a :: w) := fun p =>
  (h p).imp' Fin.succ fun _ hc => hc

theorem IsFull.numFreeCircles (h : IsFull w) : w.closureDiagram.numFreeCircles = 0 := by
  show (Finset.univ.filter fun p => ∀ c, ¬ w.Touches c p).card = 0
  exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ hp =>
    (h p).elim fun c hc => hp c hc)

/-- Deleting a positive letter is smoothing its crossing in the `A` way, as long as every position
keeps a crossing. -/
theorem isContraction_deleteLetter {e : Fin w'.length → Fin w.length} (he : StrictMono e)
    (hget : ∀ d, w.get (e d) = w'.get d) {c : Fin w.length}
    (hrange : ∀ d, d ∈ Set.range e ↔ d ≠ c) (hb : (w.get c).2 = true) (hfull : IsFull w')
    {π : Fin w.length → Fin 3} (hπ : π c = 0) :
    w.closureDiagram.IsContraction w'.closureDiagram.toUnorientedDiagram e (fun _ => 0) π := by
  classical
  have hT : ∀ d p, w.Touches (e d) p ↔ w'.Touches d p := fun d p => by
    unfold Touches
    rw [hget]
  have hcne : ∀ d, e d ≠ c := fun d => (hrange _).1 ⟨d, rfl⟩
  have hpass : ∀ {p}, w.Touches c p → w.closureDiagram.outsidePass e π (slotOf w c false p) =
      slotOf w c true p := fun {p} hp => by
    refine (if_neg fun ⟨d, hd⟩ => hcne d hd).trans ?_
    simp only [UnorientedDiagram.resolve, slotOf, hπ, hb]
    cases decide (p = right (w.get c).1) <;> rfl
  refine ⟨he.injective, fun y => ?_, ?_⟩
  · erw [turnedSlot_zero, turnedSlot_zero]
    refine forall_of_out (P := fun y => generatedSetoid w.closureDiagram.edge
      (w.closureDiagram.outsidePass e π) (Prod.map e id y)
      (Prod.map e id (w'.closureDiagram.edge y))) (fun d p hd => ?_) (fun y hy => ?_) y
    · rw [edge_slotOf_out hd]
      erw [← slotOf_map (congrArg Prod.snd (hget d)) (by rw [hget]),
        ← slotOf_map (congrArg Prod.snd (hget (w'.nextCrossing p d))) (by rw [hget])]
      have hd' := (hT d p).2 hd
      have step : ∀ {x}, w.Touches x p → generatedSetoid w.closureDiagram.edge
          (w.closureDiagram.outsidePass e π) (slotOf w x true p)
          (slotOf w (w.nextCrossing p x) false p) := fun {x} hx =>
        .rel _ _ (.inl (edge_slotOf_out hx))
      have hx := w.touches_nextCrossing hd'
      have hnext := nextCrossing_deleteLetter he hget hrange hd
      by_cases hxc : w.nextCrossing p (e d) = c
      · rw [hxc] at hx
        rw [if_pos hxc] at hnext
        rw [hnext]
        exact .trans _ _ _ (hxc ▸ step hd') (.trans _ _ _ (.rel _ _ (.inr (hpass hx))) (step hx))
      · rw [if_neg hxc] at hnext
        rw [hnext]
        exact step hd'
    · erw [w'.closureDiagram.edge_edge]
      exact .symm _ _ hy
  · have hfree : IsFull w := fun p => (hfull p).elim fun d hd => ⟨e d, (hT d p).2 hd⟩
    rw [hfull.numFreeCircles, hfree.numFreeCircles, zero_add, eq_comm, Nat.card_eq_zero]
    refine .inl ⟨fun ⟨q, hq⟩ => ?_⟩
    induction q using Quotient.inductionOn with
    | _ x =>
      have hkept : ∀ x : Fin w.length × Fin 4, x.1 ≠ c →
          ∃ y, turnedSlot e (fun _ => 0) y = x := fun x hx =>
        ((hrange _).2 hx).imp' (fun d => (d, x.2)) fun d hd => by simp [turnedSlot, hd]
      obtain ⟨i, s⟩ := x
      change Fin w.length at i
      by_cases hi : i = c
      · subst hi
        obtain ⟨d, hd⟩ := hfull (w.slotPos (i, s))
        obtain ⟨y, hy⟩ := hkept _ (edge_fst_ne s ((hT d _).2 hd) (hcne d))
        exact hq y (Quotient.sound (hy ▸ .rel _ _ (.inl rfl)))
      · obtain ⟨y, hy⟩ := hkept (i, s) hi
        exact hq y (congrArg _ hy.symm)

/-- Deleting the positive first letter is the `A`-smoothing at it. -/
theorem isIso_smooth_first (hw : IsFull w) (i : Fin (n - 1)) :
    ((closureDiagram ((i, true) :: w)).toUnorientedDiagram.smooth
      (0 : Fin (w.length + 1)) false).IsIso w.closureDiagram.toUnorientedDiagram := by
  refine (isContraction_smooth_of_eq (π := fun _ => 0) rfl).isIso
    (isContraction_deleteLetter (w := (i, true) :: w) (e := Fin.succ)
      (c := (0 : Fin (w.length + 1))) Fin.strictMono_succ (fun _ => rfl)
      (fun (d : Fin (w.length + 1)) => ?_) rfl hw rfl) ?_
  · exact Fin.exists_succ_eq
  · refine (range_unskip _).trans (Set.ext fun d => ?_)
    exact (Fin.exists_succ_eq (x := (d : Fin (w.length + 1)))).symm

/-- Reversing a positive letter switches its crossing, also under a smoothing. -/
theorem isIso_switchCrossing_flipAt {c₀ : Fin w.length} (hb : (w.get c₀).2 = true) :
    (∀ c b, ((w.closureDiagram.toUnorientedDiagram.switchCrossing c₀).smooth c b).IsIso
        ((w.flipAt {c₀}).closureDiagram.toUnorientedDiagram.smooth (w.flipEquiv {c₀} c) b)) ∧
      (w.closureDiagram.toUnorientedDiagram.switchCrossing c₀).IsIso
        (w.flipAt {c₀}).closureDiagram.toUnorientedDiagram := by
  classical
  set D := w.closureDiagram.toUnorientedDiagram
  set W := w.flipAt {c₀}
  set e := w.flipEquiv {c₀}
  let k : Fin w.length → Fin 4 := fun d => if d = c₀ then 1 else 0
  let ψ : Fin w.length × Fin 4 → Fin W.length × Fin 4 := fun y => (e y.1, y.2 + k y.1)
  have hslot : ∀ d o p, ψ (slotOf w d o p) = slotOf W (e d) o p := fun d o p => by
    have hg : W.get (e d) = ((w.get d).1, decide (d ∈ ({c₀} : Finset _)) ^^ (w.get d).2) :=
      w.get_flipEquiv {c₀} d
    refine Prod.ext rfl ?_
    show slotAt _ _ _ + k d = slotAt (W.get (e d)).2 o _
    simp only [hg, k, Finset.mem_singleton]
    by_cases h : d = c₀
    · subst h
      simp only [if_pos, decide_true, hb]
      generalize decide (p = right (w.get d).1) = r
      revert o r; decide
    · simp [h]
  have hψ : ∀ y, ψ (w.closureDiagram.edge y) = W.closureDiagram.edge (ψ y) :=
    forall_of_out (P := fun y => ψ (w.closureDiagram.edge y) = W.closureDiagram.edge (ψ y))
      (fun d p hd => by
        rw [edge_slotOf_out hd, hslot, hslot,
          edge_slotOf_out ((touches_flipEquiv w {c₀} d p).2 hd), nextCrossing_flipEquiv])
      fun y hy => by
        erw [D.edge_edge, hy, W.closureDiagram.edge_edge]
  let r : Fin w.length → Bool := fun d => decide (d = c₀)
  have hφ : ∀ z, slotEquiv (D := D.switchCrossing c₀) (D' := W.closureDiagram.toUnorientedDiagram)
      e r z = ψ (D.rotateSlots k z) := fun ⟨d, s⟩ => by
    change Fin w.length at d
    refine Prod.ext rfl ?_
    show s + _ = s + k d + k d
    simp only [k, r]
    by_cases h : d = c₀
    · simp [h, add_assoc]
    · simp [h]
  have hedge : ∀ x,
      slotEquiv (D := D.switchCrossing c₀) (D' := W.closureDiagram.toUnorientedDiagram)
      e r ((D.switchCrossing c₀).edge x) = W.closureDiagram.edge
        (slotEquiv (D := D.switchCrossing c₀) (D' := W.closureDiagram.toUnorientedDiagram) e r x) :=
    fun x => by
      rw [hφ, hφ, ← hψ]
      exact congrArg ψ ((D.rotateSlots k).apply_symm_apply _)
  have hfree : (D.switchCrossing c₀).numFreeCircles = W.closureDiagram.numFreeCircles := by
    show (Finset.univ.filter fun p => ∀ d, ¬ w.Touches d p).card =
      (Finset.univ.filter fun p => ∀ d, ¬ W.Touches d p).card
    refine congrArg Finset.card (Finset.filter_congr fun p _ => ?_)
    rw [← e.forall_congr_right (q := fun d => ¬ W.Touches d p)]
    simp only [e, W, touches_flipEquiv]
  exact ⟨fun c b => isIso_smooth hedge hfree c b, isIso_iff.2 ⟨hfree, e, r, hedge⟩⟩

theorem smooth_congr (h : w = w') {c : Fin w.length} {c' : Fin w'.length} (hc : (c : ℕ) = c')
    (b : Bool) :
    w.closureDiagram.toUnorientedDiagram.smooth c b =
      w'.closureDiagram.toUnorientedDiagram.smooth c' b := by
  subst h
  rw [Fin.ext hc]

/-- Reversing the positive first letter switches its crossing. -/
theorem isIso_switchCrossing_first (i : Fin (n - 1)) (w : BraidWord n) :
    ((closureDiagram ((i, true) :: w)).toUnorientedDiagram.switchCrossing
      (0 : Fin (w.length + 1))).IsIso (closureDiagram ((i, false) :: w)).toUnorientedDiagram := by
  set W : BraidWord n := (i, true) :: w
  let z0 : Fin W.length := (0 : Fin (w.length + 1))
  have h := (isIso_switchCrossing_flipAt (w := W) (c₀ := z0) rfl).2
  have hword : W.flipAt {z0} = (i, false) :: w := by
    refine List.ext_getElem (by simp [length_flipAt, W]) fun k h₁ h₂ => ?_
    simp only [flipAt, List.getElem_ofFn, List.get_eq_getElem, z0, W, Finset.mem_singleton,
      Fin.ext_iff]
    rcases k with _ | k <;> simp
  rwa [hword] at h

/-- The closed-up word with a cup-cap of index `i` put on top. -/
def hookDiagram (i : Fin (n - 1)) (w : BraidWord n) : UnorientedDiagram :=
  (closureDiagram ((i, true) :: w)).toUnorientedDiagram.smooth (0 : Fin (w.length + 1)) true

theorem isPlanar_hookDiagram (i : Fin (n - 1)) (w : BraidWord n) : (hookDiagram i w).IsPlanar :=
  IsPlanar.smooth (isPlanar_closureDiagram _) _ _

/-- A cup-cap swallows the crossing below it as a kink of slots `3` and `0`. -/
theorem isKink_hookDiagram_cons (i : Fin (n - 1)) (w : BraidWord n) :
    (hookDiagram i ((i, true) :: w)).IsKink (0 : Fin (w.length + 1)) 3 := by
  set W : BraidWord n := (i, true) :: (i, true) :: w
  let z0 : Fin W.length := (0 : Fin (w.length + 2))
  let z1 : Fin W.length := (1 : Fin (w.length + 2))
  refine (isContraction_smooth_of_eq (π := fun _ => 1) rfl).isKink
    (show generatedSetoid W.closureDiagram.edge
      (W.closureDiagram.outsidePass (W.closureDiagram.unskip z0) fun _ => 1)
      (z1, 3) (z1, 0) from ?_)
  have hnext : ∀ q, q = left i ∨ q = right i → W.nextCrossing q z0 = z1 := fun q hq =>
    nextCrossing_cons_zero (a := (i, true)) hq (isFirst_cons_zero hq)
  have hl : W.closureDiagram.edge (z0, 1) = (z1, 0) := by
    have := edge_slotOf_out (w := W) (c := z0) (p := left i) (.inl rfl)
    rw [hnext _ (.inl rfl)] at this
    simp [slotOf, slotAt, W, z0, z1, left_ne_right] at this ⊢
    exact this
  have hr : W.closureDiagram.edge (z1, 3) = (z0, 2) := by
    have := edge_slotOf_next (w := W) (c := z0) (p := right i) (.inr rfl)
    rw [hnext _ (.inr rfl)] at this
    simp [slotOf, slotAt, W, z0, z1] at this ⊢
    exact this
  refine .trans _ _ _ (.rel _ _ (.inl hr)) (.trans _ _ _ (.rel _ _ (.inr ?_)) (.rel _ _ (.inl hl)))
  exact (if_neg fun ⟨d, hd⟩ => ((skipEquiv z0).symm d).2 hd).trans rfl

theorem mem_range_succAbove {m : ℕ} {c x : Fin (m + 1)} :
    x ∈ Set.range c.succAbove ↔ (x : ℕ) ≠ c := by
  rw [Fin.range_succAbove, Set.mem_compl_singleton_iff, Fin.ne_iff_vne]

theorem isIso_hookDiagram_cons_smooth (hw : IsFull w) (i : Fin (n - 1)) :
    ((hookDiagram i ((i, true) :: w)).smooth (0 : Fin (w.length + 1)) false).IsIso
      (hookDiagram i w) := by
  set W : BraidWord n := (i, true) :: (i, true) :: w
  let π : Fin W.length → Fin 3 := fun d => if (d : ℕ) = 0 then 1 else 0
  let c : Fin (w.length + 2) := 1
  have h₁ := isContraction_smooth_of_eq (D := W.closureDiagram.toUnorientedDiagram) (π := π)
    (c := (0 : Fin (w.length + 2))) (b := true) rfl
  have h₂ := isContraction_deleteLetter (w := W) (w' := (i, true) :: w) (e := c.succAbove)
    (c := c) (π := π) (Fin.strictMono_succAbove c)
    (fun (d : Fin (w.length + 1)) => Fin.cases rfl (fun d => by simp [c, W]) d)
    (fun (d : Fin (w.length + 2)) => mem_range_succAbove.trans (Fin.ne_iff_vne _ _).symm)
    rfl (hw.cons _) rfl
  refine h₁.isIso_smooth h₂ (c := (0 : Fin (w.length + 1)))
    (c' := (0 : Fin (w.length + 1))) rfl rfl (Set.ext fun x => ?_)
  refine (and_congr mem_range_unskip (Set.mem_singleton_iff.trans Fin.ext_iff).not).trans
    (Iff.trans ?_ (and_congr mem_range_succAbove
      (Set.mem_singleton_iff.trans Fin.ext_iff).not).symm)
  show ((x : ℕ) ≠ 0 ∧ (x : ℕ) ≠ 1) ↔ (x : ℕ) ≠ 1 ∧ (x : ℕ) ≠ 0
  exact and_comm

/-- Two cup-caps of one index are a cup-cap beside a circle. -/
theorem isIso_hookDiagram_cons_addCircle (hw : IsFull w) (i : Fin (n - 1)) :
    ((hookDiagram i ((i, true) :: w)).smooth (0 : Fin (w.length + 1)) true).IsIso
      (hookDiagram i w).addCircle := by
  obtain ⟨E, g, -, -, h₁, h₂⟩ :=
    (isKink_hookDiagram_cons i w).exists_isErasure (isPlanar_hookDiagram _ _)
  exact h₂.trans (IsIso.addCircle (h₁.symm.trans (isIso_hookDiagram_cons_smooth hw i)))

section Neighbours

variable {i j : Fin (n - 1)}

/-- Between two cup-caps of one index a positive letter of the next index is a curl. -/
theorem isKink_smooth_hookDiagram (hij : (i : ℕ) + 1 = j) (w : BraidWord n) :
    ((hookDiagram i ((j, true) :: (i, true) :: w)).smooth
      (1 : Fin (w.length + 2)) true).IsKink (0 : Fin (w.length + 1)) 0 := by
  set W : BraidWord n := (i, true) :: (j, true) :: (i, true) :: w
  let z0 : Fin W.length := (0 : Fin (w.length + 3))
  let z1 : Fin W.length := (1 : Fin (w.length + 3))
  let z2 : Fin W.length := ⟨2, by simp [W]⟩
  have h₁ := (isContraction_smooth_of_eq (D := W.closureDiagram.toUnorientedDiagram)
    (π := fun _ => 1) (c := z0) (b := true) rfl).smooth (c := (1 : Fin (w.length + 2)))
    (b := true) rfl
  refine h₁.isKink
    (show generatedSetoid W.closureDiagram.edge (W.closureDiagram.outsidePass
      (W.closureDiagram.unskip z0 ∘
        (W.closureDiagram.toUnorientedDiagram.smooth z0 true).unskip (1 : Fin (w.length + 2)))
        fun _ => 1) (z1, 0) (z1, 1) from ?_)
  have hij' : left j = right i := Fin.ext (show (j : ℕ) = (i : ℕ) + 1 from hij.symm)
  have hli : left i ≠ left j ∧ left i ≠ right j := by
    simp [left, right, Fin.ext_iff]; omega
  have hrj : right i ≠ right j := by simp [right, Fin.ext_iff]; omega
  have h₀₁ : W.nextCrossing (right i) z0 = z1 :=
    nextCrossing_cons_zero (a := (i, true)) (.inr rfl) (isFirst_cons_zero (.inl hij'.symm))
  have h₀₂ : W.nextCrossing (left i) z0 = z2 :=
    nextCrossing_cons_zero (a := (i, true)) (.inl rfl)
      (isFirst_cons_succ (a := (j, true)) hli.1 hli.2 (isFirst_cons_zero (.inl rfl)))
  have h₁₂ : W.nextCrossing (right i) z1 = z2 := by
    refine nextCrossing_eq (.inl hij'.symm) (.inr rfl) (.inl ⟨?_, fun x x₁ x₂ => ?_⟩)
    · simp [z1, z2, W, Fin.lt_def]
    · have h₁' : 1 < (x : ℕ) := x₁
      have h₂' : (x : ℕ) < 2 := x₂
      omega
  have pass : ∀ s, W.closureDiagram.outsidePass (W.closureDiagram.unskip z0 ∘
        (W.closureDiagram.toUnorientedDiagram.smooth z0 true).unskip (1 : Fin (w.length + 2)))
      (fun _ => 1) (z0, s) = (z0, ![3, 2, 1, 0] s) ∧
    W.closureDiagram.outsidePass (W.closureDiagram.unskip z0 ∘
        (W.closureDiagram.toUnorientedDiagram.smooth z0 true).unskip (1 : Fin (w.length + 2)))
      (fun _ => 1) (z2, s) = (z2, ![3, 2, 1, 0] s) := fun s => by
    refine ⟨(if_neg fun ⟨d, hd⟩ => ((skipEquiv z0).symm _).2 hd).trans rfl,
      (if_neg fun ⟨d, hd⟩ => ?_).trans rfl⟩
    refine ((skipEquiv (1 : Fin (w.length + 2))).symm d).2 (Fin.ext ?_)
    have h₃ : (((skipEquiv (1 : Fin (w.length + 2))).symm d : Fin (w.length + 2)) : ℕ) + 1 = 2 :=
      congrArg Fin.val hd
    exact Nat.succ_injective h₃
  have e₁ := edge_slotOf_next (w := W) (c := z0) (p := right i) (.inr rfl)
  have e₂ := edge_slotOf_out (w := W) (c := z0) (p := left i) (.inl rfl)
  have e₃ := edge_slotOf_next (w := W) (c := z1) (p := right i) (.inl hij'.symm)
  rw [h₀₁] at e₁
  rw [h₀₂] at e₂
  rw [h₁₂] at e₃
  simp [slotOf, slotAt, W, z0, z1, z2, left_ne_right, hrj] at e₁ e₂ e₃ ⊢
  refine .trans _ _ _ (.rel _ _ (.inl e₁)) (.trans _ _ _ (.rel _ _ (.inr (pass 2).1))
    (.trans _ _ _ (.rel _ _ (.inl e₂)) (.trans _ _ _ (.rel _ _ (.inr (pass 0).2))
      (.rel _ _ (.inl e₃)))))

/-- The `A`-smoothing at the second letter of index `i` deletes it. -/
theorem isIso_smooth_hookDiagram (hw : IsFull w) (i j : Fin (n - 1)) :
    ((hookDiagram i ((j, true) :: (i, true) :: w)).smooth
      (1 : Fin (w.length + 2)) false).IsIso (hookDiagram i ((j, true) :: w)) := by
  set W : BraidWord n := (i, true) :: (j, true) :: (i, true) :: w
  let π : Fin W.length → Fin 3 := fun d => if (d : ℕ) = 0 then 1 else 0
  let c : Fin (w.length + 3) := ⟨2, by omega⟩
  have h₁ := isContraction_smooth_of_eq (D := W.closureDiagram.toUnorientedDiagram) (π := π)
    (c := (0 : Fin (w.length + 3))) (b := true) rfl
  have h₂ := isContraction_deleteLetter (w := W) (w' := (i, true) :: (j, true) :: w)
    (e := c.succAbove) (c := c) (π := π) (Fin.strictMono_succAbove c)
    (fun (d : Fin (w.length + 2)) => Fin.cases rfl (fun d => Fin.cases rfl
      (fun d => by simp [c, W, Fin.succAbove, Fin.lt_def]) d) d)
    (fun (d : Fin (w.length + 3)) => mem_range_succAbove.trans (Fin.ne_iff_vne _ _).symm)
    rfl ((hw.cons _).cons _) rfl
  refine h₁.isIso_smooth h₂ (c := (1 : Fin (w.length + 2)))
    (c' := (0 : Fin (w.length + 2))) rfl rfl (Set.ext fun x => ?_)
  refine (and_congr mem_range_unskip (Set.mem_singleton_iff.trans Fin.ext_iff).not).trans
    (Iff.trans ?_ (and_congr mem_range_succAbove
      (Set.mem_singleton_iff.trans Fin.ext_iff).not).symm)
  show ((x : ℕ) ≠ 0 ∧ (x : ℕ) ≠ 2) ↔ (x : ℕ) ≠ 2 ∧ (x : ℕ) ≠ 0
  exact and_comm

/-- Smoothing the letter between two cup-caps of index `i` in the `A` way leaves the two
cup-caps. -/
theorem isIso_smooth_smooth_hookDiagram (hw : IsFull w) (i j : Fin (n - 1)) :
    (((hookDiagram i ((j, true) :: (i, true) :: w)).smooth
      (1 : Fin (w.length + 2)) true).smooth (0 : Fin (w.length + 1)) false).IsIso
      ((hookDiagram i ((i, true) :: w)).smooth (0 : Fin (w.length + 1)) true) := by
  set W : BraidWord n := (i, true) :: (j, true) :: (i, true) :: w
  let π : Fin W.length → Fin 3 := fun d => if (d : ℕ) = 1 then 0 else 1
  let c : Fin (w.length + 3) := 1
  have h₁ := (isContraction_smooth_of_eq (D := W.closureDiagram.toUnorientedDiagram) (π := π)
    (c := (0 : Fin (w.length + 3))) (b := true) rfl).smooth (c := (1 : Fin (w.length + 2)))
    (b := true) rfl
  have h₂ := (isContraction_deleteLetter (w := W) (w' := (i, true) :: (i, true) :: w)
    (e := c.succAbove) (c := c) (π := π) (Fin.strictMono_succAbove c)
    (fun (d : Fin (w.length + 2)) => Fin.cases rfl
      (fun d => by simp [c, W, Fin.succAbove, Fin.lt_def]) d)
    (fun (d : Fin (w.length + 3)) => mem_range_succAbove.trans (Fin.ne_iff_vne _ _).symm)
    rfl ((hw.cons _).cons _) rfl).smooth (c := (0 : Fin (w.length + 2))) (b := true) rfl
  refine h₁.isIso_smooth h₂ (c := (0 : Fin (w.length + 1)))
    (c' := (0 : Fin (w.length + 1))) rfl rfl (Set.ext fun x => ?_)
  erw [range_comp_unskip (isContraction_smooth _ _).injective]
  refine (and_congr (and_congr mem_range_unskip (Set.mem_singleton_iff.trans Fin.ext_iff).not)
    (Set.mem_singleton_iff.trans Fin.ext_iff).not).trans ?_
  erw [range_comp_unskip (Fin.strictMono_succAbove c).injective]
  refine Iff.trans ?_ (and_congr (and_congr mem_range_succAbove
    (Set.mem_singleton_iff.trans Fin.ext_iff).not)
    (Set.mem_singleton_iff.trans Fin.ext_iff).not).symm
  show (((x : ℕ) ≠ 0 ∧ (x : ℕ) ≠ 2) ∧ (x : ℕ) ≠ 1) ↔
    ((x : ℕ) ≠ 1 ∧ (x : ℕ) ≠ 0) ∧ (x : ℕ) ≠ 2
  tauto

theorem isIso_hookDiagram_switchCrossing (i j : Fin (n - 1)) (w : BraidWord n) :
    ((hookDiagram i ((j, true) :: (i, true) :: w)).switchCrossing
      (1 : Fin (w.length + 2))).IsIso (hookDiagram i ((j, true) :: (i, false) :: w)) := by
  set W : BraidWord n := (i, true) :: (j, true) :: (i, true) :: w
  let z0 : Fin W.length := (0 : Fin (w.length + 3))
  let z2 : Fin W.length := ⟨2, by simp [W]⟩
  have h := (isIso_switchCrossing_flipAt (w := W) (c₀ := z2) rfl).1 z0 true
  have hword : W.flipAt {z2} = (i, true) :: (j, true) :: (i, false) :: w := by
    refine List.ext_getElem (by simp [length_flipAt, W]) fun k h₁ h₂ => ?_
    simp only [flipAt, List.getElem_ofFn, List.get_eq_getElem, z2, W, Finset.mem_singleton,
      Fin.ext_iff]
    rcases k with _ | _ | _ | k <;> simp
  rw [smooth_congr hword (c' := (0 : Fin (w.length + 3))) rfl] at h
  have hrot := UnorientedDiagram.smooth_rotate W.closureDiagram.toUnorientedDiagram
    (k := fun d : Fin W.length => if d = z2 then 1 else 0) (c := z0) true
    (if_neg fun h => absurd (congrArg Fin.val h) (by simp [z0, z2, W]))
  unfold switchCrossing at h
  erw [hrot] at h
  refine Eq.mpr (congrArg (fun k => IsIso ((hookDiagram i ((j, true) :: (i, true) :: w)).rotate k)
    _) ?_) h
  funext d
  change Fin (w.length + 2) at d
  obtain ⟨u, hu, hval⟩ : ∃ u : Fin W.length, ((skipEquiv z0).symm d : Fin W.length) = u ∧
      (u : ℕ) = (d : ℕ) + 1 := ⟨_, rfl, rfl⟩
  show (if d = 1 then (1 : Fin 4) else 0) =
    (fun x : Fin W.length => if x = z2 then (1 : Fin 4) else 0)
      ((skipEquiv z0).symm d : Fin W.length)
  rw [hu]
  have : d = 1 ↔ u = z2 := by
    rw [Fin.ext_iff, Fin.ext_iff, hval]
    show (d : ℕ) = 1 ↔ (d : ℕ) + 1 = 2
    omega
  by_cases h1 : d = 1
  · simp [h1, this.1 h1]
  · simp [h1, this.not.1 h1]

end Neighbours

end BraidWord

end Canon
