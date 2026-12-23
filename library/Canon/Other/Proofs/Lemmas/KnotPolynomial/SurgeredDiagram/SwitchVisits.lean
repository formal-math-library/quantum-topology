import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Switch
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.FlatPlanar
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Planar
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Value
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SurgeredDiagram.Colouring

/-!
# The visits of a diagram with a crossing of a component with itself switched

Switching a crossing exchanges its two visits and moves nothing else on the way round the link.
When both strands there lie on one component, no number of passages under another component
changes and the writhe of that component with itself changes by twice the sign.

## Main results

* `Canon.LinkDiagram.nextVisit_switchCrossing`
* `Canon.LinkDiagram.edgeStart_switchCrossing`
* `Canon.LinkDiagram.IsPlanar.switchCrossing`
-/

noncomputable section

open Function Finset

namespace Canon.LinkDiagram

variable {D : LinkDiagram} (x : Fin D.numCrossings)

/-- The turn of the slots by a switch, from the new ones to the old. -/
def switchSlot : Equiv.Perm (Fin D.numCrossings × Fin 4) :=
  D.rotateSlots fun d => if d = x then (if D.isPositive x then 3 else 1) else 0

theorem switchSlot_apply (y : Fin D.numCrossings × Fin 4) :
    switchSlot x y = (y.1, y.2 + if y.1 = x then (if D.isPositive x then 3 else 1) else 0) := rfl

theorem switchSlot_apply_of_ne {y : Fin D.numCrossings × Fin 4} (h : y.1 ≠ x) :
    switchSlot x y = y := by
  rw [switchSlot_apply, if_neg h, add_zero]

theorem switchSlot_edge (y : Fin D.numCrossings × Fin 4) :
    switchSlot x ((D.switchCrossing x).edge y) = D.edge (switchSlot x y) :=
  (switchSlot x).apply_symm_apply _

theorem visitOfSlot_switchCrossing (y : Fin D.numCrossings × Fin 4) :
    (D.switchCrossing x).visitOfSlot y = switchVisit x (D.visitOfSlot (switchSlot x y)) := by
  obtain ⟨d, s⟩ := y
  by_cases h : d = x
  · subst h
    cases hp : D.isPositive d <;> fin_cases s <;>
      simp [visitOfSlot, switchVisit, switchSlot_apply, hp] <;> rfl
  · rw [switchSlot_apply_of_ne x (y := (d, s)) h]
    simp [visitOfSlot, switchVisit, h]
    rfl

theorem switchSlot_outSlot (v : Fin D.numCrossings × Bool) :
    switchSlot x ((switchVisit x v).1,
        (D.switchCrossing x).outSlot (switchVisit x v).1 (switchVisit x v).2) =
      (v.1, D.outSlot v.1 v.2) := by
  obtain ⟨d, b⟩ := v
  rw [switchSlot_apply]
  refine Prod.ext rfl ?_
  show (D.switchCrossing x).outSlot d (if d = x then !b else b) +
    (if d = x then (if D.isPositive x then 3 else 1) else 0 : Fin 4) = D.outSlot d b
  exact (outSlot_switchCrossing x d _).trans (by split_ifs <;> simp)

theorem isOutgoing_switchSlot (y : Fin D.numCrossings × Fin 4) :
    (D.switchCrossing x).isOutgoing y = D.isOutgoing (switchSlot x y) := by
  obtain ⟨d, s⟩ := y
  by_cases h : d = x
  · subst h
    cases hp : D.isPositive d <;> fin_cases s <;>
      simp [isOutgoing, switchCrossing, switchSlot_apply, hp]
  · rw [switchSlot_apply_of_ne x (y := (d, s)) h]
    simp [isOutgoing, switchCrossing, h]

/-- The way round the link is kept. -/
theorem nextVisit_switchCrossing (v : Fin D.numCrossings × Bool) :
    (D.switchCrossing x).nextVisit (switchVisit x v) = switchVisit x (D.nextVisit v) := by
  refine (visitOfSlot_switchCrossing x ((D.switchCrossing x).edge ((switchVisit x v).1,
    (D.switchCrossing x).outSlot (switchVisit x v).1 (switchVisit x v).2))).trans ?_
  refine congrArg (fun z => switchVisit x (D.visitOfSlot z)) ?_
  exact (switchSlot_edge x _).trans (congrArg D.edge (switchSlot_outSlot x v))

theorem iterate_nextVisit_switchCrossing (n : ℕ) (v : Fin D.numCrossings × Bool) :
    (D.switchCrossing x).nextVisit^[n] (switchVisit x v) = switchVisit x (D.nextVisit^[n] v) :=
  ((show Semiconj (switchVisit x) D.nextVisit (D.switchCrossing x).nextVisit from
    fun v => (nextVisit_switchCrossing x v).symm).iterate_right n v).symm

theorem nextVisit_symm_switchCrossing (v : Fin D.numCrossings × Bool) :
    (D.switchCrossing x).nextVisit.symm (switchVisit x v) =
      switchVisit x (D.nextVisit.symm v) := by
  exact (D.switchCrossing x).nextVisit.symm_apply_eq.2
    ((nextVisit_switchCrossing x (D.nextVisit.symm v)).trans
      (congrArg _ (D.nextVisit.apply_symm_apply v))).symm

theorem minimalPeriod_switchCrossing (v : Fin D.numCrossings × Bool) :
    minimalPeriod (D.switchCrossing x).nextVisit (switchVisit x v) =
      minimalPeriod D.nextVisit v := by
  refine minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
  show (D.switchCrossing x).nextVisit^[n] (switchVisit x v) = switchVisit x v ↔ _
  rw [iterate_nextVisit_switchCrossing]
  exact (switchVisit_involutive x).injective.eq_iff

/-- Two visits lie on one component after the switch exactly when they did before. -/
theorem componentAt_switchCrossing_eq_iff (v w : Fin D.numCrossings × Bool) :
    (D.switchCrossing x).componentAt (switchVisit x v) =
        (D.switchCrossing x).componentAt (switchVisit x w) ↔
      D.componentAt v = D.componentAt w := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨n, hn⟩ := (D.switchCrossing x).exists_iterate_nextVisit h
    rw [iterate_nextVisit_switchCrossing] at hn
    have := (switchVisit_involutive x).injective hn
    rw [← this, componentAt_iterate_nextVisit]
  · obtain ⟨n, rfl⟩ := D.exists_iterate_nextVisit h
    exact ((congrArg (D.switchCrossing x).componentAt
      (iterate_nextVisit_switchCrossing x n v).symm).trans
        ((D.switchCrossing x).componentAt_iterate_nextVisit n _)).symm

theorem edgeStart_switchCrossing (y : Fin D.numCrossings × Fin 4) :
    (D.switchCrossing x).edgeStart y = switchVisit x (D.edgeStart (switchSlot x y)) := by
  show (if (D.switchCrossing x).isOutgoing y then (D.switchCrossing x).visitOfSlot y
    else (D.switchCrossing x).nextVisit.symm ((D.switchCrossing x).visitOfSlot y)) =
      switchVisit x (if D.isOutgoing (switchSlot x y) then D.visitOfSlot (switchSlot x y)
        else D.nextVisit.symm (D.visitOfSlot (switchSlot x y)))
  cases h : D.isOutgoing (switchSlot x y)
  · exact (if_neg (by rw [isOutgoing_switchSlot, h]; simp)).trans
      ((congrArg _ (visitOfSlot_switchCrossing x y)).trans (nextVisit_symm_switchCrossing x _))
  · exact (if_pos (by rw [isOutgoing_switchSlot, h])).trans (visitOfSlot_switchCrossing x y)

theorem sign_switchCrossing (d : Fin D.numCrossings) :
    (D.switchCrossing x).sign d = if d = x then -D.sign d else D.sign d := by
  by_cases h : d = x
  · subst h
    cases hp : D.isPositive d <;> simp [sign, switchCrossing, hp]
  · simp [sign, switchCrossing, h]

theorem switchVisit_of_ne {d : Fin D.numCrossings} (h : d ≠ x) (b : Bool) :
    switchVisit x (d, b) = (d, b) := by
  simp [switchVisit, h]

/-- A planar diagram stays planar. -/
theorem IsPlanar.switchCrossing (hD : D.IsPlanar) : (D.switchCrossing x).IsPlanar :=
  (D.switchCrossing x).isPlanar_of_isFlat
    (by rw [visitPerm_switchCrossing]; exact D.isFlat_visitPerm hD)

/-- The same after the switch, with both visits named in the old diagram. -/
theorem componentAt_switchCrossing_crossing_eq_iff
    (hx : D.componentAt (x, false) = D.componentAt (x, true)) (d : Fin D.numCrossings) (b : Bool)
    (w : Fin D.numCrossings × Bool) :
    (D.switchCrossing x).componentAt (d, b) = (D.switchCrossing x).componentAt (switchVisit x w) ↔
      D.componentAt (d, b) = D.componentAt w := by
  refine (iff_of_eq (congrArg (fun v : Fin D.numCrossings × Bool =>
      (D.switchCrossing x).componentAt v = (D.switchCrossing x).componentAt (switchVisit x w))
    (switchVisit_involutive x (d, b)).symm)).trans
      ((componentAt_switchCrossing_eq_iff x (switchVisit x (d, b)) w).trans ?_)
  by_cases h : d = x
  · subst h
    cases b <;> simp [switchVisit, hx]
  · rw [switchVisit_of_ne x h]

/-- The writhe of a component with itself after switching one of the crossings of a component
with itself. -/
theorem selfWrithe_switchCrossing (hx : D.componentAt (x, false) = D.componentAt (x, true))
    (w : Fin D.numCrossings × Bool) :
    (D.switchCrossing x).selfWrithe ((D.switchCrossing x).componentAt (switchVisit x w)) =
      D.selfWrithe (D.componentAt w) -
        if D.componentAt (x, true) = D.componentAt w then 2 * D.sign x else 0 := by
  refine ((sum_filter _ _).trans (sum_congr rfl fun (d : Fin D.numCrossings) _ =>
    if_congr (and_congr (componentAt_switchCrossing_crossing_eq_iff x hx d false w)
      (componentAt_switchCrossing_crossing_eq_iff x hx d true w))
      (sign_switchCrossing x d) rfl)).trans ?_
  refine Eq.trans (add_sum_erase (univ : Finset (Fin D.numCrossings)) _ (mem_univ x)).symm ?_
  rw [selfWrithe, sum_filter, ← add_sum_erase (univ : Finset (Fin D.numCrossings))
      (fun d => if D.componentAt (d, false) = D.componentAt w ∧
        D.componentAt (d, true) = D.componentAt w then D.sign d else 0) (mem_univ x),
    if_pos rfl, hx,
    sum_congr rfl (g := fun d => if D.componentAt (d, false) = D.componentAt w ∧
      D.componentAt (d, true) = D.componentAt w then D.sign d else 0)
      fun d hd => by rw [if_neg (mem_erase.1 hd).1]]
  simp only [and_self]
  split_ifs <;> ring

/-- When nothing passes algebraically under another component, this stays so. -/
theorem underMatrix_switchCrossing_eq_zero
    (hlk : ∀ i j, i ≠ j → D.underMatrix i j = 0)
    (hx : D.componentAt (x, false) = D.componentAt (x, true))
    {i j : (D.switchCrossing x).Component} (hij : i ≠ j) :
    (D.switchCrossing x).underMatrix i j = 0 := by
  by_cases h : (∃ a, (D.switchCrossing x).componentAt (switchVisit x a) = i) ∧
      ∃ a, (D.switchCrossing x).componentAt (switchVisit x a) = j
  · obtain ⟨⟨a, rfl⟩, ⟨a', rfl⟩⟩ := h
    have hne : D.componentAt a ≠ D.componentAt a' := fun e =>
      hij ((componentAt_switchCrossing_eq_iff x a a').2 e)
    refine Eq.trans (sum_congr rfl fun (d : Fin D.numCrossings) _ => ?_) (hlk _ _ hne)
    refine (if_congr (and_congr (componentAt_switchCrossing_crossing_eq_iff x hx d false a)
      (componentAt_switchCrossing_crossing_eq_iff x hx d true a'))
      (sign_switchCrossing x d) rfl).trans ?_
    split_ifs with h₁ h₂
    · subst h₂
      exact absurd (h₁.1.symm.trans (hx.trans h₁.2)) hne
    · rfl
    · rfl
  · refine sum_eq_zero fun d _ => if_neg fun e => h ⟨⟨switchVisit x (d, false), ?_⟩,
      switchVisit x (d, true), ?_⟩
    · exact (congrArg _ (switchVisit_involutive x (d, false))).trans e.1
    · exact (congrArg _ (switchVisit_involutive x (d, true))).trans e.2

/-- When no component links another, this stays so. -/
theorem doubledLinkingMatrix_switchCrossing_eq_zero (hD : D.IsPlanar)
    (hlk : ∀ i j, i ≠ j → D.doubledLinkingMatrix i j = 0)
    (hx : D.componentAt (x, false) = D.componentAt (x, true))
    {i j : (D.switchCrossing x).Component} (hij : i ≠ j) :
    (D.switchCrossing x).doubledLinkingMatrix i j = 0 := by
  have h : ∀ {i j : (D.switchCrossing x).Component}, i ≠ j →
      (D.switchCrossing x).underMatrix i j = 0 :=
    fun h' => underMatrix_switchCrossing_eq_zero x
      (fun _ _ e => underMatrix_eq_zero hD (hlk _ _ e)) hx h'
  rw [← underMatrix_add_transpose, h hij, h hij.symm, add_zero]

end Canon.LinkDiagram
