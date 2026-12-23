import Canon.Lemmas.StateCircles.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# State circles of an alternating diagram are its faces

In the language of `Canon.Lemmas.StateCircles.Basic`, let `α` be the edge involution on the darts
of a diagram and let `a`, `b` be its two smoothings.  Suppose the darts are split into *over* and
*under* darts by `ov : H → Bool`, and that `α`, `a` and `b` all exchange the two kinds.  For `a`
and `b` this says that every smoothing arc at a crossing joins an end of the over strand to an
end of the under strand; for `α` it says that the diagram is alternating.

Let `φ` be the permutation of the darts with `φ d = a (α d)` on over darts and `φ d = b (α d)` on
under darts.  For a diagram drawn on an oriented surface this is the permutation whose cycles are
the faces.  The main result `StateCircles.card_sameCycle_eq_numCircles_add` says that the number
of cycles of `φ` is the number of all-`a` circles plus the number of all-`b` circles.
-/

namespace StateCircles

variable {H : Type*}

/-- The dart itself if it is of the kind `k`, and the other end of its edge otherwise. -/
def kindEnd (α : H → H) (ov : H → Bool) (k : Bool) (d : H) : H := if ov d = k then d else α d

/-- If `α` exchanges the two kinds of darts, `kindEnd α ov k d` is of kind `k`. -/
theorem ov_kindEnd {α : H → H} {ov : H → Bool} (hαov : ∀ d, ov (α d) = !ov d) (k : Bool)
    (d : H) : ov (kindEnd α ov k d) = k := by
  unfold kindEnd
  split_ifs with h
  · exact h
  · rw [hαov]
    cases hd : ov d <;> cases k <;> simp_all

/-- Two darts on one circle of the smoothing `a` have their ends of kind `k` on one cycle of any
permutation `φ` that agrees with `a ∘ α` on the darts of kind `k`. -/
theorem sameCycle_kindEnd_of_circle {α a : H → H} {ov : H → Bool} {φ : Equiv.Perm H} {k : Bool}
    (hα : ∀ d, α (α d) = d) (ha : ∀ d, a (a d) = d) (hαov : ∀ d, ov (α d) = !ov d)
    (haov : ∀ d, ov (a d) = !ov d) (hφ : ∀ d, ov d = k → φ d = a (α d)) {x y : H}
    (h : circleSetoid α a x y) : φ.SameCycle (kindEnd α ov k x) (kindEnd α ov k y) := by
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · by_cases hx : ov x = k
      · have hαx : ¬ ov (α x) = k := by
          rw [hαov, hx]; cases k <;> simp
        simp only [kindEnd, hx, hαx, if_true, if_false, hα]
        exact Equiv.Perm.SameCycle.refl _ _
      · have hαx : ov (α x) = k := by
          rw [hαov]; cases hd : ov x <;> cases k <;> simp_all
        simp only [kindEnd, hx, hαx, if_true, if_false]
        exact Equiv.Perm.SameCycle.refl _ _
    · by_cases hx : ov x = k
      · have hax : ¬ ov (a x) = k := by
          rw [haov, hx]; cases k <;> simp
        have hαax : ov (α (a x)) = k := by
          rw [hαov, haov, hx]; cases k <;> simp
        simp only [kindEnd, hx, hax, if_true, if_false]
        have : φ (α (a x)) = x := by rw [hφ _ hαax, hα, ha]
        exact ⟨-1, by rw [zpow_neg_one, Equiv.Perm.inv_eq_iff_eq]; exact this.symm⟩
      · have hax : ov (a x) = k := by
          rw [haov]; cases hd : ov x <;> cases k <;> simp_all
        have hαx : ov (α x) = k := by
          rw [hαov]; cases hd : ov x <;> cases k <;> simp_all
        simp only [kindEnd, hx, hax, if_true, if_false]
        exact ⟨1, by rw [zpow_one, hφ _ hαx, hα]⟩
  | refl x => exact Equiv.Perm.SameCycle.refl _ _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- Along a cycle of `φ` the kind of a dart is constant and, when `φ` agrees with `a ∘ α` on darts
of kind `k`, a cycle through a dart of kind `k` stays on one circle of the smoothing `a`. -/
theorem circle_of_sameCycle [Finite H] {α a : H → H} {ov : H → Bool} {φ : Equiv.Perm H}
    {k : Bool} (hαov : ∀ d, ov (α d) = !ov d) (haov : ∀ d, ov (a d) = !ov d)
    (hφ : ∀ d, ov d = k → φ d = a (α d)) {x y : H} (hx : ov x = k) (h : φ.SameCycle x y) :
    ov y = k ∧ circleSetoid α a x y := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction i with
  | zero => exact ⟨hx, (circleSetoid α a).refl' _⟩
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hφ _ ih.1]
    refine ⟨?_, ?_⟩
    · rw [haov, hαov, ih.1]; cases k <;> simp
    · refine (circleSetoid α a).trans' ih.2
        ((circleSetoid α a).trans' (Relation.EqvGen.rel _ _ (Or.inl rfl)) ?_)
      exact Relation.EqvGen.rel _ _ (Or.inr rfl)

/-- **Faces of an alternating diagram.**  If the edge involution `α` and the two smoothings `a`, `b`
all exchange over darts and under darts, and `φ` is the permutation equal to `a ∘ α` on over
darts and to `b ∘ α` on under darts, then the number of cycles of `φ` is the number of all-`a`
circles plus the number of all-`b` circles. -/
theorem card_sameCycle_eq_numCircles_add [Finite H] {α a b : H → H} {ov : H → Bool}
    {φ : Equiv.Perm H} (hα : ∀ d, α (α d) = d) (ha : ∀ d, a (a d) = d) (hb : ∀ d, b (b d) = d)
    (hαov : ∀ d, ov (α d) = !ov d) (haov : ∀ d, ov (a d) = !ov d)
    (hbov : ∀ d, ov (b d) = !ov d) (hφ : ∀ d, φ d = if ov d then a (α d) else b (α d)) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid φ)) = numCircles α a + numCircles α b := by
  have hφa : ∀ d, ov d = true → φ d = a (α d) := fun d hd => by rw [hφ, if_pos hd]
  have hφb : ∀ d, ov d = false → φ d = b (α d) := fun d hd => by
    rw [hφ, if_neg (by simp [hd])]
  let F : Quotient (Equiv.Perm.SameCycle.setoid φ) →
      Quotient (circleSetoid α a) ⊕ Quotient (circleSetoid α b) :=
    Quotient.lift
      (fun d => if ov d then Sum.inl (Quotient.mk (circleSetoid α a) d)
        else Sum.inr (Quotient.mk (circleSetoid α b) d))
      (by
        intro x y hxy
        have hxy' : φ.SameCycle x y := hxy
        cases hx : ov x
        · obtain ⟨hy, hc⟩ := circle_of_sameCycle hαov hbov hφb hx hxy'
          simp only [hy, Bool.false_eq_true, if_false]
          exact congrArg Sum.inr (Quotient.sound hc)
        · obtain ⟨hy, hc⟩ := circle_of_sameCycle hαov haov hφa hx hxy'
          simp only [hy, if_true]
          exact congrArg Sum.inl (Quotient.sound hc))
  have hF : Function.Bijective F := by
    constructor
    · intro p q
      induction p using Quotient.inductionOn with
      | _ x =>
      induction q using Quotient.inductionOn with
      | _ y =>
      intro h
      apply Quotient.sound
      change φ.SameCycle x y
      have h' : (if ov x then Sum.inl (Quotient.mk (circleSetoid α a) x)
            else Sum.inr (Quotient.mk (circleSetoid α b) x)) =
          (if ov y then Sum.inl (Quotient.mk (circleSetoid α a) y)
            else Sum.inr (Quotient.mk (circleSetoid α b) y)) := h
      cases hx : ov x <;> cases hy : ov y <;>
        simp only [hx, hy, Bool.false_eq_true, if_false, if_true] at h'
      · have hc : circleSetoid α b x y := Quotient.exact (Sum.inr.inj h')
        have := sameCycle_kindEnd_of_circle (k := false) hα hb hαov hbov hφb hc
        simpa [kindEnd, hx, hy] using this
      · exact absurd h' (by simp)
      · exact absurd h' (by simp)
      · have hc : circleSetoid α a x y := Quotient.exact (Sum.inl.inj h')
        have := sameCycle_kindEnd_of_circle (k := true) hα ha hαov haov hφa hc
        simpa [kindEnd, hx, hy] using this
    · rintro (q | q)
      · induction q using Quotient.inductionOn with
        | _ d =>
        refine ⟨Quotient.mk _ (kindEnd α ov true d), ?_⟩
        change (if ov (kindEnd α ov true d) then
            Sum.inl (Quotient.mk (circleSetoid α a) (kindEnd α ov true d))
          else Sum.inr (Quotient.mk (circleSetoid α b) (kindEnd α ov true d))) = _
        rw [if_pos (ov_kindEnd hαov true d)]
        refine congrArg Sum.inl (Quotient.sound ?_)
        unfold kindEnd
        split_ifs
        · exact (circleSetoid α a).refl' _
        · exact (circleSetoid α a).symm' (Relation.EqvGen.rel _ _ (Or.inl rfl))
      · induction q using Quotient.inductionOn with
        | _ d =>
        refine ⟨Quotient.mk _ (kindEnd α ov false d), ?_⟩
        change (if ov (kindEnd α ov false d) then
            Sum.inl (Quotient.mk (circleSetoid α a) (kindEnd α ov false d))
          else Sum.inr (Quotient.mk (circleSetoid α b) (kindEnd α ov false d))) = _
        rw [if_neg (by simp [ov_kindEnd hαov false d])]
        refine congrArg Sum.inr (Quotient.sound ?_)
        unfold kindEnd
        split_ifs
        · exact (circleSetoid α b).refl' _
        · exact (circleSetoid α b).symm' (Relation.EqvGen.rel _ _ (Or.inl rfl))
  rw [Nat.card_eq_of_bijective F hF, Nat.card_sum]
  rfl

end StateCircles
