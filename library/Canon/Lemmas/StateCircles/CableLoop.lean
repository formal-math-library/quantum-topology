import Canon.Lemmas.StateCircles.Cable
import Canon.Lemmas.Diagram.CircleCount

/-!
# One-edge loops of the blackboard cable

In the language of `Canon.Lemmas.StateCircles.Cable`, a crossing of a diagram is a *loop* of the
smoothing `a` when the two `a`-arcs at the crossing lie on one closed curve: for a dart `d` at the
crossing, `d` and `b d` lie on the same curve.  This file finds the loops of the `m`-th cable.

* `StateCircles.Cable.not_circleSetoid_pairB_of_lt`, `StateCircles.Cable.not_circleSetoid_pairB_of_gt`:
  a crossing of a grid off the antidiagonal is never a loop.
* `StateCircles.Cable.circleSetoid_pairB_iff`: for `m ≥ 2` a crossing on the antidiagonal of the
  grid at `d` is a loop exactly when `d` and the opposite dart `a (b d)` lie on the same oriented
  curve of the base diagram.
* `StateCircles.Cable.not_circleSetoid_pairB`: if the base diagram has no loops, neither has its
  cable.
-/

namespace StateCircles

namespace Cable

open Equiv

variable {H : Type*} {α a b : H → H} {t : H → Bool} (h : IsBase α a b t) (m : ℕ)

include h

omit h in
/-- Numbering the parallel copies from one side or from the other is injective. -/
theorem lam_injective (d : H) : Function.Injective (lam t m d) := fun r r' e => by
  rw [← lam_lam (t := t) m d r, e, lam_lam]

/-- Two darts of the cable lie on one closed curve of its smoothing by `a` exactly when the
second dart or its partner under the smoothing lies on the oriented curve of the first. -/
theorem circleSetoid_iff (x y : H × Fin m × Fin m) :
    circleSetoid (edge α a b t m) (pairA a m) x y ↔
      (stepPerm h m).SameCycle x y ∨ (stepPerm h m).SameCycle x (pairA a m y) := by
  have key := circleSetoid_iff_sameCycle (α := edgePerm h m) (τ := pairAPerm h m)
    (edge_edge h m) (pairA_pairA h m) x y
  have e : (stepPerm h m).SameCycle (edge α a b t m x) y ↔
      (stepPerm h m).SameCycle x (pairA a m y) := by
    have h1 := sameCycle_alpha_iff (α := edgePerm h m) (τ := pairAPerm h m)
      (edge_edge h m) (pairA_pairA h m) x (edge α a b t m y)
    have h2 : (edgePerm h m) (edge α a b t m y) = y := edge_edge h m y
    rw [h2] at h1
    have h3 : pairA a m y = stepPerm h m (edge α a b t m y) := by
      rw [stepPerm_apply, edge_edge h m]
    rw [h3, Perm.sameCycle_apply_right]
    exact h1
  exact key.trans (or_congr Iff.rfl e)

/-- Two darts of the base diagram lie on one closed curve of its smoothing by `a` exactly when the
second dart or its partner under the smoothing lies on the oriented curve of the first. -/
theorem base_circleSetoid_iff (d e : H) :
    circleSetoid α a d e ↔
      (baseStepPerm h).SameCycle d e ∨ (baseStepPerm h).SameCycle d (a e) := by
  have key := circleSetoid_iff_sameCycle (α := baseEdgePerm h) (τ := baseAPerm h)
    h.α_α h.a_a d e
  have e1 : (baseStepPerm h).SameCycle (α d) e ↔ (baseStepPerm h).SameCycle d (a e) := by
    have h1 := sameCycle_alpha_iff (α := baseEdgePerm h) (τ := baseAPerm h) h.α_α h.a_a d (α e)
    have h2 : (baseEdgePerm h) (α e) = e := h.α_α e
    rw [h2] at h1
    have h3 : a e = baseStepPerm h (α e) := by
      rw [baseStepPerm_apply, h.α_α]
    rw [h3, Perm.sameCycle_apply_right]
    exact h1
  exact key.trans (or_congr Iff.rfl e1)

/-- A dart and its partner under the smoothing lie on different oriented curves: a closed curve
is traversed once in each direction. -/
theorem not_sameCycle_a (d : H) : ¬ (baseStepPerm h).SameCycle d (a d) := by
  have key := not_sameCycle_alpha (α := baseEdgePerm h) (τ := baseAPerm h)
    h.α_α h.α_ne h.a_a h.a_ne d
  intro hs
  apply key
  have h3 : a d = baseStepPerm h (α d) := by
    rw [baseStepPerm_apply, h.α_α]
  rw [h3, Perm.sameCycle_apply_right] at hs
  exact hs

omit h in
/-- The curve and copy of a dart before the antidiagonal of its grid. -/
theorem phi_of_lt (d : H) (r s : Fin m) (hrs : (r : ℕ) + s < m) :
    phi b t m (d, r, s) = (d, lam t m d ⟨r + s, hrs⟩) := dif_pos hrs

omit h in
/-- The curve and copy of a dart beyond the antidiagonal of its grid. -/
theorem phi_of_le (d : H) (r s : Fin m) (hrs : m ≤ (r : ℕ) + s) :
    phi b t m (d, r, s) = (b d, lam t m (b d) ⟨2 * m - 1 - r - s, by omega⟩) :=
  dif_neg (not_lt.mpr hrs)

/-- Below the antidiagonal of a grid the two `a`-arcs at a crossing lie on neighbouring copies of
one curve. -/
theorem phi_pairB_of_lt (d : H) (r s : Fin m) (hrs : (r : ℕ) + s + 1 < m) :
    phi b t m (pairB b m (d, r, s)) = (d, lam t m d ⟨r + s + 1, hrs⟩) := by
  have h1 : m ≤ ((s.rev : Fin m) : ℕ) + (r.rev : Fin m) := by
    rw [Fin.val_rev, Fin.val_rev]
    omega
  show phi b t m (b d, s.rev, r.rev) = _
  rw [phi_of_le m (b d) s.rev r.rev h1, h.b_b]
  congr 2
  apply Fin.ext
  simp only [Fin.val_rev]
  omega

/-- Below the antidiagonal of a grid the opposite dart lies on the next copy of the curve through
the partner of the dart. -/
theorem phi_pairA_pairB_of_lt (d : H) (r s : Fin m) (hrs : (r : ℕ) + s + 1 < m) :
    phi b t m (pairA a m (pairB b m (d, r, s))) = (a d, lam t m (a d) ⟨r + s + 1, hrs⟩) := by
  have h1 : m ≤ ((r.rev : Fin m) : ℕ) + (s.rev : Fin m) := by
    rw [Fin.val_rev, Fin.val_rev]
    omega
  show phi b t m (a (b d), r.rev, s.rev) = _
  rw [phi_of_le m (a (b d)) r.rev s.rev h1, b_a_b h]
  congr 2
  apply Fin.ext
  simp only [Fin.val_rev]
  omega

/-- **Off the antidiagonal there are no loops**: below it. -/
theorem not_circleSetoid_pairB_of_lt (d : H) (r s : Fin m) (hrs : (r : ℕ) + s + 1 < m) :
    ¬ circleSetoid (edge α a b t m) (pairA a m) (d, r, s) (pairB b m (d, r, s)) := by
  rw [circleSetoid_iff h m, sameCycle_iff h m, sameCycle_iff h m,
    phi_of_lt m d r s (by omega), phi_pairB_of_lt h m d r s hrs,
    phi_pairA_pairB_of_lt h m d r s hrs]
  rintro (⟨_, h2⟩ | ⟨h1, _⟩)
  · have := lam_injective m d h2
    have := congrArg Fin.val this
    simp only at this
    omega
  · exact not_sameCycle_a h d h1

/-- **Off the antidiagonal there are no loops**: above it. -/
theorem not_circleSetoid_pairB_of_gt (d : H) (r s : Fin m) (hrs : m < (r : ℕ) + s + 1) :
    ¬ circleSetoid (edge α a b t m) (pairA a m) (d, r, s) (pairB b m (d, r, s)) := by
  intro hl
  have key := not_circleSetoid_pairB_of_lt h m (b d) s.rev r.rev (by
    rw [Fin.val_rev, Fin.val_rev]
    omega)
  apply key
  have e : pairB b m (b d, s.rev, r.rev) = (d, r, s) := pairB_pairB h m (d, r, s)
  rw [e]
  exact Setoid.symm' _ hl

omit h in
/-- On the antidiagonal of a grid both `a`-arcs at a crossing lie on the last copies of their
curves: the second arc. -/
theorem phi_pairB_of_eq (d : H) (r s : Fin m) (hrs : (r : ℕ) + s + 1 = m) :
    phi b t m (pairB b m (d, r, s)) = (b d, lam t m (b d) ⟨m - 1, by omega⟩) := by
  have h1 : ((s.rev : Fin m) : ℕ) + (r.rev : Fin m) < m := by
    rw [Fin.val_rev, Fin.val_rev]
    omega
  show phi b t m (b d, s.rev, r.rev) = _
  rw [phi_of_lt m (b d) s.rev r.rev h1]
  congr 2
  apply Fin.ext
  simp only [Fin.val_rev]
  omega

omit h in
/-- On the antidiagonal of a grid the opposite dart lies on the last copy of its curve. -/
theorem phi_pairA_pairB_of_eq (d : H) (r s : Fin m) (hrs : (r : ℕ) + s + 1 = m) :
    phi b t m (pairA a m (pairB b m (d, r, s))) =
      (a (b d), lam t m (a (b d)) ⟨m - 1, by omega⟩) := by
  have h1 : ((r.rev : Fin m) : ℕ) + (s.rev : Fin m) < m := by
    rw [Fin.val_rev, Fin.val_rev]
    omega
  show phi b t m (a (b d), r.rev, s.rev) = _
  rw [phi_of_lt m (a (b d)) r.rev s.rev h1]
  congr 2
  apply Fin.ext
  simp only [Fin.val_rev]
  omega

/-- **Loops on the antidiagonal.** For `m ≥ 2`, a crossing on the antidiagonal of the grid at `d`
is a loop of the cable exactly when `d` and the opposite dart lie on one oriented curve of the
base diagram. -/
theorem circleSetoid_pairB_iff (hm : 2 ≤ m) (d : H) (r s : Fin m) (hrs : (r : ℕ) + s + 1 = m) :
    circleSetoid (edge α a b t m) (pairA a m) (d, r, s) (pairB b m (d, r, s)) ↔
      (baseStepPerm h).SameCycle d (a (b d)) := by
  rw [circleSetoid_iff h m, sameCycle_iff h m, sameCycle_iff h m,
    phi_of_lt m d r s (by omega), phi_pairB_of_eq m d r s hrs,
    phi_pairA_pairB_of_eq m d r s hrs]
  have e1 : (⟨(r : ℕ) + s, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by simp only; omega)
  rw [e1]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · exfalso
      simp only at h2
      unfold lam at h2
      rw [h.t_b] at h2
      cases ht : t d <;> simp only [ht, Bool.not_true, Bool.not_false, if_true, if_false,
        Bool.false_eq_true] at h2
      · have := congrArg Fin.val h2
        simp only [Fin.val_rev] at this
        omega
      · have := congrArg Fin.val h2
        simp only [Fin.val_rev] at this
        omega
    · exact h1
  · intro h1
    refine Or.inr ⟨h1, ?_⟩
    simp only
    unfold lam
    rw [t_ab h]

/-- A loop of the cable lies over a loop of the base diagram. -/
theorem circleSetoid_of_circleSetoid_pairB (x : H × Fin m × Fin m)
    (hl : circleSetoid (edge α a b t m) (pairA a m) x (pairB b m x)) :
    circleSetoid α a x.1 (b x.1) := by
  obtain ⟨d, r, s⟩ := x
  rcases lt_trichotomy ((r : ℕ) + s + 1) m with hrs | hrs | hrs
  · exact absurd hl (not_circleSetoid_pairB_of_lt h m d r s hrs)
  · rw [circleSetoid_iff h m, sameCycle_iff h m, sameCycle_iff h m,
      phi_of_lt m d r s (by omega), phi_pairB_of_eq m d r s hrs,
      phi_pairA_pairB_of_eq m d r s hrs] at hl
    rw [base_circleSetoid_iff h]
    rcases hl with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  · exact absurd hl (not_circleSetoid_pairB_of_gt h m d r s hrs)

/-- **The cable of a diagram without loops has no loops.** -/
theorem not_circleSetoid_pairB (hD : ∀ d, ¬ circleSetoid α a d (b d)) (x : H × Fin m × Fin m) :
    ¬ circleSetoid (edge α a b t m) (pairA a m) x (pairB b m x) := fun hl =>
  hD x.1 (circleSetoid_of_circleSetoid_pairB h m x hl)

end Cable

end StateCircles
