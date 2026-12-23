import Canon.Lemmas.StateCircles.Cable
import Canon.Lemmas.Perm.CycleEmbedding

/-!
# Faces of the blackboard cable

In the language of `Canon.Lemmas.StateCircles.Cable`, the bit `t d` of a dart `d` tells which of
`a d`, `b d` is the next dart counterclockwise at the crossing of `d`, so that the faces of a
diagram are the cycles of the permutation "follow an arc, then turn to the next dart".  This file
describes the faces of the `m`-th cable:

* `StateCircles.Cable.facePerm_corner`: each face of the base diagram gives a face of the cable,
  through the darts at the corners of the grids;
* `StateCircles.Cable.facePerm_pow_four`: every other face of the cable is a quadrilateral, a
  square inside a grid or a strip between two parallel strands;
* `StateCircles.Cable.card_add_card_cycles_baseFacePerm_le`: hence the cable has at least as many
  faces as the base diagram has faces, plus a quarter of the number of the remaining darts.
-/

namespace StateCircles

namespace Cable

open Equiv

variable {H : Type*}

section Defs

variable (a b : H → H) (t : H → Bool) (m : ℕ)

/-- The next dart counterclockwise at the same crossing of the cable. -/
def rot (x : H × Fin m × Fin m) : H × Fin m × Fin m :=
  if t x.1 then pairA a m x else pairB b m x

/-- The next dart clockwise at the same crossing of the cable. -/
def rotInv (x : H × Fin m × Fin m) : H × Fin m × Fin m :=
  if t x.1 then pairB b m x else pairA a m x

/-- The next dart counterclockwise at the same crossing of the base diagram. -/
def baseRot (d : H) : H := if t d then a d else b d

/-- The next dart clockwise at the same crossing of the base diagram. -/
def baseRotInv (d : H) : H := if t d then b d else a d

/-- The dart of the cable at the outer corner of a grid that lies on the face of the base diagram
to the right of `d`. -/
def corner (hm : 0 < m) (d : H) : H × Fin m × Fin m :=
  (d, if t d then ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ else ⟨0, hm⟩, ⟨0, hm⟩)

end Defs

variable {α a b : H → H} {t : H → Bool} (h : IsBase α a b t) (m : ℕ)

include h

/-- A quarter turn clockwise undoes a quarter turn counterclockwise. -/
theorem rotInv_rot (x : H × Fin m × Fin m) : rotInv a b t m (rot a b t m x) = x := by
  obtain ⟨d, r, s⟩ := x
  unfold rot rotInv
  cases ht : t d
  · simp only [Bool.false_eq_true, if_false]
    have e : t (pairB b m (d, r, s)).1 = true := by
      show t (b d) = true
      rw [h.t_b, ht]
      rfl
    rw [if_pos e, pairB_pairB h]
  · simp only [if_true]
    have e : ¬ t (pairA a m (d, r, s)).1 = true := by
      show ¬ t (a d) = true
      rw [h.t_a, ht]
      simp
    rw [if_neg e, pairA_pairA h]

/-- A quarter turn counterclockwise undoes a quarter turn clockwise. -/
theorem rot_rotInv (x : H × Fin m × Fin m) : rot a b t m (rotInv a b t m x) = x := by
  obtain ⟨d, r, s⟩ := x
  unfold rot rotInv
  cases ht : t d
  · simp only [Bool.false_eq_true, if_false]
    have e : t (pairA a m (d, r, s)).1 = true := by
      show t (a d) = true
      rw [h.t_a, ht]
      rfl
    rw [if_pos e, pairA_pairA h]
  · simp only [if_true]
    have e : ¬ t (pairB b m (d, r, s)).1 = true := by
      show ¬ t (b d) = true
      rw [h.t_b, ht]
      simp
    rw [if_neg e, pairB_pairB h]

/-- On the base diagram a quarter turn clockwise undoes a quarter turn counterclockwise. -/
theorem baseRotInv_baseRot (d : H) : baseRotInv a b t (baseRot a b t d) = d := by
  unfold baseRot baseRotInv
  cases ht : t d
  · simp only [Bool.false_eq_true, if_false]
    rw [if_pos (by rw [h.t_b, ht]; rfl), h.b_b]
  · simp only [if_true]
    rw [if_neg (by rw [h.t_a, ht]; simp), h.a_a]

/-- On the base diagram a quarter turn counterclockwise undoes a quarter turn clockwise. -/
theorem baseRot_baseRotInv (d : H) : baseRot a b t (baseRotInv a b t d) = d := by
  unfold baseRot baseRotInv
  cases ht : t d
  · simp only [Bool.false_eq_true, if_false]
    rw [if_pos (by rw [h.t_a, ht]; rfl), h.a_a]
  · simp only [if_true]
    rw [if_neg (by rw [h.t_b, ht]; simp), h.b_b]

/-- The quarter turn counterclockwise at the crossings of the cable, as a permutation. -/
def rotPerm : Perm (H × Fin m × Fin m) where
  toFun := rot a b t m
  invFun := rotInv a b t m
  left_inv := rotInv_rot h m
  right_inv := rot_rotInv h m

/-- The quarter turn counterclockwise at the crossings of the base diagram, as a permutation. -/
def baseRotPerm : Perm H where
  toFun := baseRot a b t
  invFun := baseRotInv a b t
  left_inv := baseRotInv_baseRot h
  right_inv := baseRot_baseRotInv h

/-- One step around a face of the cable: along an arc, then a quarter turn. -/
def facePerm : Perm (H × Fin m × Fin m) := rotPerm h m * edgePerm h m

/-- One step around a face of the base diagram: along an arc, then a quarter turn. -/
def baseFacePerm : Perm H := baseRotPerm h * baseEdgePerm h

/-- A face step of the cable follows an arc and then turns counterclockwise. -/
theorem facePerm_apply (x : H × Fin m × Fin m) :
    facePerm h m x = rot a b t m (edge α a b t m x) := rfl

/-- A face step of the base diagram follows an arc and then turns counterclockwise. -/
theorem baseFacePerm_apply (d : H) : baseFacePerm h d = baseRot a b t (α d) := rfl

/-- A face step from inside a grid, at a dart whose corner lies counterclockwise. -/
theorem facePerm_of_ne_zero_of_true (d : H) (r s : Fin m) (hs : (s : ℕ) ≠ 0) (ht : t d = true) :
    facePerm h m (d, r, s) =
      (b d, ⟨m - s, Nat.sub_lt s.pos (Nat.pos_of_ne_zero hs)⟩, r.rev) := by
  rw [facePerm_apply]
  have e1 : edge α a b t m (d, r, s) =
      (a (b d), r.rev, ⟨m - s, Nat.sub_lt s.pos (Nat.pos_of_ne_zero hs)⟩) := dif_neg hs
  rw [e1]
  unfold rot
  rw [if_pos (by show t (a (b d)) = true; rw [t_ab h, ht])]
  show (a (a (b d)), _, _) = _
  rw [a_a_b h]

/-- A face step from inside a grid, at a dart whose corner lies clockwise. -/
theorem facePerm_of_ne_zero_of_false (d : H) (r s : Fin m) (hs : (s : ℕ) ≠ 0)
    (ht : t d = false) :
    facePerm h m (d, r, s) = (a d, ⟨s - 1, by omega⟩, r) := by
  rw [facePerm_apply]
  have e1 : edge α a b t m (d, r, s) =
      (a (b d), r.rev, ⟨m - s, Nat.sub_lt s.pos (Nat.pos_of_ne_zero hs)⟩) := dif_neg hs
  rw [e1]
  unfold rot
  rw [if_neg (by show ¬ t (a (b d)) = true; rw [t_ab h, ht]; simp)]
  show (b (a (b d)), _, _) = _
  rw [b_a_b h]
  refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · simp only [Fin.val_rev]
    have := s.isLt
    omega
  · simp only [Fin.rev_rev]

/-- A face step from the side of a grid to a dart whose corner lies clockwise. -/
theorem facePerm_of_eq_zero_of_true (d : H) (r s : Fin m) (hs : (s : ℕ) = 0)
    (ht : t (α d) = true) :
    facePerm h m (d, r, s) = (a (α d), s, flip α t m d r) := by
  rw [facePerm_apply]
  have e1 : edge α a b t m (d, r, s) = (α d, flip α t m d r, s) := dif_pos hs
  rw [e1]
  unfold rot
  rw [if_pos (by exact ht)]
  rfl

/-- A face step from the side of a grid to a dart whose corner lies counterclockwise. -/
theorem facePerm_of_eq_zero_of_false (d : H) (r s : Fin m) (hs : (s : ℕ) = 0)
    (ht : t (α d) = false) :
    facePerm h m (d, r, s) = (b (α d), s.rev, (flip α t m d r).rev) := by
  rw [facePerm_apply]
  have e1 : edge α a b t m (d, r, s) = (α d, flip α t m d r, s) := dif_pos hs
  rw [e1]
  unfold rot
  rw [if_neg (by show ¬ t (α d) = true; rw [ht]; simp)]
  rfl

omit h in
/-- The fourth power of a permutation, applied to a point. -/
theorem pow_four_apply {X : Type*} (f : Perm X) (x : X) : (f ^ 4) x = f (f (f (f x))) := rfl

omit h in
/-- Positions are reversed along an arc whose two corners lie on the same side. -/
theorem flip_of_eq {d : H} (he : t d = t (α d)) (r : Fin m) : flip α t m d r = r.rev :=
  if_pos he

omit h in
/-- Positions are kept along an arc whose two corners lie on opposite sides. -/
theorem flip_of_ne {d : H} (he : t d ≠ t (α d)) (r : Fin m) : flip α t m d r = r :=
  if_neg he

omit h in
/-- The corner dart at a dart whose corner lies counterclockwise is in the last row. -/
theorem corner_of_true (hm : 0 < m) {d : H} (ht : t d = true) :
    corner t m hm d = (d, ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩, ⟨0, hm⟩) := by
  unfold corner
  rw [if_pos ht]

omit h in
/-- The corner dart at a dart whose corner lies clockwise is in the first row. -/
theorem corner_of_false (hm : 0 < m) {d : H} (ht : t d = false) :
    corner t m hm d = (d, ⟨0, hm⟩, ⟨0, hm⟩) := by
  unfold corner
  rw [if_neg (by rw [ht]; simp)]

/-- A square inside a grid, from a dart whose corner lies counterclockwise. -/
theorem facePerm_pow_four_of_true (d : H) (r s : Fin m) (hs : (s : ℕ) ≠ 0) (ht : t d = true)
    (hr : (r : ℕ) + 1 < m) : (facePerm h m ^ 4) (d, r, s) = (d, r, s) := by
  have hsl := s.isLt
  rw [pow_four_apply, facePerm_of_ne_zero_of_true h m d r s hs ht]
  rw [facePerm_of_ne_zero_of_false h m (b d) _ _ ?_ ?_]
  rw [facePerm_of_ne_zero_of_true h m (a (b d)) _ _ ?_ ?_]
  rw [facePerm_of_ne_zero_of_false h m (b (a (b d))) _ _ ?_ ?_]
  · rw [ab_ab h]
    refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · simp only [Fin.val_rev]
      omega
    · simp only
      omega
  · simp only [Fin.val_rev]
    omega
  · rw [h.t_b, t_ab h, ht]
    rfl
  · simp only
    omega
  · rw [t_ab h, ht]
  · simp only [Fin.val_rev]
    omega
  · rw [h.t_b, ht]
    rfl

/-- A square inside a grid, from a dart whose corner lies clockwise. -/
theorem facePerm_pow_four_of_false (d : H) (r s : Fin m) (hs : (s : ℕ) ≠ 0) (ht : t d = false)
    (hr : (r : ℕ) ≠ 0) : (facePerm h m ^ 4) (d, r, s) = (d, r, s) := by
  have hsl := s.isLt
  have hrl := r.isLt
  have e : a (b (a d)) = b d := by rw [h.a_b, h.a_a]
  rw [pow_four_apply, facePerm_of_ne_zero_of_false h m d r s hs ht]
  rw [facePerm_of_ne_zero_of_true h m (a d) _ _ hr ?_]
  rw [facePerm_of_ne_zero_of_false h m (b (a d)) _ _ ?_ ?_]
  rw [facePerm_of_ne_zero_of_true h m (a (b (a d))) _ _ ?_ ?_]
  · rw [e, h.b_b]
    refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · simp only
      omega
    · simp only [Fin.val_rev]
      omega
  · simp only
    omega
  · rw [e, h.t_b, ht]
    rfl
  · simp only [Fin.val_rev]
    omega
  · rw [h.t_b, h.t_a, ht]
    rfl
  · rw [h.t_a, ht]
    rfl

/-- A strip between two parallel strands, from the dart inside a grid whose corner lies
counterclockwise. -/
theorem facePerm_pow_four_of_true_of_eq (d : H) (r s : Fin m) (hs : (s : ℕ) ≠ 0)
    (ht : t d = true) (hr : (r : ℕ) + 1 = m) : (facePerm h m ^ 4) (d, r, s) = (d, r, s) := by
  have hsl := s.isLt
  have hr0 : ((r.rev : Fin m) : ℕ) = 0 := by
    rw [Fin.val_rev]
    omega
  have htb : t (b d) = false := by
    rw [h.t_b, ht]
    rfl
  rw [pow_four_apply, facePerm_of_ne_zero_of_true h m d r s hs ht]
  cases hte : t (α (b d))
  · have hf : t (b d) = t (α (b d)) := by rw [htb, hte]
    have hf' : t (α (b d)) = t (α (α (b d))) := by rw [h.α_α, htb, hte]
    rw [facePerm_of_eq_zero_of_false h m (b d) _ _ hr0 hte, flip_of_eq m hf]
    rw [facePerm_of_ne_zero_of_true h m (b (α (b d))) _ _ ?_ ?_]
    rw [h.b_b]
    rw [facePerm_of_eq_zero_of_false h m (α (b d)) _ _ ?_ ?_]
    · rw [flip_of_eq m hf', h.α_α, h.b_b]
      refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
      · simp only [Fin.val_rev]
        omega
      · simp only [Fin.val_rev]
        omega
    · simp only [Fin.val_rev]
      omega
    · rw [h.α_α, htb]
    · simp only [Fin.val_rev]
      omega
    · rw [h.t_b, hte]
      rfl
  · have hf : t (b d) ≠ t (α (b d)) := by rw [htb, hte]; simp
    have hf' : t (α (b d)) ≠ t (α (α (b d))) := by rw [h.α_α, htb, hte]; simp
    rw [facePerm_of_eq_zero_of_true h m (b d) _ _ hr0 hte, flip_of_ne m hf]
    rw [facePerm_of_ne_zero_of_false h m (a (α (b d))) _ _ ?_ ?_]
    rw [h.a_a]
    rw [facePerm_of_eq_zero_of_false h m (α (b d)) _ _ hr0 ?_]
    · rw [flip_of_ne m hf', h.α_α, h.b_b]
      refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
      · simp only [Fin.val_rev]
        omega
      · simp only [Fin.val_rev]
        omega
    · rw [h.α_α, htb]
    · simp only
      omega
    · rw [h.t_a, hte]
      rfl

/-- A strip between two parallel strands, from the dart inside a grid whose corner lies
clockwise. -/
theorem facePerm_pow_four_of_false_of_eq (d : H) (r s : Fin m) (hs : (s : ℕ) ≠ 0)
    (ht : t d = false) (hr : (r : ℕ) = 0) : (facePerm h m ^ 4) (d, r, s) = (d, r, s) := by
  have hsl := s.isLt
  have hta : t (a d) = true := by
    rw [h.t_a, ht]
    rfl
  rw [pow_four_apply, facePerm_of_ne_zero_of_false h m d r s hs ht]
  cases hte : t (α (a d))
  · have hf : t (a d) ≠ t (α (a d)) := by rw [hta, hte]; simp
    have hf' : t (α (a d)) ≠ t (α (α (a d))) := by rw [h.α_α, hta, hte]; simp
    rw [facePerm_of_eq_zero_of_false h m (a d) _ _ hr hte, flip_of_ne m hf]
    rw [facePerm_of_ne_zero_of_true h m (b (α (a d))) _ _ ?_ ?_]
    rw [h.b_b]
    rw [facePerm_of_eq_zero_of_true h m (α (a d)) _ _ ?_ ?_]
    · rw [flip_of_ne m hf', h.α_α, h.a_a]
      refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
      · simp only [Fin.val_rev]
        omega
      · simp only [Fin.val_rev]
        omega
    · simp only [Fin.val_rev]
      omega
    · rw [h.α_α, hta]
    · simp only [Fin.val_rev]
      omega
    · rw [h.t_b, hte]
      rfl
  · have hf : t (a d) = t (α (a d)) := by rw [hta, hte]
    have hf' : t (α (a d)) = t (α (α (a d))) := by rw [h.α_α, hta, hte]
    rw [facePerm_of_eq_zero_of_true h m (a d) _ _ hr hte, flip_of_eq m hf]
    rw [facePerm_of_ne_zero_of_false h m (a (α (a d))) _ _ ?_ ?_]
    rw [h.a_a]
    rw [facePerm_of_eq_zero_of_true h m (α (a d)) _ _ hr ?_]
    · rw [flip_of_eq m hf', h.α_α, h.a_a]
      refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
      · simp only
      · simp only [Fin.val_rev]
        omega
    · rw [h.α_α, hta]
    · simp only [Fin.val_rev]
      omega
    · rw [h.t_a, hte]
      rfl

omit h in
/-- A point one step after a point of period four has period four. -/
theorem pow_four_apply_apply {X : Type*} (f : Perm X) {x y : X} (hy : (f ^ 4) y = y)
    (hx : f y = x) : (f ^ 4) x = x := by
  rw [← hx, ← Perm.mul_apply, ← pow_succ, pow_succ', Perm.mul_apply, hy]

/-- **Faces of the cable off the corners are quadrilaterals.** Four face steps from a dart of the
cable that is not a corner dart lead back to it. -/
theorem facePerm_pow_four (hm : 0 < m) (x : H × Fin m × Fin m)
    (hx : x ∉ Set.range (corner t m hm)) : (facePerm h m ^ 4) x = x := by
  obtain ⟨d, r, s⟩ := x
  have hsl := s.isLt
  have hrl := r.isLt
  by_cases hs : (s : ℕ) = 0
  · cases ht : t d
    · have hr : (r : ℕ) ≠ 0 := by
        intro hr
        apply hx
        refine ⟨d, ?_⟩
        rw [corner_of_false m hm ht]
        exact Prod.ext rfl (Prod.ext (Fin.ext hr.symm) (Fin.ext hs.symm))
      refine pow_four_apply_apply (facePerm h m) (y := (b d, ⟨m - 1, by omega⟩, ⟨m - r, by omega⟩))
        (facePerm_pow_four_of_true_of_eq h m (b d) _ _ (by simp only; omega)
          (by rw [h.t_b, ht]; rfl) (by simp only; omega)) ?_
      rw [facePerm_of_ne_zero_of_true h m (b d) _ _ (by simp only; omega) (by rw [h.t_b, ht]; rfl),
        h.b_b]
      refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
      · simp only
        omega
      · simp only [Fin.val_rev]
        omega
    · have hr : (r : ℕ) + 1 < m := by
        by_contra hr
        apply hx
        refine ⟨d, ?_⟩
        rw [corner_of_true m hm ht]
        exact Prod.ext rfl (Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext hs.symm))
      refine pow_four_apply_apply (facePerm h m) (y := (a d, ⟨0, hm⟩, ⟨r + 1, hr⟩))
        (facePerm_pow_four_of_false_of_eq h m (a d) _ _ (by simp only; omega)
          (by rw [h.t_a, ht]; rfl) rfl) ?_
      rw [facePerm_of_ne_zero_of_false h m (a d) _ _ (by simp only; omega)
        (by rw [h.t_a, ht]; rfl), h.a_a]
      refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
      · simp only
        omega
      · simp only
        omega
  · cases ht : t d
    · by_cases hr : (r : ℕ) = 0
      · exact facePerm_pow_four_of_false_of_eq h m d r s hs ht hr
      · exact facePerm_pow_four_of_false h m d r s hs ht hr
    · by_cases hr : (r : ℕ) + 1 < m
      · exact facePerm_pow_four_of_true h m d r s hs ht hr
      · exact facePerm_pow_four_of_true_of_eq h m d r s hs ht (by omega)

/-- **Faces of the base diagram in the cable.** A face step of the cable from a corner dart is
the corner dart of the face step of the base diagram. -/
theorem facePerm_corner (hm : 0 < m) (d : H) :
    facePerm h m (corner t m hm d) = corner t m hm (baseFacePerm h d) := by
  rw [baseFacePerm_apply]
  unfold baseRot
  cases hte : t (α d)
  · rw [if_neg (by simp), corner_of_true m hm (d := b (α d)) (by rw [h.t_b, hte]; rfl)]
    cases ht : t d
    · rw [corner_of_false m hm ht, facePerm_of_eq_zero_of_false h m d _ _ rfl hte,
        flip_of_eq m (by rw [ht, hte])]
      refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
      · simp only [Fin.val_rev]
      · simp only [Fin.val_rev]
        omega
    · rw [corner_of_true m hm ht, facePerm_of_eq_zero_of_false h m d _ _ rfl hte,
        flip_of_ne m (by rw [ht, hte]; simp)]
      refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
      · simp only [Fin.val_rev]
      · simp only [Fin.val_rev]
        omega
  · rw [if_pos rfl, corner_of_false m hm (d := a (α d)) (by rw [h.t_a, hte]; rfl)]
    cases ht : t d
    · rw [corner_of_false m hm ht, facePerm_of_eq_zero_of_true h m d _ _ rfl hte,
        flip_of_ne m (by rw [ht, hte]; simp)]
    · rw [corner_of_true m hm ht, facePerm_of_eq_zero_of_true h m d _ _ rfl hte,
        flip_of_eq m (by rw [ht, hte])]
      refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
      simp only [Fin.val_rev]
      omega

omit h in
/-- Different darts of the base diagram have different corner darts. -/
theorem corner_injective (hm : 0 < m) : Function.Injective (corner t m hm) := fun _ _ e =>
  congrArg Prod.fst e

/-- **Counting the faces of the cable.** The cable has at least as many faces as the base
diagram, plus one for every four darts that are not corner darts. -/
theorem card_add_card_cycles_baseFacePerm_le [Finite H] (hm : 0 < m) :
    Nat.card H * (m * m) + 4 * Nat.card (Quotient (Perm.SameCycle.setoid (baseFacePerm h))) ≤
      Nat.card H + 4 * Nat.card (Quotient (Perm.SameCycle.setoid (facePerm h m))) := by
  have key := Perm.card_add_mul_card_cycles_le (facePerm h m) (baseFacePerm h) (corner t m hm)
    (facePerm_corner h m hm) (corner_injective m hm) 4 (by norm_num)
    (facePerm_pow_four h m hm)
  rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin]
    at key
  exact key

end Cable

end StateCircles
