/-
Caps at an arbitrary position and their gluing with a reflected cap.
-/
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.Existence
import Canon.Lemmas.PlanarAlgebra.Annular.Structure.ShadedFactor

/-!
# Caps at a position

`AnnularTL.Diagram.capAt n i` has one curve between the neighbouring inner points numbered `i` and
`i + 1` and carries the other `n` inner points to the outer circle. Glued with the reflection of
another such cap it erases a circle if and only if the two are at the same position, and all its
curves cross only if the two caps meet.

## Main results

* `AnnularTL.Diagram.exists_eq_comp_capAt`: a shaded diagram with a short inner curve is a
  composite through the cap at that position.
* `AnnularTL.Diagram.circles_capAt_self`, `AnnularTL.Diagram.circles_capAt`,
  `AnnularTL.Diagram.throughCount_capAt_comp_ne`.
-/

namespace AnnularTL

namespace Diagram

variable {n : ℕ}

/-- The cap between the inner points numbered `i` and `i + 1`, with the outer circle turned so
that the other points keep their parity. -/
def capAt (n : ℕ) (i : ℤ) : Diagram (n + 2) n :=
  ((lastCap n).shiftOuter (n - i)).shiftInner (n - i)

/-- The place of a point relative to the position `i`. -/
def capPlace (i : ℤ) (u : Point (n + 2)) : ℤ :=
  (u.pos - i) % ((n + 2 : ℕ) : ℤ)

/-- The place in terms of the turned point. -/
theorem capPlace_eq (i : ℤ) (u : Point (n + 2)) :
    capPlace i u = (((u.shift (n - i)).2.val : ℤ) + 2) % ((n + 2 : ℕ) : ℤ) := by
  have h := Point.pos_shift (n - i) u
  simp only [Point.pos] at h
  rw [capPlace, ← Int.add_mul_emod_self_right (_ + 2) ((u.shift (n - i)).1 - 1) _]
  congr 1
  simp only [Point.pos]
  push_cast at h ⊢
  linear_combination -h

/-- A point at the first place of a cap is joined to the next. -/
theorem capAt_arc_zero {i : ℤ} {u : Point (n + 2)} (h : capPlace i u = 0) :
    (capAt n i).arc (Sum.inl u) = Sum.inl (u.shift 1) := by
  rw [capPlace_eq] at h
  have hlt := (u.shift (n - i)).2.isLt
  have hv : (u.shift (n - i)).2.val = n := by
    by_contra hne
    rcases (show (u.shift (n - i)).2.val < n ∨ (u.shift (n - i)).2.val = n + 1 by omega) with
      h' | h'
    · rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
      omega
    · rw [show (((u.shift (n - i)).2.val : ℤ) + 2) = 1 + ((n + 2 : ℕ) : ℤ) by omega,
        Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)] at h
      omega
  show (((lastCap n).shiftOuter (n - i)).arc (Sum.inl (u.shift (n - i)))).shiftInner _ = _
  rw [shiftOuter_arc]
  simp [lastCap, Boundary.shiftInner, hv]
  refine Point.pos_injective ?_
  have := Point.pos_shift (n - i) u
  rw [Point.pos_shift, Point.pos_shift]
  simp only [Point.pos, Point.ultimate] at this ⊢
  push_cast at this ⊢
  rw [hv] at this
  linarith

/-- The other end of the curve of a cap. -/
theorem capAt_arc_one {i : ℤ} {u : Point (n + 2)} (h : capPlace i u = 1) :
    (capAt n i).arc (Sum.inl u) = Sum.inl (u.shift (-1)) := by
  have h0 : capPlace i (u.shift (-1)) = 0 := by
    unfold capPlace at h ⊢
    rw [Point.pos_shift, show Point.pos u + -1 - i = Point.pos u - i - 1 by ring, Int.sub_emod, h]
    rw [Int.emod_eq_of_lt (a := 1) (by omega) (by omega), sub_self, Int.zero_emod]
  have := congrArg (capAt n i).arc (capAt_arc_zero h0)
  rw [(capAt n i).arc_arc, Point.shift_shift, neg_add_cancel, Point.shift_zero] at this
  exact this.symm

/-- The other points of a cap are joined to the outer circle. -/
theorem capAt_arc_of_two_le {i : ℤ} {u : Point (n + 2)} (h : 2 ≤ capPlace i u) :
    ∃ v, (capAt n i).arc (Sum.inl u) = Sum.inr v := by
  rw [capPlace_eq] at h
  have hlt := (u.shift (n - i)).2.isLt
  have hv : (u.shift (n - i)).2.val < n := by
    by_contra hne
    rcases (show (u.shift (n - i)).2.val = n ∨ (u.shift (n - i)).2.val = n + 1 by omega) with
      h' | h'
    · rw [h', show ((n : ℤ) + 2) = ((n + 2 : ℕ) : ℤ) by omega, Int.emod_self] at h
      omega
    · rw [h', show (((n + 1 : ℕ) : ℤ) + 2) = 1 + ((n + 2 : ℕ) : ℤ) by omega, Int.add_emod_right,
        Int.emod_eq_of_lt (by omega) (by omega)] at h
      omega
  refine ⟨Point.shift (-(n - i)) ((u.shift (n - i)).1, ⟨_, hv⟩), ?_⟩
  show (((lastCap n).shiftOuter (n - i)).arc (Sum.inl (u.shift (n - i)))).shiftInner _ = _
  rw [shiftOuter_arc]
  simp [lastCap, Boundary.shiftInner, hv]

/-- An outer point of a cap is joined to an inner point off the curve. -/
theorem exists_capAt_arc_inr (i : ℤ) (v : Point n) :
    ∃ u, 2 ≤ capPlace i u ∧ (capAt n i).arc (Sum.inr v) = Sum.inl u := by
  refine ⟨(v.shift (n - i)).addTwo.shift (-(n - i)), ?_, ?_⟩
  · rw [capPlace_eq, Point.shift_shift, neg_add_cancel, Point.shift_zero]
    have := (v.shift (n - i)).2.isLt
    rw [Int.emod_eq_of_lt (by omega) (by simp [Point.addTwo])]
    omega
  · show (((lastCap n).shiftOuter (n - i)).arc (Sum.inr v)).shiftInner _ = _
    rw [shiftOuter_arc]
    simp [lastCap, Boundary.shiftInner]

/-- The place is between `0` and `n + 1`. -/
theorem capPlace_cases (i : ℤ) (u : Point (n + 2)) :
    capPlace i u = 0 ∨ capPlace i u = 1 ∨ 2 ≤ capPlace i u := by
  have := Int.emod_nonneg (u.pos - i) (show ((n + 2 : ℕ) : ℤ) ≠ 0 by omega)
  unfold capPlace
  omega

section Gluing

open Gluing

variable (i j : ℤ)

/-- One step in the outer cap from a point off its curve leaves. -/
theorem step_true_of_two_le {u : Point (n + 2)} (h : 2 ≤ capPlace i u) :
    (step (capAt n i) (capAt n j).adjoint (u, true)).isLeft := by
  obtain ⟨v, hv⟩ := capAt_arc_of_two_le h
  simp [step, hv]

/-- One step in the reflected cap from a point off its curve leaves. -/
theorem step_false_of_two_le {u : Point (n + 2)} (h : 2 ≤ capPlace j u) :
    ∃ v, step (capAt n i) (capAt n j).adjoint (u, false) = Sum.inl (Sum.inl v) := by
  obtain ⟨v, hv⟩ := capAt_arc_of_two_le h
  exact ⟨v, by simp [step, Diagram.adjoint, hv]⟩

/-- The step along the curve of the outer cap. -/
theorem step_true_curve {u : Point (n + 2)} :
    (capPlace i u = 0 → step (capAt n i) (capAt n j).adjoint (u, true) =
        Sum.inr (u.shift 1, false)) ∧
      (capPlace i u = 1 → step (capAt n i) (capAt n j).adjoint (u, true) =
        Sum.inr (u.shift (-1), false)) :=
  ⟨fun h => by simp [step, capAt_arc_zero h], fun h => by simp [step, capAt_arc_one h]⟩

/-- The step along the curve of the reflected cap. -/
theorem step_false_curve {u : Point (n + 2)} :
    (capPlace j u = 0 → step (capAt n i) (capAt n j).adjoint (u, false) =
        Sum.inr (u.shift 1, true)) ∧
      (capPlace j u = 1 → step (capAt n i) (capAt n j).adjoint (u, false) =
        Sum.inr (u.shift (-1), true)) :=
  ⟨fun h => by simp [step, Diagram.adjoint, capAt_arc_zero h],
    fun h => by simp [step, Diagram.adjoint, capAt_arc_one h]⟩

/-- Two caps at the same position erase a circle. -/
theorem circles_capAt_self : 1 ≤ (capAt n i).circles (capAt n i).adjoint := by
  let a : Point (n + 2) := (Point.shift i (0, ⟨0, by omega⟩))
  have ha : capPlace i a = 0 := by
    rw [capPlace, Point.pos_shift]
    simp [Point.pos]
  let b := a.shift 1
  have hb : capPlace i b = 1 := by
    simp only [capPlace, b, Point.pos_shift] at ha ⊢
    rw [show a.pos + 1 - i = a.pos - i + 1 by ring, Int.add_emod, ha, zero_add, Int.emod_emod,
      Int.emod_eq_of_lt (by omega) (by omega)]
  have hab : a.2 ≠ b.2 := fun he => by
    have h := congrArg Point.pos (show b = a.translate (b.1 - a.1) from
      Prod.ext (by simp [Point.translate]) he.symm)
    simp only [b, Point.pos_shift, Point.pos_translate] at h
    have hd : ((n + 2 : ℕ) : ℤ) ∣ 1 := ⟨(a.shift 1).1 - a.1, by linarith⟩
    have := Int.le_of_dvd one_pos hd
    omega
  -- the curve through either of the two points returns after two steps
  have hloop : ∀ (u u' : Point (n + 2)),
      step (capAt n i) (capAt n i).adjoint (u, true) = Sum.inr (u', false) →
      step (capAt n i) (capAt n i).adjoint (u', false) = Sum.inr (u, true) → ∀ m,
      walk (capAt n i) (capAt n i).adjoint m (Sum.inr (u, true)) = Sum.inr (u, true) ∨
        walk (capAt n i) (capAt n i).adjoint m (Sum.inr (u, true)) = Sum.inr (u', false) := by
    intro u u' h1 h2 m
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rw [walk_succ]
      rcases ih with e | e <;> rw [e]
      · exact Or.inr h1
      · exact Or.inl h2
  have key : ∀ (l : Fin (n + 2)) (u' : Point (n + 2)),
      step (capAt n i) (capAt n i).adjoint (((0 : ℤ), l), true) = Sum.inr (u', false) →
      step (capAt n i) (capAt n i).adjoint (u', false) = Sum.inr (((0 : ℤ), l), true) → l ≤ u'.2 →
      1 ≤ (capAt n i).circles (capAt n i).adjoint := by
    intro l u' h1 h2 hle
    refine Finset.card_pos.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩⟩
    · unfold IsClosedAt
      rcases hloop _ u' h1 h2 (2 * (n + 2)) with e | e <;> rw [e] <;> rfl
    · refine ⟨⟨1, by omega⟩, ?_⟩
      show walk _ _ (1 + 1) _ = _
      rw [walk_succ', h1, walk_succ', h2]
      rfl
    · intro m
      rcases hloop _ u' h1 h2 m with e | e <;> rw [e]
      · exact le_refl _
      · exact hle
  have htr : ∀ (u : Point (n + 2)) (c : ℤ), capPlace i (u.translate c) = capPlace i u :=
    fun u c => by
      simp only [capPlace, Point.pos_translate]
      rw [show u.pos + c * ((n + 2 : ℕ) : ℤ) - i = u.pos - i + c * ((n + 2 : ℕ) : ℤ) by ring,
        Int.add_mul_emod_self_right]
  have hb' : b.shift (-1) = a := by rw [Point.shift_shift, add_neg_cancel, Point.shift_zero]
  rcases le_total a.2 b.2 with h | h
  · have ht : (((0 : ℤ), a.2) : Point (n + 2)) = a.translate (-a.1) := by simp [Point.translate]
    refine key a.2 (b.translate (-a.1)) ?_ ?_ h
    · rw [ht, (step_true_curve i i).1 (by rw [htr, ha]), Point.shift_translate]
    · rw [ht, (step_false_curve i i).2 (by rw [htr, hb]), Point.shift_translate, hb']
  · have ht : (((0 : ℤ), b.2) : Point (n + 2)) = b.translate (-b.1) := by simp [Point.translate]
    refine key b.2 (a.translate (-b.1)) ?_ ?_ h
    · rw [ht, (step_true_curve i i).2 (by rw [htr, hb]), Point.shift_translate, hb']
    · rw [ht, (step_false_curve i i).1 (by rw [htr, ha]), Point.shift_translate]

/-- Caps at different positions erase no circle. -/
theorem circles_capAt (hn : 1 ≤ n) (hij : ¬ ((n + 2 : ℕ) : ℤ) ∣ i - j) :
    (capAt n i).circles (capAt n j).adjoint = 0 := by
  show Gluing.contractibleCircles (capAt n i) (capAt n j).adjoint = 0
  refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun l _ hl => ?_)
  obtain ⟨hc, -, -⟩ := hl
  obtain ⟨m, hm⟩ : ∃ m, 2 * (n + 2) = m + 3 := ⟨2 * n + 1, by omega⟩
  suffices h : (walk (capAt n i) (capAt n j).adjoint 3
      (Sum.inr (((0 : ℤ), l), true))).isLeft by
    obtain ⟨y, hy⟩ := Sum.isLeft_iff.1 h
    rw [IsClosedAt, hm, walk_add, hy, walk_inl] at hc
    exact absurd hc nofun
  generalize hu : (((0 : ℤ), l) : Point (n + 2)) = u
  have h3 : walk (capAt n i) (capAt n j).adjoint 3 (Sum.inr (u, true)) =
      walk (capAt n i) (capAt n j).adjoint 2 (step (capAt n i) (capAt n j).adjoint (u, true)) :=
    walk_succ' _ _ _ _
  rw [h3]
  have stop : ∀ (u' : Point (n + 2)) (k : ℕ),
      2 ≤ capPlace i u' →
        (walk (capAt n i) (capAt n j).adjoint (k + 1) (Sum.inr (u', true))).isLeft := by
    intro u' k h
    obtain ⟨y, hy⟩ := Sum.isLeft_iff.1 (step_true_of_two_le i j h)
    rw [walk_succ', hy, walk_inl]
    rfl
  -- after a step along each of the two curves the point is off the outer one
  have hd : ∀ (u' : Point (n + 2)) (e f : ℤ), (e = 0 ∨ e = 1) → (f = 0 ∨ f = 1) →
      capPlace i u' = e → capPlace j u' = f → e ≠ f := fun u' e f _ _ he hf hef => hij (by
    subst hef
    have h := Int.emod_emod_of_dvd (u'.pos - j) (dvd_refl ((n + 2 : ℕ) : ℤ))
    exact Int.dvd_of_emod_eq_zero (by
      rw [show i - j = (u'.pos - j) - (u'.pos - i) by ring, Int.sub_emod, ← capPlace.eq_def,
        ← capPlace.eq_def, he, hf, sub_self, Int.zero_emod]))
  have second : ∀ u' : Point (n + 2), (capPlace i u' = 0 ∨ capPlace i u' = 1) →
      (walk (capAt n i) (capAt n j).adjoint 2 (Sum.inr (u', false))).isLeft := by
    intro u' he
    rcases capPlace_cases j u' with hf | hf | hf
    · rw [walk_succ', (step_false_curve i j).1 hf]
      refine stop _ 0 ?_
      have hne := hd u' _ _ he (Or.inl rfl) rfl hf
      have he' : capPlace i u' = 1 := he.resolve_left hne
      simp only [capPlace, Point.pos_shift] at he' ⊢
      rw [show u'.pos + 1 - i = u'.pos - i + 1 by ring, Int.add_emod, he',
        Int.emod_eq_of_lt (a := 1) (by omega) (by omega),
        Int.emod_eq_of_lt (by omega) (by omega)]
      norm_num
    · rw [walk_succ', (step_false_curve i j).2 hf]
      refine stop _ 0 ?_
      have hne := hd u' _ _ he (Or.inr rfl) rfl hf
      have he' : capPlace i u' = 0 := he.resolve_right hne
      simp only [capPlace, Point.pos_shift] at he' ⊢
      rw [show u'.pos + -1 - i = u'.pos - i + (n + 1 : ℕ) - ((n + 2 : ℕ) : ℤ) by omega,
        Int.sub_emod_right, Int.add_emod, he', zero_add, Int.emod_emod,
        Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    · obtain ⟨v, hv⟩ := step_false_of_two_le i j hf
      rw [walk_succ', hv, walk_inl]
      rfl
  rcases capPlace_cases i u with he | he | he
  · rw [(step_true_curve i j).1 he]
    refine second _ (Or.inr ?_)
    simp only [capPlace, Point.pos_shift] at he ⊢
    rw [show Point.pos u + 1 - i = Point.pos u - i + 1 by ring, Int.add_emod, he, zero_add,
      Int.emod_emod,
      Int.emod_eq_of_lt (by omega) (by omega)]
  · rw [(step_true_curve i j).2 he]
    refine second _ (Or.inl ?_)
    simp only [capPlace, Point.pos_shift] at he ⊢
    rw [show Point.pos u + -1 - i = Point.pos u - i - 1 by ring, Int.sub_emod, he,
      Int.emod_eq_of_lt (a := 1) (by omega) (by omega), sub_self, Int.zero_emod]
  · obtain ⟨y, hy⟩ := Sum.isLeft_iff.1 (step_true_of_two_le i j he)
    rw [hy, walk_inl]
    rfl

/-- Caps that do not meet leave an inner curve that returns. -/
theorem throughCount_capAt_comp_ne {u : Point (n + 2)} (hi : capPlace i u = 0)
    (hj : 2 ≤ capPlace j u) (hj' : 2 ≤ capPlace j (u.shift 1)) :
    ((capAt n i).comp (capAt n j).adjoint).throughCount ≠ n := by
  intro h
  rw [throughCount_eq_iff] at h
  obtain ⟨v, hv⟩ := capAt_arc_of_two_le hj
  have hstart : start (capAt n i) (capAt n j).adjoint (Sum.inl v) = Sum.inr (u, true) := by
    have hv' : (capAt n j).arc (Sum.inr v) = Sum.inl u := by rw [← hv, (capAt n j).arc_arc]
    simp [start, Diagram.adjoint, hv']
  obtain ⟨w, hw⟩ := step_false_of_two_le i j hj'
  have hwalk : walk (capAt n i) (capAt n j).adjoint 2
      (start (capAt n i) (capAt n j).adjoint (Sum.inl v)) = Sum.inl (Sum.inl w) := by
    rw [hstart, walk_succ', (step_true_curve i j).1 hi, walk_succ', hw]
    rfl
  have harc : ((capAt n i).comp (capAt n j).adjoint).arc (Sum.inl v) = Sum.inl w :=
    (eq_arc_of_walk hwalk).symm
  have := h v
  rw [harc] at this
  exact absurd this nofun

end Gluing

/-- The shading of alternating gaps agrees with a cap. -/
theorem agrees_capAt {m : ℕ} (hm : 1 ≤ m) (i : ℤ) :
    Agrees (fun a => decide (a % 2 ≠ 0)) (fun a => decide (a % 2 ≠ 0)) (capAt (2 * m) i) := by
  constructor
  · intro a b hab
    obtain ⟨u, -, hu⟩ := exists_capAt_arc_inr i b
    have hb : a = u := by
      have := congrArg (capAt (2 * m) i).arc hab
      rw [(capAt (2 * m) i).arc_arc, hu] at this
      exact Sum.inl_injective this
    subst hb
    have h2 := hu
    rw [capAt, show ((lastCap (2 * m)).shiftOuter ((2 * m : ℕ) - i)).shiftInner _ = _ from rfl]
      at h2
    change (((lastCap (2 * m)).shiftOuter ((2 * m : ℕ) - i)).arc (Sum.inr b)).shiftInner _ = _ at h2
    rw [shiftOuter_arc] at h2
    simp [lastCap, Boundary.shiftInner] at h2
    subst h2
    simp only [decide_eq_decide, Point.pos_shift]
    have h3 : (b.shift ((2 * m : ℕ) - i)).addTwo.pos =
        (b.shift ((2 * m : ℕ) - i)).pos + 2 * (b.shift ((2 * m : ℕ) - i)).1 := by
      simp [Point.addTwo, Point.pos]; ring
    rw [Point.pos_shift] at h3
    push_cast at h3 ⊢
    omega
  · intro hall
    obtain ⟨u, -, hu⟩ := exists_capAt_arc_inr i ((0, ⟨0, by omega⟩) : Point (2 * m))
    have := hall u
    rw [← hu, (capAt (2 * m) i).arc_arc] at this
    exact absurd this nofun

/-- A shaded diagram with a short inner curve at `i` is, without erased circles, a composite
through the cap at `i`. -/
theorem exists_eq_comp_capAt {p m : ℕ} (hm : 1 ≤ m) {g : ℤ → Bool} (D : Diagram (2 * m + 2) p)
    (hD : D.Agrees (fun i => decide (i % 2 ≠ 0)) g) {u : Point (2 * m + 2)}
    (hu : D.arc (Sum.inl u) = Sum.inl (u.shift 1)) :
    ∃ E : Diagram (2 * m) p, E.Agrees (fun i => decide (i % 2 ≠ 0)) g ∧
      E.comp (capAt (2 * m) u.pos) = D ∧ E.circles (capAt (2 * m) u.pos) = 0 := by
  set c : ℤ := u.pos - (2 * m : ℕ) with hcdef
  have h : (D.shiftInner c).arc (Sum.inl (Point.penultimate 0)) =
      Sum.inl (Point.ultimate 0) := by
    show (D.arc (Sum.inl ((Point.penultimate 0).shift c))).shiftInner (-c) = _
    rw [show (Point.penultimate (n := 2 * m) 0).shift c = u from Point.pos_injective
      (by rw [Point.pos_shift]; simp [Point.penultimate, Point.pos, hcdef]), hu]
    refine congrArg Sum.inl (Point.pos_injective ?_)
    rw [Point.pos_shift, Point.pos_shift]
    simp [Point.ultimate, Point.pos, hcdef]
    ring
  obtain ⟨hcomp, hcirc⟩ := (D.shiftInner c).comp_removeLast h (-c) (-c)
  rw [shiftInner_shiftInner, add_neg_cancel, shiftInner_zero] at hcomp
  have he : capAt (2 * m) u.pos = ((lastCap (2 * m)).shiftOuter (-c)).shiftInner (-c) := by
    rw [capAt, hcdef, neg_sub]
  refine ⟨_, ⟨fun v b hb => ?_, fun hall => ?_⟩, he ▸ hcomp, he ▸ hcirc⟩
  · rw [shiftInner_arc_inl_eq_inr] at hb
    have h₁ := shiftInner_arc_inl_eq_inr.1 (arc_addTwo_inl (D.shiftInner c) h hb)
    refine Eq.trans ?_ (hD.1 _ _ h₁)
    have h₂ : (v.shift (-c)).addTwo.pos = (v.shift (-c)).pos + 2 * (v.shift (-c)).1 := by
      simp [Point.addTwo, Point.pos]; ring
    rw [Point.pos_shift] at h₂
    simp only [decide_eq_decide, Point.pos_shift]
    omega
  · intro i j hi hj
    obtain ⟨v, hv⟩ : ∃ v : Point (2 * m), v.pos = i + -c :=
      ⟨Point.shift (i + -c) (0, ⟨0, by omega⟩), by rw [Point.pos_shift]; simp [Point.pos]⟩
    rw [innerGapExposed_shiftInner, ← hv] at hi
    have hin := innerGapExposed_addTwo (D.shiftInner c) h hi
    rw [innerGapExposed_shiftInner] at hin
    have hpar : v.addTwo.pos = v.pos + 2 * v.1 := by simp [Point.addTwo, Point.pos]; ring
    beta_reduce
    rw [show (decide (i % 2 ≠ 0)) = decide ((v.addTwo.pos + c) % 2 ≠ 0) by
      rw [decide_eq_decide]
      omega]
    refine hD.2 (fun a => ?_) _ j hin (outerGapExposed_shiftInner.1
      (outerGapExposed_of_removeLast _ h (outerGapExposed_shiftInner.1 hj)))
    rcases ha : D.arc (Sum.inl a) with b | b
    · rfl
    · have := isLeft_of_removeLast (D.shiftInner c) h (fun v => by
        rcases hv : ((D.shiftInner c).removeLast h).arc (Sum.inl v) with w | w
        · rfl
        · have h₁ := hall (v.shift c)
          rw [(shiftInner_arc_inl_eq_inr (b := w)).2 (by
            rw [Point.shift_shift, add_neg_cancel, Point.shift_zero, hv])] at h₁
          exact absurd h₁ nofun) (a.shift (-c))
      rw [(shiftInner_arc_inl_eq_inr (b := b)).2 (by
        rw [Point.shift_shift, neg_add_cancel, Point.shift_zero, ha])] at this
      exact absurd this nofun

end Diagram

end AnnularTL
