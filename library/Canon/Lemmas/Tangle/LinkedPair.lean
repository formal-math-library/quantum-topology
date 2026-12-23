/-
A strand that makes a full turn around a vertical strand, the family that pulls it through the
vertical strand and straightens it, and a tangle of three strands whose first two strands are
linked in this way: without its third strand it is not isotopic, with fixed end points, to
parallel strands.
-/
import Canon.Lemmas.Tangle.StrandLinking
import Canon.Lemmas.Tangle.EraseArc

open Set
open scoped ContDiff

namespace TangleB

/-! ### The looping strand -/

/-- The strand that descends from `(3/2, 0, 1)` to `(3/2, 0, 0)` at unit speed while running once
around the circle of radius `(1 - u) / 2` through the points `(3/2, 0)` and `(1/2 + u, 0)`. For
`u = 1` it is the vertical strand over `(3/2, 0)`, for `u = 0` it passes through the vertical
line over `(1/2, 0)` at mid-height, and for `u < 0` it runs around that line. -/
noncomputable def loopStrand (u t : ℝ) : ℝ × ℝ × ℝ :=
  (3 / 2 - (1 - u) * Real.sin (Real.pi * t) ^ 2, (1 - u) * Real.sin (2 * Real.pi * t) / 2, 1 - t)

/-- The looping strands depend smoothly on the family parameter and the curve parameter. -/
theorem loopStrand_contDiff : ContDiff ℝ ∞ fun p : ℝ × ℝ => loopStrand p.1 p.2 := by
  unfold loopStrand
  fun_prop

/-- Each looping strand is smooth. -/
theorem loopStrand_contDiff_right (u : ℝ) : ContDiff ℝ ∞ (loopStrand u) := by
  unfold loopStrand
  fun_prop

/-- The velocity of a looping strand. -/
theorem hasDerivAt_loopStrand (u t : ℝ) :
    HasDerivAt (loopStrand u)
      (-((1 - u) * (Real.pi * Real.sin (2 * Real.pi * t))),
        (1 - u) * (Real.pi * Real.cos (2 * Real.pi * t)), -1) t := by
  have h2 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have h1 : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  have hx : HasDerivAt (fun t : ℝ => 3 / 2 - (1 - u) * Real.sin (Real.pi * t) ^ 2)
      (-((1 - u) * (Real.pi * Real.sin (2 * Real.pi * t)))) t := by
    refine (((h1.sin.fun_pow 2).const_mul (1 - u)).const_sub (3 / 2)).congr_deriv ?_
    rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.sin_two_mul]
    push_cast
    ring
  have hy : HasDerivAt (fun t : ℝ => (1 - u) * Real.sin (2 * Real.pi * t) / 2)
      ((1 - u) * (Real.pi * Real.cos (2 * Real.pi * t))) t := by
    exact ((h2.sin.const_mul (1 - u)).div_const 2).congr_deriv (by ring)
  have hz : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  exact hx.prodMk (hy.prodMk hz)

/-- The velocity at which a point of the looping strands moves with the family parameter. -/
theorem hasDerivAt_loopStrand_left (u t : ℝ) :
    HasDerivAt (fun v => loopStrand v t)
      (Real.sin (Real.pi * t) ^ 2, -(Real.sin (2 * Real.pi * t) / 2), 0) u := by
  have h1 : HasDerivAt (fun v : ℝ => 1 - v) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub 1
  have hx : HasDerivAt (fun v : ℝ => 3 / 2 - (1 - v) * Real.sin (Real.pi * t) ^ 2)
      (Real.sin (Real.pi * t) ^ 2) u := by
    exact ((h1.mul_const (Real.sin (Real.pi * t) ^ 2)).const_sub (3 / 2)).congr_deriv (by ring)
  have hy : HasDerivAt (fun v : ℝ => (1 - v) * Real.sin (2 * Real.pi * t) / 2)
      (-(Real.sin (2 * Real.pi * t) / 2)) u := by
    exact ((h1.mul_const (Real.sin (2 * Real.pi * t))).div_const 2).congr_deriv (by ring)
  exact hx.prodMk (hy.prodMk (hasDerivAt_const u (1 - t)))

/-- A looping strand starts at the point `(3/2, 0, 1)`. -/
theorem loopStrand_zero_right (u : ℝ) : loopStrand u 0 = (3 / 2, 0, 1) := by
  simp [loopStrand]

/-- A looping strand ends at the point `(3/2, 0, 0)`. -/
theorem loopStrand_one_right (u : ℝ) : loopStrand u 1 = (3 / 2, 0, 0) := by
  simp [loopStrand]

/-- For the family parameter `1` the looping strand is the vertical strand over `(3/2, 0)`. -/
theorem loopStrand_one_left (t : ℝ) : loopStrand 1 t = (3 / 2, 0, 1 - t) := by
  simp [loopStrand]

/-- A looping strand whose circle has radius less than `1` is a strand over `3/2` in the box of
height `1`. -/
theorem isStrandOver_loopStrand {u : ℝ} (hu : |1 - u| < 2) :
    Curve.IsStrandOver 1 (3 / 2) (loopStrand u) := by
  refine ⟨loopStrand_zero_right u, loopStrand_one_right u, fun t ht => ?_⟩
  have hs : |(1 - u) * Real.sin (2 * Real.pi * t)| ≤ |1 - u| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hs' := abs_le.1 hs
  simp only [loopStrand]
  refine ⟨by linarith, by linarith, by linarith [ht.2], by linarith [ht.1]⟩

/-- The velocity of the vertical strand over the point `x`, run downwards at unit speed. -/
theorem hasDerivAt_vertical (x t : ℝ) :
    HasDerivAt (fun t : ℝ => (x, (0 : ℝ), 1 - t)) (0, 0, -1) t :=
  (hasDerivAt_const t x).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk
    (by simpa using (hasDerivAt_id t).const_sub 1))

/-- The vertical strand over the point `x`, run downwards at unit speed, is a strand over `x` in
the box of height `1`. -/
theorem isStrandOver_vertical (x : ℝ) :
    Curve.IsStrandOver 1 x fun t : ℝ => (x, (0 : ℝ), 1 - t) := by
  refine ⟨by simp, by simp, fun t ht => ?_⟩
  simp only
  exact ⟨by norm_num, by norm_num, by linarith [ht.2], by linarith [ht.1]⟩

/-- A looping strand meets the vertical line over `(1/2, 0)` only for the family parameter `0`,
and then only at mid-height. -/
theorem loopStrand_eq_vertical {u s t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : ((1 / 2 : ℝ), (0 : ℝ), 1 - s) = loopStrand u t) : u = 0 ∧ s = 1 / 2 ∧ t = 1 / 2 := by
  simp only [loopStrand, Prod.mk.injEq] at h
  obtain ⟨hx, hy, hz⟩ := h
  have hst : s = t := by linarith
  have hx' : (1 - u) * Real.sin (Real.pi * t) ^ 2 = 1 := by linarith
  have hu : 1 - u ≠ 0 := fun e => by simp [e] at hx'
  have hsin : Real.sin (Real.pi * t) ≠ 0 := fun e => by simp [e] at hx'
  have hy' : Real.sin (2 * Real.pi * t) = 0 := by
    have : (1 - u) * Real.sin (2 * Real.pi * t) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hu
  have hcos : Real.cos (Real.pi * t) = 0 := by
    rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.sin_two_mul] at hy'
    rcases mul_eq_zero.1 hy' with h' | h'
    · exact absurd ((mul_eq_zero.1 h').resolve_left two_ne_zero) hsin
    · exact h'
  have hsq : Real.sin (Real.pi * t) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (Real.pi * t)
    rw [hcos] at this
    linarith
  have ht' : t = 1 / 2 := by
    have hpi := Real.pi_pos
    have hinj : Real.pi * t = Real.pi / 2 :=
      Real.injOn_cos ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩ ⟨by linarith, by linarith⟩
        (by rw [hcos, Real.cos_pi_div_two])
    have : Real.pi * t = Real.pi * (1 / 2) := by linarith
    exact mul_left_cancel₀ hpi.ne' this
  rw [hsq] at hx'
  exact ⟨by linarith, by rw [hst, ht'], ht'⟩

/-- **Pulling the looping strand through the vertical strand changes the linking integral.** The
linking integral of the vertical strand over `(1/2, 0)` with the vertical strand over `(3/2, 0)`
exceeds its linking integral with the strand that runs around it by `8π`. -/
theorem strandLinking_vertical_loopStrand :
    Curve.strandLinking (fun t : ℝ => ((1 / 2 : ℝ), (0 : ℝ), 1 - t)) (loopStrand 1) -
      Curve.strandLinking (fun t : ℝ => ((1 / 2 : ℝ), (0 : ℝ), 1 - t)) (loopStrand (-1 / 4)) =
        8 * Real.pi := by
  have hd0 : deriv (fun t : ℝ => ((1 / 2 : ℝ), (0 : ℝ), 1 - t)) (1 / 2) = (0, 0, -1) :=
    (hasDerivAt_vertical _ _).deriv
  have hd1 : deriv (loopStrand 0) (1 / 2) = (0, -Real.pi, -1) := by
    rw [(hasDerivAt_loopStrand 0 (1 / 2)).deriv,
      show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi, Real.cos_pi]
    simp
  have hd2 : deriv (fun v : ℝ => ((1 / 2 : ℝ), (0 : ℝ), 1 - (1 / 2 : ℝ))) 0 = 0 :=
    deriv_const _ _
  have hd3 : deriv (fun v => loopStrand v (1 / 2)) 0 = (1, 0, 0) := by
    rw [(hasDerivAt_loopStrand_left 0 (1 / 2)).deriv,
      show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi,
      show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    simp
  have hdet : GaussLinking.det3 (deriv (fun t : ℝ => ((1 / 2 : ℝ), (0 : ℝ), 1 - t)) (1 / 2))
      (deriv (loopStrand 0) (1 / 2))
      (deriv (fun v : ℝ => ((1 / 2 : ℝ), (0 : ℝ), 1 - (1 / 2 : ℝ))) 0 -
        deriv (fun v => loopStrand v (1 / 2)) 0) = Real.pi := by
    rw [hd0, hd1, hd2, hd3]
    simp [GaussLinking.det3]
  have key := Curve.strandLinking_jump
    (g₀ := fun _ t => ((1 / 2 : ℝ), (0 : ℝ), 1 - t)) (g₁ := loopStrand) (h := 1)
    (x₀ := 1 / 2) (x₁ := 3 / 2) (a := -1 / 4) (b := 1) (s₀ := 1 / 2) (t₀ := 1 / 2)
    (by norm_num) (by norm_num) one_pos (by fun_prop)
    (contDiff_infty.1 loopStrand_contDiff 2)
    (fun _ _ => isStrandOver_vertical _)
    (fun u hu => isStrandOver_loopStrand (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]))
    (by norm_num) (by norm_num)
    (by
      rw [loopStrand, show Real.pi * (1 / 2) = Real.pi / 2 by ring,
        show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi_div_two, Real.sin_pi]
      norm_num)
    (fun u _ s _ t ht he => loopStrand_eq_vertical (Ioo_subset_Icc_self ht) he)
    (by rw [hdet]; exact Real.pi_pos.ne')
  rw [hdet, Real.sign_of_pos Real.pi_pos, mul_one] at key
  exact key

/-! ### Three strands, two of them linked -/

/-- Three strands that descend at unit speed in the box of width `3` and height `1`: the vertical
strands over the points `1/2` and `5/2`, and between them the strand over the point `3/2` that
makes a full turn around the first one. -/
noncomputable def linkedStrands : Fin 3 → ℝ → ℝ × ℝ × ℝ :=
  ![fun t => (1 / 2, 0, 1 - t), loopStrand (-1 / 4), fun t => (5 / 2, 0, 1 - t)]

/-- The three strands descend at unit speed. -/
theorem linkedStrands_snd_snd (i : Fin 3) (t : ℝ) : (linkedStrands i t).2.2 = 1 - t := by
  fin_cases i <;> rfl

/-- The velocity of each of the three strands has the vertical component `-1`. -/
theorem exists_hasDerivAt_linkedStrands (i : Fin 3) (t : ℝ) :
    ∃ v : ℝ × ℝ × ℝ, v.2.2 = -1 ∧ HasDerivAt (linkedStrands i) v t := by
  fin_cases i
  · exact ⟨_, rfl, hasDerivAt_vertical (1 / 2) t⟩
  · exact ⟨_, rfl, hasDerivAt_loopStrand (-1 / 4) t⟩
  · exact ⟨_, rfl, hasDerivAt_vertical (5 / 2) t⟩

/-- The three strands are disjoint, and none of them meets itself. -/
theorem linkedStrands_injective (i i' : Fin 3) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (t' : ℝ)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (h : linkedStrands i t = linkedStrands i' t') :
    i = i' ∧ t = t' := by
  have htt : t = t' := by
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
    simp only [linkedStrands_snd_snd] at this
    linarith
  subst htt
  refine ⟨?_, rfl⟩
  have hloop : (loopStrand (-1 / 4) t).1 < 5 / 2 := by
    have := sq_nonneg (Real.sin (Real.pi * t))
    simp only [loopStrand]
    linarith
  fin_cases i <;> fin_cases i'
  · rfl
  · have := (loopStrand_eq_vertical ht h).1
    norm_num at this
  · have := congrArg Prod.fst h
    simp [linkedStrands] at this
    norm_num at this
  · have := (loopStrand_eq_vertical ht h.symm).1
    norm_num at this
  · rfl
  · have := congrArg Prod.fst h
    simp only [linkedStrands, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
    linarith
  · have := congrArg Prod.fst h
    simp [linkedStrands] at this
    norm_num at this
  · have := congrArg Prod.fst h
    simp only [linkedStrands, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
    linarith
  · rfl

/-- Between their end points the three strands stay in the open box of width `3` and height
`1`. -/
theorem linkedStrands_mem_openBox (i : Fin 3) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    linkedStrands i t ∈ openBox 3 1 := by
  have h1 := sq_nonneg (Real.sin (Real.pi * t))
  have h2 : Real.sin (Real.pi * t) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have h3 := abs_le.1 (Real.abs_sin_le_one (2 * Real.pi * t))
  fin_cases i
  · show (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 3 ∧ (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1 ∧ 0 < 1 - t ∧ 1 - t < 1
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith [ht.2],
      by linarith [ht.1]⟩
  · show 0 < 3 / 2 - (1 - -1 / 4) * Real.sin (Real.pi * t) ^ 2 ∧
      3 / 2 - (1 - -1 / 4) * Real.sin (Real.pi * t) ^ 2 < 3 ∧
      -1 < (1 - -1 / 4) * Real.sin (2 * Real.pi * t) / 2 ∧
      (1 - -1 / 4) * Real.sin (2 * Real.pi * t) / 2 < 1 ∧ 0 < 1 - t ∧ 1 - t < 1
    exact ⟨by linarith, by linarith, by linarith [h3.1], by linarith [h3.2], by linarith [ht.2],
      by linarith [ht.1]⟩
  · show (0 : ℝ) < 5 / 2 ∧ (5 / 2 : ℝ) < 3 ∧ (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1 ∧ 0 < 1 - t ∧ 1 - t < 1
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith [ht.2],
      by linarith [ht.1]⟩

/-- The three strands start on the top line of the box. -/
theorem linkedStrands_zero (i : Fin 3) :
    linkedStrands i 0 = ((1 / 2 + (i : ℕ) : ℝ), (0 : ℝ), (1 : ℝ)) := by
  fin_cases i
  · simp [linkedStrands]
  · simp only [linkedStrands, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      loopStrand_zero_right]
    norm_num
  · simp [linkedStrands]
    norm_num

/-- The three strands end on the bottom line of the box, below their initial points. -/
theorem linkedStrands_one (i : Fin 3) :
    linkedStrands i 1 = ((1 / 2 + (i : ℕ) : ℝ), (0 : ℝ), (0 : ℝ)) := by
  fin_cases i
  · simp [linkedStrands]
  · simp only [linkedStrands, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      loopStrand_one_right]
    norm_num
  · simp [linkedStrands]
    norm_num

/-- The tangle of three strands in the box of width `3` and height `1` made of the vertical
strands over the points `1/2` and `5/2`, directed downwards, and of the strand over the point
`3/2` that makes a full turn around the first one. It has the end points of three parallel
strands directed downwards. -/
noncomputable def linkedTriple : TangleB 3 0 :=
  ofStrands 3 1 three_pos one_pos linkedStrands
    (fun i => by
      fin_cases i
      · exact contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.sub contDiff_id))
      · exact loopStrand_contDiff_right _
      · exact contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.sub contDiff_id)))
    (fun i t _ h0 => by
      obtain ⟨v, hv, hd⟩ := exists_hasDerivAt_linkedStrands i t
      rw [hd.deriv] at h0
      rw [h0] at hv
      norm_num at hv)
    linkedStrands_injective linkedStrands_mem_openBox
    (fun i => by
      rw [linkedStrands_zero]
      refine ⟨?_, ?_, rfl, Or.inr rfl⟩ <;> fin_cases i <;> norm_num)
    (fun i => by
      rw [linkedStrands_one]
      refine ⟨?_, ?_, rfl, Or.inl rfl⟩ <;> fin_cases i <;> norm_num)

/-- The box of `TangleB.linkedTriple` has width `3`. -/
@[simp] theorem linkedTriple_width : linkedTriple.width = 3 := rfl

/-- The box of `TangleB.linkedTriple` has height `1`. -/
@[simp] theorem linkedTriple_height : linkedTriple.height = 1 := rfl

/-- The arcs of `TangleB.linkedTriple`. -/
theorem linkedTriple_arc (i : Fin 3) : linkedTriple.arc i = linkedStrands i := rfl

/-- **Two linked strands are not isotopic to parallel strands.** Let a tangle of three strands in
a box of height `1` have as its first strand the vertical strand over the point `1/2`, directed
downwards, and as its second strand the strand over the point `3/2` that makes a full turn
around the first. Without its third strand it is not fixed-end isotopic to three parallel
strands directed downwards without one of them: the linking integral of the two strands tells
them apart. -/
theorem not_fixedEndIsotopic_eraseArc_of_linked {γ : TangleB 3 0} (hh : γ.height = 1)
    (h0 : ∀ t, γ.arc 0 t = (1 / 2, 0, 1 - t)) (h1 : ∀ t, γ.arc 1 t = loopStrand (-1 / 4) t)
    (i' : Fin 3) :
    ¬ (γ.eraseArc 2).FixedEndIsotopic (eraseArc (a := 3) (strands [true, true, true]) i') := by
  intro h
  have hs : ∀ (i : Fin 3) (t : ℝ), (strands [true, true, true]).arc i t =
      ((1 / 2 + (i : ℕ) : ℝ), (0 : ℝ), 1 - t) := by
    intro i t
    have := strands_arc [true, true, true] i t
    rw [this]
    fin_cases i <;> rfl
  have hi' : i' = 2 := by
    obtain ⟨j0, hj0, e0, -⟩ := h.exists_arc_eq_of_eraseArc (i := 0) (by decide)
    obtain ⟨j1, hj1, e1, -⟩ := h.exists_arc_eq_of_eraseArc (i := 1) (by decide)
    rw [h0, hs] at e0
    rw [h1, hs, loopStrand_zero_right] at e1
    have e0' := congrArg Prod.fst e0
    have e1' := congrArg Prod.fst e1
    simp only at e0' e1'
    have hj0' : j0 = 0 := by
      fin_cases j0 <;> first | rfl | (exfalso; norm_num at e0')
    have hj1' : j1 = 1 := by
      fin_cases j1 <;> first | rfl | (exfalso; norm_num at e1')
    subst hj0' hj1'
    fin_cases i' <;> first | rfl | exact absurd rfl hj0 | exact absurd rfl hj1
  subst hi'
  have key := strandLinking_eq_of_fixedEndIsotopic
    (p := fun k : Fin (3 - 1) => (1 / 2 + (k : ℕ) : ℝ)) (T := γ.eraseArc 2)
    (T' := eraseArc (a := 3) (strands [true, true, true]) 2)
    (fun k => by
      rw [eraseArc_height, hh]
      fin_cases k
      · exact ⟨by rw [eraseArc_arc]; exact (h0 0).trans (by norm_num),
          by rw [eraseArc_arc]; exact (h0 1).trans (by norm_num)⟩
      · exact ⟨by rw [eraseArc_arc]; exact (h1 0).trans (by
            rw [loopStrand_zero_right]; norm_num),
          by rw [eraseArc_arc]; exact (h1 1).trans (by rw [loopStrand_one_right]; norm_num)⟩)
    (fun k => by
      fin_cases k
      · exact ⟨by rw [eraseArc_arc]; exact (hs 0 0).trans (by norm_num; rfl),
          by rw [eraseArc_arc]; exact (hs 0 1).trans (by norm_num)⟩
      · exact ⟨by rw [eraseArc_arc]; exact (hs 1 0).trans (by norm_num; rfl),
          by rw [eraseArc_arc]; exact (hs 1 1).trans (by norm_num)⟩)
    h (i := 0) (j := 1) (by decide)
  have e0 : (γ.eraseArc 2).arc 0 = fun t : ℝ => ((1 / 2 : ℝ), (0 : ℝ), 1 - t) := funext h0
  have e1 : (γ.eraseArc 2).arc 1 = loopStrand (-1 / 4) := funext h1
  have e2 : (eraseArc (a := 3) (strands [true, true, true]) 2).arc 0 =
      fun t : ℝ => ((1 / 2 : ℝ), (0 : ℝ), 1 - t) :=
    funext fun t => (hs 0 t).trans (by norm_num)
  have e3 : (eraseArc (a := 3) (strands [true, true, true]) 2).arc 1 = loopStrand 1 :=
    funext fun t => (hs 1 t).trans (by rw [loopStrand_one_left]; norm_num)
  rw [strandLinking, strandLinking, e0, e1, e2, e3] at key
  have hj := strandLinking_vertical_loopStrand
  rw [key, sub_self] at hj
  exact Real.pi_pos.ne' (by linarith)

end TangleB
