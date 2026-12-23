/-
Braids with a given permutation: two tangles in one box with the same image have arcs with the
same pairs of end points, and for points `x i` of the open unit interval and a permutation `σ`
the strands that run from `(x i, 0, h)` to `(x (σ i), 0, 0)` at constant speed, each swinging out
of the plane `y = 0` by its own amount, form a tangle.
-/
import Canon.Lemmas.Tangle.PureBraidSet

open Set
open scoped ContDiff

namespace TangleB

variable {n : ℕ}

/-! ### End points of the arcs of two tangles with the same image -/

/-- If two tangles without closed components in one box have the same image, then an arc of the
first and an arc of the second that share an end point have the same two end points. -/
theorem arc_ends_eq_of_carrier_eq {T T' : TangleB n 0} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (hc : T.carrier = T'.carrier) {i j : Fin n} {P : ℝ × ℝ × ℝ}
    (hP : P ∈ ({T.arc i 0, T.arc i 1} : Set (ℝ × ℝ × ℝ)))
    (hP' : P ∈ ({T'.arc j 0, T'.arc j 1} : Set (ℝ × ℝ × ℝ))) :
    ({T.arc i 0, T.arc i 1} : Set (ℝ × ℝ × ℝ)) = {T'.arc j 0, T'.arc j 1} := by
  obtain ⟨s, r, σ, τ, φ, ψ, hvia⟩ := exists_isReparam_reverse_of_carrier_eq hw hh hc
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hends : ∀ k, ({T'.arc (σ k) 0, T'.arc (σ k) 1} : Set (ℝ × ℝ × ℝ)) =
      {T.arc k 0, T.arc k 1} := by
    intro k
    rw [hvia.arc_eq k z0, hvia.arc_eq k z1, hvia.arc_zero k, hvia.arc_one k, reverse_arc,
      reverse_arc]
    cases hs : s k
    · simp [revParam]
    · simp [revParam, pair_comm]
  obtain ⟨k, rfl⟩ := σ.surjective j
  rw [hends k] at hP' ⊢
  have hik : i = k := by
    rcases hP with rfl | rfl <;> rcases hP' with e | e
    · exact (T.arc_injective i k 0 z0 0 z0 e).1
    · exact (T.arc_injective i k 0 z0 1 z1 e).1
    · exact (T.arc_injective i k 1 z1 0 z0 e).1
    · exact (T.arc_injective i k 1 z1 1 z1 e).1
  rw [hik]

/-- If two tangles without closed components in one box have the same image, and the end points
of an arc of the first, moved by `v`, are `A` and `B ≠ A`, while those of an arc of the second,
moved by `v`, are `A` and `B'`, then `B = B'`. -/
theorem arc_other_end_eq_of_carrier_eq {T T' : TangleB n 0} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (hc : T.carrier = T'.carrier) {i j : Fin n}
    {v A B B' : ℝ × ℝ × ℝ}
    (h : ({T.arc i 0 + v, T.arc i 1 + v} : Set (ℝ × ℝ × ℝ)) = {A, B})
    (h' : ({T'.arc j 0 + v, T'.arc j 1 + v} : Set (ℝ × ℝ × ℝ)) = {A, B'}) (hAB : A ≠ B) :
    B = B' := by
  have hA : A - v ∈ ({T.arc i 0, T.arc i 1} : Set (ℝ × ℝ × ℝ)) := by
    have hmem : A ∈ ({T.arc i 0 + v, T.arc i 1 + v} : Set (ℝ × ℝ × ℝ)) := by
      rw [h]; exact mem_insert _ _
    rcases hmem with e | e
    · exact Or.inl (sub_eq_of_eq_add e)
    · exact Or.inr (sub_eq_of_eq_add e)
  have hA' : A - v ∈ ({T'.arc j 0, T'.arc j 1} : Set (ℝ × ℝ × ℝ)) := by
    have hmem : A ∈ ({T'.arc j 0 + v, T'.arc j 1 + v} : Set (ℝ × ℝ × ℝ)) := by
      rw [h']; exact mem_insert _ _
    rcases hmem with e | e
    · exact Or.inl (sub_eq_of_eq_add e)
    · exact Or.inr (sub_eq_of_eq_add e)
  have hE := arc_ends_eq_of_carrier_eq hw hh hc hA hA'
  have himg : ({T.arc i 0 + v, T.arc i 1 + v} : Set (ℝ × ℝ × ℝ)) =
      {T'.arc j 0 + v, T'.arc j 1 + v} := by
    rw [← image_pair (fun q : ℝ × ℝ × ℝ => q + v), ← image_pair (fun q : ℝ × ℝ × ℝ => q + v), hE]
  rw [h, h'] at himg
  have hB : B ∈ ({A, B'} : Set (ℝ × ℝ × ℝ)) := by
    rw [← himg]; exact mem_insert_of_mem _ rfl
  rcases hB with e | e
  · exact absurd e.symm hAB
  · exact e

/-! ### Strands that realise a permutation -/

/-- The strand that descends at constant speed from `(a, 0, h)` to `(b, 0, 0)`, moving sideways
in a straight line from `a` to `b` while it swings out of the plane `y = 0` by `c sin (π t)`. -/
noncomputable def swingStrand (a b c h : ℝ) : ℝ → ℝ × ℝ × ℝ :=
  fun t => ((1 - t) * a + t * b, c * Real.sin (Real.pi * t), h * (1 - t))

/-- A swinging strand is smooth. -/
theorem swingStrand_contDiff (a b c h : ℝ) : ContDiff ℝ ∞ (swingStrand a b c h) := by
  unfold swingStrand
  fun_prop

/-- The velocity of a swinging strand. -/
theorem swingStrand_hasDerivAt (a b c h t : ℝ) :
    HasDerivAt (swingStrand a b c h) (b - a, c * Real.pi * Real.cos (Real.pi * t), -h) t := by
  have h1 : HasDerivAt (fun t : ℝ => (1 - t) * a + t * b) (b - a) t :=
    ((((hasDerivAt_id' t).const_sub 1).mul_const a).add ((hasDerivAt_id' t).mul_const b)).congr_deriv
      (by ring)
  have h2 : HasDerivAt (fun t : ℝ => c * Real.sin (Real.pi * t))
      (c * Real.pi * Real.cos (Real.pi * t)) t :=
    (((hasDerivAt_id' t).const_mul Real.pi).sin.const_mul c).congr_deriv (by ring)
  have h3 : HasDerivAt (fun t : ℝ => h * (1 - t)) (-h) t :=
    (((hasDerivAt_id' t).const_sub 1).const_mul h).congr_deriv (by ring)
  exact h1.prodMk (h2.prodMk h3)

/-- The velocity of a swinging strand, as a derivative. -/
theorem deriv_swingStrand (a b c h t : ℝ) :
    deriv (swingStrand a b c h) t = (b - a, c * Real.pi * Real.cos (Real.pi * t), -h) :=
  (swingStrand_hasDerivAt a b c h t).deriv

/-- The initial point of a swinging strand. -/
theorem swingStrand_zero (a b c h : ℝ) : swingStrand a b c h 0 = (a, 0, h) := by
  simp [swingStrand]

/-- The final point of a swinging strand. -/
theorem swingStrand_one (a b c h : ℝ) : swingStrand a b c h 1 = (b, 0, 0) := by
  simp [swingStrand]

/-- The tangle in the box of unit width and height `h` whose `i`-th strand runs from the point
`(x i, 0, h)` of the upper face to the point `(x (σ i), 0, 0)` of the lower face, for distinct
points `x i` of the open unit interval and a permutation `σ`: the `i`-th strand swings out of the
plane `y = 0` by `x i sin (π t)`, so different strands do not meet. -/
noncomputable def swingBraid (h : ℝ) (hh : 0 < h) (x : Fin n → ℝ) (hx : Function.Injective x)
    (hx01 : ∀ i, x i ∈ Ioo (0 : ℝ) 1) (σ : Equiv.Perm (Fin n)) : TangleB n 0 :=
  ofStrands 1 h one_pos hh (fun i => swingStrand (x i) (x (σ i)) (x i) h)
    (fun i => swingStrand_contDiff _ _ _ h)
    (fun i t _ h0 => by
      rw [deriv_swingStrand] at h0
      have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
      simp only [Prod.snd_zero] at hz
      exact hh.ne' (neg_eq_zero.1 hz))
    (fun i i' t ht t' ht' hst => by
      have hz : h * (1 - t) = h * (1 - t') := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hst
      have htt : t = t' := by
        have := mul_left_cancel₀ hh.ne' hz
        linarith
      subst htt
      refine ⟨?_, rfl⟩
      have hxe : (1 - t) * x i + t * x (σ i) = (1 - t) * x i' + t * x (σ i') :=
        congrArg (fun p : ℝ × ℝ × ℝ => p.1) hst
      have hye : x i * Real.sin (Real.pi * t) = x i' * Real.sin (Real.pi * t) :=
        congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hst
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · rw [← h0] at hxe
        exact hx (by simpa using hxe)
      rcases eq_or_lt_of_le ht.2 with h1 | h1
      · rw [h1] at hxe
        exact σ.injective (hx (by simpa using hxe))
      · have hs : 0 < Real.sin (Real.pi * t) :=
          Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0)
            (by nlinarith [Real.pi_pos])
        exact hx (mul_right_cancel₀ hs.ne' hye))
    (fun i t ht => by
      have hs : 0 < Real.sin (Real.pi * t) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1) (by nlinarith [Real.pi_pos, ht.2])
      have hs1 := Real.sin_le_one (Real.pi * t)
      have ha := hx01 i
      have hb := hx01 (σ i)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · show 0 < (1 - t) * x i + t * x (σ i)
        nlinarith [mul_pos (sub_pos.2 ht.2) ha.1, mul_pos ht.1 hb.1]
      · show (1 - t) * x i + t * x (σ i) < 1
        nlinarith [mul_pos (sub_pos.2 ht.2) (sub_pos.2 ha.2), mul_pos ht.1 (sub_pos.2 hb.2)]
      · show -1 < x i * Real.sin (Real.pi * t)
        nlinarith [mul_pos ha.1 hs]
      · show x i * Real.sin (Real.pi * t) < 1
        have := mul_le_mul_of_nonneg_left hs1 ha.1.le
        linarith [ha.2]
      · show 0 < h * (1 - t)
        exact mul_pos hh (sub_pos.2 ht.2)
      · show h * (1 - t) < h
        nlinarith [mul_pos hh ht.1])
    (fun i => by
      rw [swingStrand_zero]
      exact ⟨(hx01 i).1, (hx01 i).2, rfl, Or.inr rfl⟩)
    (fun i => by
      rw [swingStrand_one]
      exact ⟨(hx01 (σ i)).1, (hx01 (σ i)).2, rfl, Or.inl rfl⟩)

/-- The box of `TangleB.swingBraid` has unit width. -/
@[simp] theorem swingBraid_width (h : ℝ) (hh : 0 < h) (x : Fin n → ℝ) (hx : Function.Injective x)
    (hx01 : ∀ i, x i ∈ Ioo (0 : ℝ) 1) (σ : Equiv.Perm (Fin n)) :
    (swingBraid h hh x hx hx01 σ).width = 1 := rfl

/-- The box of `TangleB.swingBraid` has the given height. -/
@[simp] theorem swingBraid_height (h : ℝ) (hh : 0 < h) (x : Fin n → ℝ)
    (hx : Function.Injective x) (hx01 : ∀ i, x i ∈ Ioo (0 : ℝ) 1) (σ : Equiv.Perm (Fin n)) :
    (swingBraid h hh x hx hx01 σ).height = h := rfl

/-- The arcs of `TangleB.swingBraid`. -/
theorem swingBraid_arc (h : ℝ) (hh : 0 < h) (x : Fin n → ℝ) (hx : Function.Injective x)
    (hx01 : ∀ i, x i ∈ Ioo (0 : ℝ) 1) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (swingBraid h hh x hx hx01 σ).arc i = swingStrand (x i) (x (σ i)) (x i) h := rfl

/-- The image of `TangleB.swingBraid`. -/
theorem carrier_swingBraid (h : ℝ) (hh : 0 < h) (x : Fin n → ℝ) (hx : Function.Injective x)
    (hx01 : ∀ i, x i ∈ Ioo (0 : ℝ) 1) (σ : Equiv.Perm (Fin n)) :
    (swingBraid h hh x hx hx01 σ).carrier =
      ⋃ i, swingStrand (x i) (x (σ i)) (x i) h '' Icc 0 1 := by
  rw [carrier_eq_iUnion_arc]
  rfl

end TangleB
