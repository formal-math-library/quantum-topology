import Canon.Other.Proofs.Lemmas.FiniteType.Strand.Loop

/-!
# Loops through the strands of a pure braid

Each strand of a pure braid word on any number of strands is closed by a return path behind the
box, all return paths parallel. For the empty word this gives round, unlinked loops.
-/

noncomputable section

open scoped ContDiff Real

namespace Canon.BraidWord.PureLoop

open BraidGroup StrandLoop

variable {n : ℕ}

/-- The height at time `t`. -/
def height (t : ℝ) : ℝ := 1 / 2 + 2 * Real.sin (2 * π * t)

/-- The weight of the front path: `1` on the front half inside the layer of the box and `0` on
the back half there. -/
def front (t : ℝ) : ℝ := (1 + step (Real.cos (2 * π * t))) / 2

/-- The loop through the strand in position `p`: it follows the strand in front and returns at
`y = 10` along a vertical line. -/
def loop (w : BraidWord n) (p : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(p : ℝ) + 1 + front t * (strandX w p (w.length * (1 - height t)) - ((p : ℝ) + 1)),
    front t * strandY w p (w.length * (1 - height t)) + 10 * (1 - front t),
    height t]

lemma contDiff_height : ContDiff ℝ ∞ height := by
  unfold height
  fun_prop

lemma contDiff_front : ContDiff ℝ ∞ front := by
  unfold front
  exact ((contDiff_const.add (contDiff_step.comp (by fun_prop))).div_const _)

lemma contDiff_loop (w : BraidWord n) (p : Fin n) : ContDiff ℝ ∞ (loop w p) := by
  have h : ∀ j, ContDiff ℝ ∞ fun t => (strand w p (height t)) j := fun j =>
    contDiff_euclidean.1 ((contDiff_strand w p).comp contDiff_height) j
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  · simpa [loop, strand] using contDiff_const.add
      (contDiff_front.mul ((h 0).sub contDiff_const))
  · simpa [loop, strand] using (contDiff_front.mul (h 1)).add
      (contDiff_const.mul (contDiff_const.sub contDiff_front))
  · simpa [loop] using contDiff_height

lemma loop_periodic (w : BraidWord n) (p : Fin n) : Function.Periodic (loop w p) 1 := fun t => by
  simp [loop, height, front, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma front_of_pos {t : ℝ} (hz : height t ∈ Set.Icc (0 : ℝ) 1)
    (hc : 0 ≤ Real.cos (2 * π * t)) : front t = 1 := by
  have h := cos_of_mem hz
  rw [abs_of_nonneg hc] at h
  norm_num [front, step_of_le h]

lemma front_of_neg {t : ℝ} (hz : height t ∈ Set.Icc (0 : ℝ) 1)
    (hc : Real.cos (2 * π * t) < 0) : front t = 0 := by
  have h := cos_of_mem hz
  rw [abs_of_neg hc] at h
  have h' := step_of_le h
  rw [step_neg] at h'
  rw [front]
  linarith

/-- Above and below the box the strand is where it started. -/
lemma strand_outside (w : BraidWord n) (hw : toPerm (ofWord w) = 1) (p : Fin n) {z : ℝ}
    (h : z ∉ Set.Ioo (0 : ℝ) 1) :
    strandX w p (w.length * (1 - z)) = (p : ℝ) + 1 ∧ strandY w p (w.length * (1 - z)) = 0 := by
  simp only [Set.mem_Ioo, not_and_or, not_lt] at h
  rcases h with h | h
  · have hu : (w.length : ℝ) ≤ w.length * (1 - z) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
    simp [strandX_below w p hu, strandY_below w p hu, hw]
  · have hu : (w.length : ℝ) * (1 - z) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
    simp [strandX_above w p hu, strandY_above w p hu]

lemma loop_inside (w : BraidWord n) (p : Fin n) {t : ℝ} (hz : height t ∈ Set.Icc (0 : ℝ) 1)
    (hc : 0 ≤ Real.cos (2 * π * t)) : loop w p t = strand w p (height t) := by
  ext j
  fin_cases j <;> simp [loop, strand, front_of_pos hz hc]

lemma loop_eq_of_notMem (w : BraidWord n) (hw : toPerm (ofWord w) = 1) (p : Fin n) {t : ℝ}
    (h : ¬(height t ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ Real.cos (2 * π * t))) :
    loop w p t = loop ([] : BraidWord n) p t := by
  by_cases hz : height t ∈ Set.Icc (0 : ℝ) 1
  · have hc : Real.cos (2 * π * t) < 0 := not_le.1 fun hc => h ⟨hz, hc⟩
    simp [loop, front_of_neg hz hc]
  · have hz' : height t ∉ Set.Ioo (0 : ℝ) 1 := fun h => hz (Set.Ioo_subset_Icc_self h)
    obtain ⟨hX, hY⟩ := strand_outside w hw p hz'
    obtain ⟨hX', hY'⟩ := strand_outside ([] : BraidWord n) (by simp [ofWord]) p hz'
    simp only [loop, hX, hY, hX', hY']

lemma loop_mem_box_iff (w : BraidWord n) (p : Fin n) (t : ℝ) :
    loop w p t ∈ box n ↔ height t ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ Real.cos (2 * π * t) := by
  constructor
  · intro h
    have hz : height t ∈ Set.Icc (0 : ℝ) 1 := by simpa [box, loop] using h.2.2
    refine ⟨hz, not_lt.1 fun hc => ?_⟩
    have := h.2.1.2
    norm_num [loop, front_of_neg hz hc] at this
  · rintro ⟨hz, hc⟩
    rw [loop_inside w p hz hc]
    exact geometricBraid_subset_box w (Set.mem_iUnion.2 ⟨p, _, hz, rfl⟩)

lemma range_inter_box (w : BraidWord n) :
    (⋃ p, Set.range (loop w p)) ∩ box n = geometricBraid w := by
  ext x
  constructor
  · rintro ⟨hx, hb⟩
    obtain ⟨p, t, rfl⟩ := Set.mem_iUnion.1 hx
    obtain ⟨hz, hc⟩ := (loop_mem_box_iff w p t).1 hb
    rw [loop_inside w p hz hc]
    exact Set.mem_iUnion.2 ⟨p, _, hz, rfl⟩
  · intro hx
    refine ⟨?_, geometricBraid_subset_box w hx⟩
    obtain ⟨p, z, hz, rfl⟩ := Set.mem_iUnion.1 hx
    refine Set.mem_iUnion.2 ⟨p, Real.arcsin ((2 * z - 1) / 4) / (2 * π), ?_⟩
    have e : 2 * π * (Real.arcsin ((2 * z - 1) / 4) / (2 * π)) =
        Real.arcsin ((2 * z - 1) / 4) := by field_simp
    have hh : height (Real.arcsin ((2 * z - 1) / 4) / (2 * π)) = z := by
      rw [height, e, Real.sin_arcsin (by linarith [hz.1]) (by linarith [hz.2])]
      ring
    rw [loop_inside w p (hh.symm ▸ hz) (e.symm ▸ Real.cos_arcsin_nonneg _), hh]

lemma loop_eq_imp (w : BraidWord n) (hw : toPerm (ofWord w) = 1) {p q : Fin n} {s t : ℝ}
    (h : loop w p s = loop w q t) : p = q ∧ ∃ k : ℤ, t = s + k := by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  simp [loop] at h0 h1 h2
  rw [h2] at h0 h1
  set u := (w.length : ℝ) * (1 - height t) with hu
  have hpq : p = q := by
    by_cases hz : height t ∈ Set.Icc (0 : ℝ) 1
    · have hzs : height s ∈ Set.Icc (0 : ℝ) 1 := h2 ▸ hz
      have hYp := abs_le.1 (strand_mem_box w p u).2
      have hYq := abs_le.1 (strand_mem_box w q u).2
      rcases lt_or_ge (Real.cos (2 * π * s)) 0 with hs | hs <;>
        rcases lt_or_ge (Real.cos (2 * π * t)) 0 with ht | ht
      · simp [front_of_neg hzs hs, front_of_neg hz ht, Fin.val_inj] at h0
        exact h0
      · simp [front_of_neg hzs hs, front_of_pos hz ht] at h1
        linarith
      · simp [front_of_pos hzs hs, front_of_neg hz ht] at h1
        linarith
      · simp [front_of_pos hzs hs, front_of_pos hz ht] at h0 h1
        exact strandXY_injective w h0 h1
    · have hz' : height t ∉ Set.Ioo (0 : ℝ) 1 := fun h => hz (Set.Ioo_subset_Icc_self h)
      rw [hu, (strand_outside w hw p hz').1, (strand_outside w hw q hz').1] at h0
      simpa [Fin.val_inj] using h0
  subst hpq
  refine ⟨rfl, ?_⟩
  have hYp := abs_le.1 (strand_mem_box w p u).2
  have hf : front s = front t :=
    sub_eq_zero.1 (((mul_eq_zero.1 (show (front s - front t) * (strandY w p u - 10) = 0 by
      linarith)).resolve_right (by linarith)))
  have hstep : step (Real.cos (2 * π * s)) = step (Real.cos (2 * π * t)) := by
    simp only [front] at hf
    linarith
  have hsin : Real.sin (2 * π * s) = Real.sin (2 * π * t) := by
    simp only [height] at h2
    linarith
  have hcos : Real.cos (2 * π * s) = Real.cos (2 * π * t) := by
    have a := Real.sin_sq_add_cos_sq (2 * π * s)
    have b := Real.sin_sq_add_cos_sq (2 * π * t)
    rw [hsin] at a
    rcases sq_eq_sq_iff_eq_or_eq_neg.1
      (show Real.cos (2 * π * s) ^ 2 = Real.cos (2 * π * t) ^ 2 by linarith) with e | e
    · exact e
    · rw [e, step_neg] at hstep
      rcases lt_trichotomy (Real.cos (2 * π * t)) 0 with hl | hl | hl
      · have := step_pos (neg_pos.2 hl) (by linarith [Real.neg_one_le_cos (2 * π * t)])
        rw [step_neg] at this
        linarith
      · rw [e, hl]; simp
      · have := step_pos hl (Real.cos_le_one _)
        linarith
  obtain ⟨k, hk⟩ := exists_int_of_cos_sin hcos hsin
  exact ⟨k, by linarith⟩

lemma loop_deriv_ne_zero (w : BraidWord n) (hw : toPerm (ofWord w) = 1) (p : Fin n) (t : ℝ) :
    deriv (loop w p) t ≠ 0 := by
  intro h
  have e₂ := KnotExample.deriv_coord (contDiff_loop w p) 2 t
  have hc : Real.cos (2 * π * t) = 0 := by
    simp [loop, height, h, (((hasDerivAt_two_pi_mul t).sin.const_mul 2).const_add
      ((2 : ℝ)⁻¹)).deriv] at e₂
    exact e₂
  have hs : Real.sin (2 * π * t) = 1 ∨ Real.sin (2 * π * t) = -1 := by
    have := Real.sin_sq_add_cos_sq (2 * π * t)
    rw [hc] at this
    exact sq_eq_one_iff.1 (by linarith)
  have hz : ∀ᶠ r in nhds t, height r ∉ Set.Icc (0 : ℝ) 1 :=
    (isClosed_Icc.preimage contDiff_height.continuous).isOpen_compl.mem_nhds (by
      rcases hs with hs | hs <;> simp [height, hs] <;> norm_num)
  have hev : (fun r => loop w p r 1) =ᶠ[nhds t] fun r => 10 * (1 - front r) := by
    filter_upwards [hz] with r hr
    simp [loop, (strand_outside w hw p fun h => hr (Set.Ioo_subset_Icc_self h)).2]
  have hstep : HasDerivAt (fun r => step (Real.cos (2 * π * r)))
      (-Real.sin (2 * π * t) * (2 * π)) t := by
    simpa [Function.comp_def] using
      (hasDerivAt_step_zero).comp_of_eq t (hasDerivAt_two_pi_mul t).cos hc.symm
  have hd : HasDerivAt (fun r => 10 * (1 - front r))
      (10 * -(-Real.sin (2 * π * t) * (2 * π) / 2)) t :=
    (((hstep.const_add 1).div_const 2).const_sub 1).const_mul 10
  have e₁ := KnotExample.deriv_coord (contDiff_loop w p) 1 t
  rw [hev.deriv_eq, hd.deriv, h] at e₁
  rcases hs with hs | hs <;> simp [hs, Real.pi_ne_zero] at e₁

end Canon.BraidWord.PureLoop
