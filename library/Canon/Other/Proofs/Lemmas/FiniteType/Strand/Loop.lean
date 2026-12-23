import Canon.Other.Proofs.FiniteType.Goussarov.GeometricBraid
import Canon.Other.Proofs.Knot.KnotType
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.GeometricStrands
import Canon.Other.Proofs.Lemmas.Knot.ExampleCurves

/-!
# Loops through a braid on two strands

A word on two strands is closed to a loop by two arcs outside the box, so that the two strands
are carried to each other by a half-turn.
-/

noncomputable section

open scoped ContDiff Real
open Real (smoothTransition)

namespace Canon.BraidWord.StrandLoop

open BraidGroup

variable {n : ℕ}

/-- A smooth odd step: `-1` left of `-1/2`, `1` right of `1/2`, the identity near `0`. -/
def step (c : ℝ) : ℝ :=
  c + smoothTransition (4 * c - 1) * (1 - c) + smoothTransition (-4 * c - 1) * (-1 - c)

lemma step_of_le {c : ℝ} (h : 1 / 2 ≤ c) : step c = 1 := by
  rw [step, smoothTransition.one_of_one_le (x := 4 * c - 1) (by linarith),
    smoothTransition.zero_of_nonpos (x := -4 * c - 1) (by linarith)]
  ring

lemma step_neg (c : ℝ) : step (-c) = -step c := by
  rw [step, step, show 4 * -c - 1 = -4 * c - 1 by ring, show -4 * -c - 1 = 4 * c - 1 by ring]
  ring

lemma step_pos {c : ℝ} (h₀ : 0 < c) (h₁ : c ≤ 1) : 0 < step c := by
  simp only [step, smoothTransition.zero_of_nonpos (x := -4 * c - 1) (by linarith), zero_mul,
    add_zero]
  nlinarith [smoothTransition.nonneg (4 * c - 1)]

lemma hasDerivAt_step_zero : HasDerivAt step 1 0 := by
  refine (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (show (-1 / 4 : ℝ) < 0 by norm_num)
    (show (0 : ℝ) < 1 / 4 by norm_num)] with c hc
  rw [step, smoothTransition.zero_of_nonpos (x := 4 * c - 1) (by linarith [hc.2]),
    smoothTransition.zero_of_nonpos (x := -4 * c - 1) (by linarith [hc.1])]
  simp

lemma contDiff_step : ContDiff ℝ ∞ step :=
  (contDiff_id.add ((smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop))).add
    ((smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop))

/-- A loop through the two positions `x = 1, 2` of the box, in which the strand of the word in
position `1` at the top is followed and, on the other side, its half-turn about `x = 3/2`. -/
def loop (w : BraidWord 2) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3 / 2 + step (Real.cos (2 * π * t)) *
      (strandX w 1 (w.length * (1 - (1 / 2 + 2 * Real.sin (2 * π * t)))) - 3 / 2),
    step (Real.cos (2 * π * t)) *
      strandY w 1 (w.length * (1 - (1 / 2 + 2 * Real.sin (2 * π * t)))),
    1 / 2 + 2 * Real.sin (2 * π * t)]

/-- The two strands of the word are carried to each other by the half-turn about `x = 3/2`. -/
def IsHalfTurnSymmetric (w : BraidWord 2) : Prop :=
  ∀ u, strandX w 0 u = 3 - strandX w 1 u ∧ strandY w 0 u = -strandY w 1 u

lemma symmetric_of (w : BraidWord 2) : IsHalfTurnSymmetric w := by
  induction w with
  | nil => intro u; norm_num [strandX, strandY]
  | cons l w ih =>
    intro u
    obtain ⟨⟨i, hi⟩, b⟩ := l
    obtain rfl : i = 0 := by omega
    obtain ⟨h1, h2⟩ := ih (u - 1)
    constructor <;> cases b <;>
      simp [strandX, strandY, left, right, h1, h2] <;> ring

lemma contDiff_loop (w : BraidWord 2) : ContDiff ℝ ∞ (loop w) := by
  have hX := (contDiff_strand w 1)
  have hs : ContDiff ℝ ∞ fun t : ℝ => 1 / 2 + 2 * Real.sin (2 * π * t) := by fun_prop
  have hc : ContDiff ℝ ∞ fun t : ℝ => step (Real.cos (2 * π * t)) :=
    contDiff_step.comp (by fun_prop)
  have h : ∀ j, ContDiff ℝ ∞ fun t : ℝ =>
      (strand w 1 (1 / 2 + 2 * Real.sin (2 * π * t))) j := fun j =>
    contDiff_euclidean.1 (hX.comp hs) j
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  · simpa [loop, strand] using contDiff_const.add (hc.mul ((h 0).sub contDiff_const))
  · simpa [loop, strand] using hc.mul (h 1)
  · simpa [loop] using hs

lemma loop_periodic (w : BraidWord 2) : Function.Periodic (loop w) 1 := fun t => by
  simp [loop, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma loop_deriv_ne_zero (w : BraidWord 2) (t : ℝ) : deriv (loop w) t ≠ 0 := by
  intro h
  have e₂ := KnotExample.deriv_coord (contDiff_loop w) 2 t
  have hc : Real.cos (2 * π * t) = 0 := by
    simp [loop, h, (((hasDerivAt_two_pi_mul t).sin.const_mul 2).const_add
      ((2 : ℝ)⁻¹)).deriv] at e₂
    exact e₂
  have hs : Real.sin (2 * π * t) = 1 ∨ Real.sin (2 * π * t) = -1 := by
    have := Real.sin_sq_add_cos_sq (2 * π * t)
    rw [hc] at this
    exact sq_eq_one_iff.1 (by linarith)
  set u := (w.length : ℝ) * (1 - (1 / 2 + 2 * Real.sin (2 * π * t))) with hu
  have hX : strandX w 1 u - 3 / 2 ≠ 0 := by
    rcases hs with hs | hs
    · rw [strandX_above w 1 (by rw [hu, hs]; nlinarith [w.length.cast_nonneg (α := ℝ)])]
      norm_num
    · rw [strandX_below w 1
        (by rw [hu, hs]; nlinarith [w.length.cast_nonneg (α := ℝ)])]
      generalize (toPerm (ofWord w))⁻¹ (1 : Fin 2) = q
      fin_cases q <;> norm_num
  have hd : HasDerivAt (fun s => step (Real.cos (2 * π * s)))
      (-Real.sin (2 * π * t) * (2 * π)) t := by
    have h1' : HasDerivAt step (1 : ℝ) 0 := hasDerivAt_step_zero
    have h2 := h1'.comp_of_eq t (hasDerivAt_two_pi_mul t).cos hc.symm
    simpa [Function.comp_def] using h2
  have hF : DifferentiableAt ℝ
      (fun s => strandX w 1 (w.length * (1 - (1 / 2 + 2 * Real.sin (2 * π * s)))) - 3 / 2) t := by
    have := (contDiff_euclidean.1 ((contDiff_strand w 1).comp
      (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => 1 / 2 + 2 * Real.sin (2 * π * s))) 0).differentiable
        (by simp) t
    simpa [strand] using this.sub_const (3 / 2)
  have e₀ := KnotExample.deriv_coord (contDiff_loop w) 0 t
  have hstep : step 0 = 0 := by simp [step, smoothTransition.zero_of_nonpos]
  set F := fun s => strandX w 1 (w.length * (1 - (1 / 2 + 2 * Real.sin (2 * π * s)))) - 3 / 2
    with hFdef
  have hD : deriv (fun u => loop w u 0) t =
      -Real.sin (2 * π * t) * (2 * π) * F t + step (Real.cos (2 * π * t)) * deriv F t := by
    refine HasDerivAt.deriv ?_
    simpa [loop, hFdef] using (hd.mul hF.hasDerivAt).const_add (3 / 2 : ℝ)
  rw [hD, h, hc, hstep] at e₀
  have hFt : F t ≠ 0 := hX
  rcases hs with hs | hs <;> simp [hs, hFt, Real.pi_ne_zero] at e₀

lemma loop_eq_imp (w : BraidWord 2) (s t : ℝ) (h : loop w s = loop w t) :
    (s : UnitAddCircle) = t := by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  simp [loop] at h0 h1 h2
  have hsin : Real.sin (2 * π * s) = Real.sin (2 * π * t) := h2
  set u := (w.length : ℝ) * (1 - ((2 : ℝ)⁻¹ + 2 * Real.sin (2 * π * t))) with hu
  rw [hsin] at h0 h1
  have hne : strandX w 1 u - 3 / 2 ≠ 0 ∨ strandY w 1 u ≠ 0 := by
    by_contra hh
    push Not at hh
    obtain ⟨e1, e2⟩ := symmetric_of w u
    exact absurd (strandXY_injective w (p := 0) (q := 1) (u := u)
      (by linarith [hh.1]) (by linarith [hh.2])) (by decide)
  have hstep : step (Real.cos (2 * π * s)) = step (Real.cos (2 * π * t)) := by
    rcases hne with hne | hne
    · exact mul_right_cancel₀ hne h0
    · exact mul_right_cancel₀ hne h1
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
  rw [hk]
  simp

/-- The knot of the loop. -/
def loopKnot (w : BraidWord 2) : Knot :=
  Knot.ofCurve (loop w) (contDiff_loop w) (loop_periodic w) (loop_deriv_ne_zero w)
    (loop_eq_imp w)

lemma cos_of_mem {t : ℝ} (h : 1 / 2 + 2 * Real.sin (2 * π * t) ∈ Set.Icc (0 : ℝ) 1) :
    1 / 2 ≤ |Real.cos (2 * π * t)| := by
  have := Real.sin_sq_add_cos_sq (2 * π * t)
  rw [← sq_abs (Real.cos (2 * π * t))] at this
  obtain ⟨h₀, h₁⟩ := h
  nlinarith [abs_nonneg (Real.cos (2 * π * t)),
    sq_le_sq' (show -(1 / 4) ≤ Real.sin (2 * π * t) by linarith)
      (show Real.sin (2 * π * t) ≤ 1 / 4 by linarith)]

lemma loop_inside (w : BraidWord 2) (t : ℝ)
    (h : 1 / 2 + 2 * Real.sin (2 * π * t) ∈ Set.Icc (0 : ℝ) 1) :
    loop w t = strand w (if 0 < Real.cos (2 * π * t) then 1 else 0)
      (1 / 2 + 2 * Real.sin (2 * π * t)) := by
  obtain ⟨e1, e2⟩ :=
    symmetric_of w (w.length * (1 - (1 / 2 + 2 * Real.sin (2 * π * t))))
  have hc := cos_of_mem h
  rcases le_or_gt 0 (Real.cos (2 * π * t)) with hs | hs
  · rw [abs_of_nonneg hs] at hc
    rw [if_pos (by linarith)]
    ext j; fin_cases j <;> simp [loop, strand, step_of_le hc]
  · rw [abs_of_neg hs] at hc
    have := step_of_le hc
    rw [step_neg] at this
    have hst : step (Real.cos (2 * π * t)) = -1 := by linarith
    rw [if_neg (by linarith)]
    ext j; fin_cases j
    · simp [loop, strand, hst] at e1 ⊢
      linarith
    · simp [loop, strand, hst] at e2 ⊢
      linarith
    · simp [loop, strand]

lemma range_loop_inter_box (w : BraidWord 2) :
    Set.range (loop w) ∩ box 2 = geometricBraid w := by
  ext x
  constructor
  · rintro ⟨⟨t, rfl⟩, hx⟩
    have hz : 1 / 2 + 2 * Real.sin (2 * π * t) ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [box, loop] using hx.2.2
    rw [loop_inside w t hz]
    exact Set.mem_iUnion.2 ⟨_, _, hz, rfl⟩
  · intro hx
    refine ⟨?_, geometricBraid_subset_box w hx⟩
    obtain ⟨p, z, hz, rfl⟩ := Set.mem_iUnion.1 hx
    have hy : (2 * z - 1) / 4 ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    set θ := Real.arcsin ((2 * z - 1) / 4) with hθ
    have hsin : Real.sin θ = (2 * z - 1) / 4 := Real.sin_arcsin hy.1 hy.2
    have hcos : 0 < Real.cos θ := by
      rw [hθ, Real.cos_arcsin, Real.sqrt_pos]
      nlinarith [hz.1, hz.2]
    fin_cases p
    · refine ⟨(π - θ) / (2 * π), ?_⟩
      have e : 2 * π * ((π - θ) / (2 * π)) = π - θ := by field_simp
      have hze : 1 / 2 + 2 * Real.sin (2 * π * ((π - θ) / (2 * π))) = z := by
        rw [e, Real.sin_pi_sub, hsin]; ring
      rw [loop_inside w _ (by rw [hze]; exact hz), hze, e, Real.cos_pi_sub,
        if_neg (by linarith)]
      rfl
    · refine ⟨θ / (2 * π), ?_⟩
      have e : 2 * π * (θ / (2 * π)) = θ := by field_simp
      have hze : 1 / 2 + 2 * Real.sin (2 * π * (θ / (2 * π))) = z := by
        rw [e, hsin]; ring
      rw [loop_inside w _ (by rw [hze]; exact hz), hze, e, if_pos hcos]
      rfl

lemma loop_mem_box_iff (w : BraidWord 2) (t : ℝ) :
    loop w t ∈ box 2 ↔ 1 / 2 + 2 * Real.sin (2 * π * t) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨fun h => by simpa [box, loop] using h.2.2, fun h => ?_⟩
  rw [loop_inside w t h]
  exact geometricBraid_subset_box w (Set.mem_iUnion.2 ⟨_, _, h, rfl⟩)

end Canon.BraidWord.StrandLoop

end
