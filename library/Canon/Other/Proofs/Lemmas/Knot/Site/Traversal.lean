import Canon.Other.Proofs.Lemmas.Knot.Site.Model
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Ways through the model of a site

A curve along the field of the model enters the ball at the ends `(x, y)` of the strands with
`xy < 0` and, when it leaves, does so at an end with `xy > 0`, with `y` of the same sign.
-/

noncomputable section

open Set Filter Function Metric Real
open scoped Topology ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The point at height `y` of the strand at `x = σ`, running with `y`. -/
def strandPoint (σ y : ℝ) : E3 :=
  EuclideanSpace.single 0 σ + y • EuclideanSpace.single 1 σ

lemma strandPoint_apply (σ y : ℝ) :
    strandPoint σ y 0 = σ ∧ strandPoint σ y 1 = y * σ ∧ strandPoint σ y 2 = 0 := by
  simp [strandPoint]

/-- The strand moves along `σ ∂/∂y`. -/
lemma hasDerivAt_strandPoint (σ y : ℝ) :
    HasDerivAt (strandPoint σ) (σ • EuclideanSpace.single 1 (1 : ℝ)) y := by
  rw [show σ • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) = EuclideanSpace.single 1 σ by
    ext i; fin_cases i <;> simp]
  exact (((hasDerivAt_id y).smul_const (EuclideanSpace.single 1 σ)).const_add
    (EuclideanSpace.single 0 σ)).congr_deriv (one_smul ℝ _)

lemma norm_strandPoint_sq {σ y : ℝ} (hσ : σ ^ 2 = 1) : ‖strandPoint σ y‖ ^ 2 = 1 + y ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := strandPoint_apply σ y
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h0, h1, h2]
  linear_combination (1 + y ^ 2) * hσ

/-- The points of the strand up to height `√3` are in the model. -/
lemma strandPoint_mem {σ y : ℝ} (hσ : σ ^ 2 = 1) (hy : y ∈ Icc (-√3) √3) :
    strandPoint σ y ∈ siteStrands := by
  obtain ⟨h0, -, h2⟩ := strandPoint_apply σ y
  refine ⟨?_, h2, by rw [h0, hσ]⟩
  have := norm_strandPoint_sq (y := y) hσ
  rw [mem_closedBall_zero_iff]
  nlinarith [sq_le_sq' hy.1 hy.2, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
    norm_nonneg (strandPoint σ y)]

/-- Every point of the strands is one of these. -/
lemma eq_strandPoint_of_mem {p : E3} (hp : p ∈ siteStrands) :
    p = strandPoint (p 0) (p 0 * p 1) ∧ p 0 * p 1 ∈ Icc (-√3) √3 := by
  obtain ⟨hb, h2, h0⟩ := hp
  refine ⟨?_, ?_⟩
  · obtain ⟨e0, e1, e2⟩ := strandPoint_apply (p 0) (p 0 * p 1)
    ext i
    fin_cases i
    · exact e0.symm
    · show p 1 = strandPoint _ _ 1
      rw [e1]
      linear_combination (-p 1) * h0
    · show p 2 = strandPoint _ _ 2
      rw [e2, h2]
  · have hn := EuclideanSpace.real_norm_sq_eq p
    rw [mem_closedBall_zero_iff] at hb
    rw [Fin.sum_univ_three, h2, h0] at hn
    rw [mem_Icc, ← abs_le]
    exact Real.abs_le_sqrt (by nlinarith [norm_nonneg p])

/-- The caps miss the plane `y = 0`. -/
lemma siteCaps_apply_one_ne_zero {p : E3} (hp : p ∈ siteCaps) : p 1 ≠ 0 := fun h => by
  have := hp.2.2
  rw [h, show siteCutoff 0 = 1 from smoothTransition.one_of_one_le (by norm_num)] at this
  nlinarith

/-- Outside the open ball the caps are the four ends of the strands. -/
lemma siteCaps_outside_ball {p : E3} (hp : p ∈ siteCaps) (hb : p ∉ ball (0 : E3) 2) :
    p ∈ siteStrands ∧ p ∉ siteCore ∧ (p 0 * p 1) ^ 2 = 3 ∧
      inner ℝ p (siteField p) = p 0 * p 1 := by
  have hc : p ∉ siteCore := fun h => hb (siteCore_subset_ball h)
  have hs := (mem_siteCaps_iff hc).1 hp
  refine ⟨hs, hc, ?_, ?_⟩
  · have hn := EuclideanSpace.real_norm_sq_eq p
    rw [Fin.sum_univ_three, hs.2.1, hs.2.2] at hn
    have h2 : ‖p‖ = 2 := le_antisymm (mem_closedBall_zero_iff.1 hs.1)
      (not_lt.1 fun h => hb (mem_ball_zero_iff.2 h))
    rw [h2] at hn
    rw [mul_pow, hs.2.2]
    linarith
  · rw [siteField_eq_of_notMem hs hc, inner_smul_right, EuclideanSpace.inner_single_right]
    simp

/-- The ends of the strands are on the caps and outside the open ball. -/
lemma strandPoint_mem_siteCaps {σ y : ℝ} (hσ : σ ^ 2 = 1) (hy : y ^ 2 = 3) :
    strandPoint σ y ∈ siteCaps ∧ strandPoint σ y ∉ ball (0 : E3) 2 ∧
      strandPoint σ y 0 * strandPoint σ y 1 = y := by
  obtain ⟨h0, h1, -⟩ := strandPoint_apply σ y
  have hs : strandPoint σ y ∈ siteStrands := strandPoint_mem hσ <| by
    rw [mem_Icc, ← abs_le]
    exact Real.abs_le_sqrt hy.le
  have hb : strandPoint σ y ∉ ball (0 : E3) 2 := fun h => by
    have := norm_strandPoint_sq (y := y) hσ
    rw [mem_ball_zero_iff] at h
    nlinarith [norm_nonneg (strandPoint σ y)]
  refine ⟨(mem_siteCaps_iff fun h => hb (siteCore_subset_ball h)).2 hs, hb, ?_⟩
  rw [h0, h1]
  linear_combination y * hσ

/-- A curve along the field at an end of a strand with `xy < 0` runs into the open ball. -/
lemma eventually_mem_ball_of_entry {c : ℝ → E3} {s r : ℝ} (hr : 0 < r) (hs : c s ∈ siteCaps)
    (hb : c s ∉ ball (0 : E3) 2) (hneg : c s 0 * c s 1 < 0)
    (hd : HasDerivAt c (r • siteField (c s)) s) : ∀ᶠ t in 𝓝[>] s, c t ∈ ball (0 : E3) 2 := by
  obtain ⟨hstr, -, -, hin⟩ := siteCaps_outside_ball hs hb
  have hf := hd.norm_sq
  have hlt : 2 * inner ℝ (c s) (r • siteField (c s)) < 0 := by
    rw [inner_smul_right, hin]
    nlinarith
  filter_upwards [(hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
    (hf.hasDerivWithinAt (s := Ioi s)) |>.eventually (gt_mem_nhds hlt), self_mem_nhdsWithin]
    with t ht (hst : s < t)
  have hle : ‖c t‖ ^ 2 < ‖c s‖ ^ 2 := by
    rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hst), zero_mul] at ht
    linarith
  rw [mem_ball_zero_iff]
  nlinarith [mem_closedBall_zero_iff.1 hstr.1, norm_nonneg (c t), norm_nonneg (c s)]

/-- Along a path in the caps `y` keeps its sign. -/
theorem mul_pos_of_forall_mem_siteCaps {c : ℝ → E3} {s e : ℝ} (hse : s ≤ e) (hc : Continuous c)
    (h : ∀ t ∈ Icc s e, c t ∈ siteCaps) : 0 < c s 1 * c e 1 := by
  by_contra hle
  have hco : ContinuousOn (fun t => c t 1) (Icc s e) := by fun_prop
  obtain ⟨t, ht, ht0⟩ : ∃ t ∈ Icc s e, c t 1 = 0 := by
    rcases mul_nonpos_iff.1 (not_lt.1 hle) with h | h
    · exact intermediate_value_Icc' hse hco ⟨h.2, h.1⟩
    · exact intermediate_value_Icc hse hco ⟨h.1, h.2⟩
  exact siteCaps_apply_one_ne_zero (h t ht) ht0

/-- A curve in the caps along their field that does not stay in the open ball first leaves it at
an end of a strand with `xy > 0`. -/
theorem exists_exit {c : ℝ → E3} {s : ℝ} (hc : Continuous c)
    (hcaps : ∀ t, c t ∈ closedBall (0 : E3) 2 → c t ∈ siteCaps)
    (hd : ∀ t, c t ∈ closedBall (0 : E3) 2 → ∃ r : ℝ, 0 < r ∧
      HasDerivAt c (r • siteField (c t)) t)
    (hs : c s ∈ ball (0 : E3) 2) (hout : ∃ t, s ≤ t ∧ c t ∉ ball (0 : E3) 2) :
    ∃ e, s < e ∧ (∀ t ∈ Ico s e, c t ∈ ball (0 : E3) 2) ∧
      ∃ σ : ℝ, σ ^ 2 = 1 ∧ c e = strandPoint σ √3 := by
  set T : Set ℝ := Ici s ∩ c ⁻¹' (ball (0 : E3) 2)ᶜ
  have hTbdd : BddBelow T := ⟨s, fun t ht => ht.1⟩
  have hT : sInf T ∈ T :=
    (isClosed_Ici.inter (isOpen_ball.isClosed_compl.preimage hc)).csInf_mem hout hTbdd
  set e := sInf T
  have hse : s < e := lt_of_le_of_ne hT.1 fun h => hT.2 (h ▸ hs)
  have hbefore : ∀ t ∈ Ico s e, c t ∈ ball (0 : E3) 2 := fun t ht =>
    not_not.1 fun h => not_le.2 ht.2 (csInf_le hTbdd ⟨ht.1, h⟩)
  have hclosed : ∀ t ∈ Icc s e, c t ∈ closedBall (0 : E3) 2 := by
    have : closure (Ico s e) ⊆ c ⁻¹' closedBall (0 : E3) 2 :=
      closure_minimal (fun t ht => ball_subset_closedBall (hbefore t ht))
        (isClosed_closedBall.preimage hc)
    rwa [closure_Ico hse.ne] at this
  have he := hclosed e (right_mem_Icc.2 hse.le)
  obtain ⟨hstr, -, hsq, hin⟩ := siteCaps_outside_ball (hcaps e he) hT.2
  obtain ⟨r, hr, hde⟩ := hd e he
  have hnn : 0 ≤ 2 * inner ℝ (c e) (r • siteField (c e)) := by
    refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).1
      (hde.norm_sq.hasDerivWithinAt (s := Iio e))) ?_
    filter_upwards [Ico_mem_nhdsLT hse] with t ht
    have h2 : (2 : ℝ) ≤ ‖c e‖ := not_lt.1 fun h => hT.2 (mem_ball_zero_iff.2 h)
    rw [slope_def_field]
    exact div_nonneg_of_nonpos
      (by nlinarith [mem_ball_zero_iff.1 (hbefore t ht), norm_nonneg (c t)])
      (by linarith [ht.2])
  rw [inner_smul_right, hin] at hnn
  obtain ⟨hpt, -⟩ := eq_strandPoint_of_mem hstr
  have h3 : c e 0 * c e 1 = √3 := by
    rw [← hsq, Real.sqrt_sq (by nlinarith)]
  exact ⟨e, hse, hbefore, _, hstr.2.2, h3 ▸ hpt⟩

end Canon
