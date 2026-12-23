import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.HandleCurves

/-!
# A handle off the rim, over the plane

Off the rim of the hole the plane with a handle is the plane less two ovals: the point over
`(x, y)` on a sheet goes to `(x, ± √y)`, which keeps the points where the surface is the plane.

## Main definitions

* `Canon.SurgeryDiagram.flatten`, `Canon.SurgeryDiagram.uncap`: the map to the plane and back;
* `Canon.SurgeryDiagram.oval`: the two closed ovals left out.

## Main results

* `Canon.SurgeryDiagram.uncap_flatten`, `Canon.SurgeryDiagram.flatten_uncap`: they are inverse;
* `Canon.SurgeryDiagram.meridianDisc_eq_rimDisc_iff`: the meridian meets the rim once.
-/

noncomputable section

open Set
open scoped ContDiff Real

namespace Canon.SurgeryDiagram

/-- Off the rim: a point of the surface as a point of the plane. -/
def flatten (P : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (P.1, P.2.1 / √(weight (holeDist P.1 (P.2.2 + P.2.1 ^ 2))))

/-- A point of the plane outside the ovals as a point of the surface. -/
def uncap (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (q.1, q.2 * √(weight (holeDist q.1 (q.2 ^ 2))), q.2 ^ 2 * (1 - weight (holeDist q.1 (q.2 ^ 2))))

theorem uncap_add_sq {q : ℝ × ℝ} (h : 1 / 4 ≤ holeDist q.1 (q.2 ^ 2)) :
    (uncap q).2.2 + (uncap q).2.1 ^ 2 = q.2 ^ 2 := by
  rw [uncap, mul_pow, Real.sq_sqrt (weight_rim ▸ monotone_weight h)]
  ring

theorem bump_uncap {q : ℝ × ℝ} (h : 1 / 4 ≤ holeDist q.1 (q.2 ^ 2)) :
    bump (uncap q).1 (uncap q).2.1 (uncap q).2.2 = (uncap q).2.2 := by
  rw [bump_eq_iff, uncap_add_sq h, potential, uncap, mul_pow,
    Real.sq_sqrt (weight_rim ▸ monotone_weight h)]

theorem flatten_uncap {q : ℝ × ℝ} (h : 1 / 4 < holeDist q.1 (q.2 ^ 2)) :
    flatten (uncap q) = q := by
  rw [flatten, uncap_add_sq h.le, uncap,
    mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (weight_pos h)).ne']

/-- Off the rim a point of the surface lies over the plane outside the hole. -/
theorem lt_holeDist_of_bump_eq {P : ℝ × ℝ × ℝ} (e : bump P.1 P.2.1 P.2.2 = P.2.2)
    (h : P.2.1 ≠ 0 ∨ holeDist P.1 P.2.2 ≠ 1 / 4) :
    1 / 4 < holeDist P.1 (P.2.2 + P.2.1 ^ 2) := by
  have hz := bump_eq_iff.1 e
  have h2 := (potential_nonneg_iff.1 (hz ▸ sq_nonneg P.2.1)).2
  refine lt_of_le_of_ne h2 fun e4 => ?_
  rw [potential, ← e4, weight_rim, mul_zero] at hz
  have hw : P.2.1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 hz
  exact h.elim (absurd hw) fun h => h (by simpa [hw] using e4.symm)

theorem sq_flatten {P : ℝ × ℝ × ℝ} (e : bump P.1 P.2.1 P.2.2 = P.2.2)
    (h : 1 / 4 < holeDist P.1 (P.2.2 + P.2.1 ^ 2)) :
    (flatten P).2 ^ 2 = P.2.2 + P.2.1 ^ 2 := by
  have hz := bump_eq_iff.1 e
  rw [flatten, div_pow, Real.sq_sqrt (weight_pos h).le, div_eq_iff (weight_pos h).ne']
  exact hz

theorem uncap_flatten {P : ℝ × ℝ × ℝ} (e : bump P.1 P.2.1 P.2.2 = P.2.2)
    (h : 1 / 4 < holeDist P.1 (P.2.2 + P.2.1 ^ 2)) : uncap (flatten P) = P := by
  have hz := bump_eq_iff.1 e
  rw [potential] at hz
  rw [uncap, sq_flatten e h, show (flatten P).1 = P.1 from rfl]
  refine Prod.ext rfl (Prod.ext ?_ (by simp only; linarith))
  exact div_mul_cancel₀ _ (Real.sqrt_pos.2 (weight_pos h)).ne'

theorem continuousOn_flatten :
    ContinuousOn flatten {P | 1 / 4 < holeDist P.1 (P.2.2 + P.2.1 ^ 2)} :=
  continuousOn_fst.prodMk (continuousOn_snd.fst.div
    (contDiff_weight.continuous.comp (by unfold holeDist; fun_prop)).sqrt.continuousOn
    fun _ h => (Real.sqrt_pos.2 (weight_pos h)).ne')

theorem continuous_uncap : Continuous uncap := by
  have h : Continuous fun q : ℝ × ℝ => weight (holeDist q.1 (q.2 ^ 2)) :=
    contDiff_weight.continuous.comp (by unfold holeDist; fun_prop)
  exact continuous_fst.prodMk ((continuous_snd.mul h.sqrt).prodMk
    ((continuous_snd.pow 2).mul (continuous_const.sub h)))

/-- Where the surface is the plane nothing moves. -/
theorem uncap_eq_self {x u : ℝ} (h : 3 / 8 ≤ holeDist x (u ^ 2)) : uncap (x, u) = (x, u, 0) := by
  simp [uncap, weight_eq_one h]

theorem flatten_eq_self {P : ℝ × ℝ × ℝ} (h : 3 / 8 ≤ holeDist P.1 (P.2.2 + P.2.1 ^ 2)) :
    flatten P = (P.1, P.2.1) := by
  simp [flatten, weight_eq_one h]

/-- The handle moves only inside a box. -/
theorem abs_lt_of_holeDist_le {x u : ℝ} (h : holeDist x (u ^ 2) ≤ 3 / 8) :
    |x| < 5 / 8 ∧ |u| < 13 / 10 := by
  obtain ⟨hx, hy⟩ := holeDist_le_imp h
  rw [abs_lt] at hy
  exact ⟨hx, abs_lt_of_sq_lt_sq (by linarith) (by norm_num)⟩

/-- The open box of a handle. -/
def handleCore : Set (ℝ × ℝ × ℝ) := Ioo (-1) 1 ×ˢ Ioo (-2) 2 ×ˢ Ioo (-4) 4

/-- The closed box of a handle. -/
def handleBox : Set (ℝ × ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-2) 2 ×ˢ Icc (-4) 4

theorem handleCore_subset : handleCore ⊆ handleBox :=
  prod_mono Ioo_subset_Icc_self (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

theorem holeDist_le_mem_core {x u : ℝ} (h : holeDist x (u ^ 2) ≤ 3 / 8) :
    (x, u, (0 : ℝ)) ∈ handleCore := by
  obtain ⟨hx, hu⟩ := abs_lt_of_holeDist_le h
  rw [abs_lt] at hx hu
  exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hu.1], by linarith [hu.2]⟩,
    by norm_num, by norm_num⟩

theorem uncap_mem_core {x u : ℝ} (h : holeDist x (u ^ 2) ≤ 3 / 8)
    (h' : 1 / 4 ≤ holeDist x (u ^ 2)) : uncap (x, u) ∈ handleCore := by
  obtain ⟨hx, hu⟩ := abs_lt_of_holeDist_le h
  obtain ⟨h0, h1⟩ : 0 ≤ weight (holeDist x (u ^ 2)) ∧ weight (holeDist x (u ^ 2)) ≤ 1 :=
    ⟨weight_rim ▸ monotone_weight h', weight_le_one _⟩
  have hy : u ^ 2 < 4 := by nlinarith [sq_abs u, abs_nonneg u]
  have hs : √(weight (holeDist x (u ^ 2))) ≤ 1 := Real.sqrt_le_one.2 h1
  rw [abs_lt] at hx hu
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [uncap] <;> nlinarith [Real.sqrt_nonneg (weight (holeDist x (u ^ 2))), sq_nonneg u]

/-- A closed oval over the hole, on the side of the sign `σ`. -/
def oval (σ : ℝ) : Set (ℝ × ℝ) := {q | holeDist q.1 (q.2 ^ 2) ≤ 1 / 4 ∧ 0 < σ * q.2}

/-- The ovals are all that is left out. -/
theorem lt_holeDist_iff {q : ℝ × ℝ} :
    1 / 4 < holeDist q.1 (q.2 ^ 2) ↔ q ∉ oval 1 ∧ q ∉ oval (-1) := by
  simp only [oval, mem_ofPred_eq, not_and, not_lt, one_mul, neg_one_mul]
  refine ⟨fun h => ⟨fun h' => absurd h' (not_le.2 h), fun h' => absurd h' (not_le.2 h)⟩,
    fun ⟨h1, h2⟩ => ?_⟩
  by_contra! h
  have hq : q.2 = 0 := le_antisymm (h1 h) (neg_nonpos.1 (h2 h))
  simp only [hq, holeDist] at h
  nlinarith [sq_nonneg q.1]

theorem oval_eq_image {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    oval σ = (fun z : ℂ => ((rimDisc z).1, σ * √((rimDisc z).2.2))) '' Metric.closedBall 0 1 := by
  have hs : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  ext ⟨x, u⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨2 * x, 2 * (u ^ 2 - 1)⟩, ?_, Prod.ext (by simp [rimDisc]) ?_⟩
    · rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
        Complex.normSq_mk]
      simp only [holeDist] at h1
      linarith
    · show σ * √(1 + 2 * (u ^ 2 - 1) / 2) = u
      rw [show 1 + 2 * (u ^ 2 - 1) / 2 = (σ * u) ^ 2 by rw [mul_pow, hs]; ring,
        Real.sqrt_sq h2.le, ← mul_assoc, ← sq, hs, one_mul]
  · rintro ⟨z, hz, e⟩
    rw [mem_closedBall_zero_iff] at hz
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have hy : 1 / 2 ≤ (rimDisc z).2.2 := by
      have := (abs_le.1 ((Complex.abs_im_le_norm z).trans hz)).1
      simp only [rimDisc]
      linarith
    refine ⟨?_, by rw [← mul_assoc, ← sq, hs, one_mul]; exact Real.sqrt_pos.2 (by linarith)⟩
    rw [mul_pow, hs, one_mul, Real.sq_sqrt (by linarith), holeDist_rimDisc]
    nlinarith [norm_nonneg z]

theorem isPreconnected_oval {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : IsPreconnected (oval σ) := by
  rw [oval_eq_image hσ]
  exact (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ (by unfold rimDisc; fun_prop)

/-- An oval reaches the plane outside it. -/
theorem mem_oval_inter_closure {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ((0, σ * √(1 / 2)) : ℝ × ℝ) ∈
      oval σ ∩ closure {q | 1 / 4 < holeDist q.1 (q.2 ^ 2)} := by
  have hs : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [mul_pow, hs, Real.sq_sqrt (by norm_num)]
    norm_num [holeDist]
  · rw [← mul_assoc, ← sq, hs, one_mul]
    positivity
  · refine map_mem_closure (f := fun r : ℝ => ((0, σ * √r) : ℝ × ℝ)) (by fun_prop)
      (s := Ioo 0 (1 / 2)) (by rw [closure_Ioo (by norm_num)]; norm_num) fun r hr => ?_
    show 1 / 4 < holeDist 0 ((σ * √r) ^ 2)
    rw [mul_pow, hs, Real.sq_sqrt hr.1.le, one_mul, holeDist]
    nlinarith [hr.2]

/-- The meridian and the rim have one point in common. -/
theorem meridianDisc_eq_rimDisc_iff {z z' : ℂ} (hz : ‖z‖ = 1) (hz' : ‖z'‖ = 1) :
    meridianDisc z = rimDisc z' ↔ z = 1 ∧ z' = -Complex.I := by
  constructor
  · intro e
    simp only [meridianDisc, rimDisc, Prod.mk.injEq, neg_eq_zero] at e
    obtain ⟨h1, h2, h3⟩ := e
    have hre' : z'.re = 0 := by linarith
    have him : z.im = 0 := by
      simpa [(Real.sqrt_pos.2 (meridianFactor_pos _)).ne'] using h2
    rw [h2] at h3
    have n1 : z.re * z.re = 1 := by
      simpa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him, hz] using
        (Complex.sq_norm z).symm
    have n2 : z'.im * z'.im = 1 := by
      simpa [Complex.normSq_apply, hre', hz'] using (Complex.sq_norm z').symm
    rcases mul_self_eq_one_iff.1 n1 with a | a <;> rcases mul_self_eq_one_iff.1 n2 with b | b <;>
      first
        | (rw [a, b] at h3; norm_num at h3; done)
        | exact ⟨Complex.ext (by simp [a]) (by simp [him]),
            Complex.ext (by simp [hre']) (by simp [b])⟩
  · rintro ⟨rfl, rfl⟩
    norm_num [meridianDisc, rimDisc]

/-- At the rim the meridian crosses the plane of the hole. -/
theorem deriv_meridian_zero :
    (deriv (fun t => meridianDisc (RegularFunction.unitLoop t)) 0).2.1 ≠ 0 := by
  have hk : ContDiff ℝ ∞ fun t : ℝ => √(meridianFactor ((1 + Real.cos (2 * π * t)) / 4)) :=
    (contDiff_meridianFactor.comp (by fun_prop)).sqrt fun t => (meridianFactor_pos _).ne'
  have hs : HasDerivAt (fun t => Real.sin (2 * π * t)) (2 * π) 0 :=
    ((Real.hasDerivAt_sin _).comp 0
      (((hasDerivAt_id' (0 : ℝ)).const_mul (2 * π)).congr_deriv (mul_one _))).congr_deriv
      (by simp)
  have hf := (((hs.fun_mul (hk.differentiable (by simp) 0).hasDerivAt)).div_const 4).fun_neg
  have hw := (hasDerivAt_components ((contDiff_meridianDisc.comp
    RegularFunction.contDiff_unitLoop).differentiable (by simp) 0).hasDerivAt).2.1
  have e : (fun t => (meridianDisc (RegularFunction.unitLoop t)).2.1) =
      fun t => -(Real.sin (2 * π * t) *
        √(meridianFactor ((1 + Real.cos (2 * π * t)) / 4)) / 4) :=
    funext fun t => by simp [meridianDisc, unitLoop_re, unitLoop_im]
  rw [Function.comp_def, e] at hw
  rw [hw.unique hf]
  simp [Real.pi_ne_zero, (Real.sqrt_pos.2 (meridianFactor_pos _)).ne']

end Canon.SurgeryDiagram
