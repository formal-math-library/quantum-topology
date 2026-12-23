import Canon.Lemmas.Analysis.Hadamard
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Connected.LocallyConnected

/-!
# The contraction of a family of paths to straight lines

A family of paths is given on an open set of times and parameters whose sets of times are
intervals about `0`.  The mean of its velocity over the times between `0` and the given one is
smooth on the same set, so the path rescaled about its point at time `0` is smooth in the scale
down to the scale `0`, where it is straight.

## Main definitions

* `TangleGeneral.meanVelocity`: the mean velocity from time `0`.
* `TangleGeneral.contraction`: the path rescaled about its point at time `0`.

## Main results

* `TangleGeneral.contDiffOn_meanVelocity`, `TangleGeneral.smul_meanVelocity`.
* `TangleGeneral.contDiffOn_contraction`, `TangleGeneral.hasDerivAt_contraction`,
  `TangleGeneral.norm_contraction_sub_le`.
-/

open Filter Metric Set MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral

variable {W F : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A fraction of a point of an interval about `0` lies in it. -/
theorem mul_mem_of_ordConnected {D : Set ℝ} (hD : D.OrdConnected) (h₀ : (0 : ℝ) ∈ D) {v : ℝ}
    (hv : v ∈ D) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : a * v ∈ D := by
  refine hD.uIcc_subset h₀ hv ?_
  rcases le_total 0 v with h | h
  · exact mem_uIcc.2 (Or.inl ⟨mul_nonneg ha.1 h, mul_le_of_le_one_left h ha.2⟩)
  · exact mem_uIcc.2 (Or.inr ⟨by nlinarith [ha.2], mul_nonpos_of_nonneg_of_nonpos ha.1 h⟩)

/-- The mean velocity of a family of paths from time `0` to the given time. -/
def meanVelocity (f : ℝ × W → F) (q : ℝ × W) : F :=
  ∫ a in (0 : ℝ)..1, fderiv ℝ f (a * q.1, q.2) (1, 0)

/-- The path rescaled about its point at time `0`: the time is shrunk by the scale `t` and the
increment stretched by `c / t`. -/
def contraction (f : ℝ × W → F) (c t : ℝ) (q : ℝ × W) : F :=
  f (0, q.2) + (c * q.1) • meanVelocity f (t * q.1, q.2)

variable {f : ℝ × W → F} {U : Set (ℝ × W)}

/-- At time `0` the mean velocity is the velocity. -/
theorem meanVelocity_zero [CompleteSpace F] (s : W) :
    meanVelocity f (0, s) = fderiv ℝ f (0, s) (1, 0) := by
  simp [meanVelocity]

variable (hU : IsOpen U) (hstar : ∀ q ∈ U, ∀ a ∈ Icc (0 : ℝ) 1, (a * q.1, q.2) ∈ U)
  (hf : ContDiffOn ℝ ∞ f U)
include hU hstar hf

/-- The mean velocity of a smooth family is smooth on the same times and parameters. -/
theorem contDiffOn_meanVelocity [CompleteSpace F] : ContDiffOn ℝ ∞ (meanVelocity f) U := by
  intro q hq
  have hseg : uIcc (0 : ℝ) q.1 ×ˢ {q.2} ⊆ U := by
    rintro ⟨v, s⟩ ⟨hv, rfl : s = q.2⟩
    rcases eq_or_ne q.1 0 with h | h
    · rw [h, uIcc_self, mem_singleton_iff] at hv
      have hv' : q.1 = v := h.trans hv.symm
      rwa [← hv']
    · have ha : v / q.1 ∈ Icc (0 : ℝ) 1 := by
        rcases lt_or_gt_of_ne h with h' | h'
        · rw [uIcc_of_ge h'.le] at hv
          exact ⟨div_nonneg_of_nonpos hv.2 h'.le, (div_le_one_of_neg h').2 hv.1⟩
        · rw [uIcc_of_le h'.le] at hv
          exact ⟨div_nonneg hv.1 h'.le, (div_le_one h').2 hv.2⟩
      simpa [div_mul_cancel₀ v h] using hstar q hq _ ha
  obtain ⟨D, V, hD, hV, hDs, hVs, hDV⟩ :=
    generalized_tube_lemma isCompact_uIcc isCompact_singleton hU hseg
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV q.2 (hVs rfl)
  set J := connectedComponentIn D 0 with hJ
  have h0 : (0 : ℝ) ∈ J := mem_connectedComponentIn (hDs left_mem_uIcc)
  have hqJ : q.1 ∈ J := isPreconnected_uIcc.subset_connectedComponentIn left_mem_uIcc hDs
    right_mem_uIcc
  have hJo : IsOpen J := hD.connectedComponentIn
  have hJc : J.OrdConnected := isPreconnected_connectedComponentIn.ordConnected
  set K := J ×ˢ ball q.2 r with hK
  have hKo : IsOpen K := hJo.prod isOpen_ball
  have hKc : Convex ℝ K := hJc.convex.prod (convex_ball _ _)
  have hKU : ∀ p ∈ K, ∀ a ∈ Icc (0 : ℝ) 1, (a * p.1, p.2) ∈ U := fun p hp a ha =>
    hDV ⟨connectedComponentIn_subset D 0 (mul_mem_of_ordConnected hJc h0 hp.1 ha), hball hp.2⟩
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU le_rfl
  have hψ : ContDiffOn ℝ ∞
      (Function.uncurry fun (p : ℝ × W) (a : ℝ) => fderiv ℝ f (a * p.1, p.2) (1, 0))
      (K ×ˢ Icc (0 : ℝ) 1) := by
    refine ((hd.comp (f := fun z : (ℝ × W) × ℝ => (z.2 * z.1.1, z.1.2))
      ?_ fun z hz => hKU z.1 hz.1 z.2 hz.2).clm_apply contDiffOn_const)
    exact ((contDiff_snd.mul contDiff_fst.fst).prodMk contDiff_fst.snd).contDiffOn
  have hint := contDiffOn_intervalIntegral_of_convex hKc hKo.uniqueDiffOn hψ
  exact (hint.contDiffAt (hKo.mem_nhds ⟨hqJ, mem_ball_self hr⟩)).contDiffWithinAt

/-- The increment from time `0` is the time times the mean velocity. -/
theorem smul_meanVelocity [CompleteSpace F] {q : ℝ × W} (hq : q ∈ U) :
    q.1 • meanVelocity f q = f q - f (0, q.2) := by
  have hd : ∀ a ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun a => f (a * q.1, q.2)) (q.1 • fderiv ℝ f (a * q.1, q.2) (1, 0)) a := by
    intro a ha
    rw [uIcc_of_le zero_le_one] at ha
    have hl : HasDerivAt (fun a => (a * q.1, q.2)) (q.1, (0 : W)) a := by
      simpa using ((hasDerivAt_id a).mul_const q.1).prodMk (hasDerivAt_const a q.2)
    have h := ((hf.differentiableOn (by simp) _ (hstar q hq a ha)).differentiableAt
      (hU.mem_nhds (hstar q hq a ha))).hasFDerivAt.comp_hasDerivAt a hl
    rwa [show (q.1, (0 : W)) = q.1 • ((1 : ℝ), (0 : W)) by simp, map_smul] at h
  have hc : ContinuousOn (fun a => q.1 • fderiv ℝ f (a * q.1, q.2) (1, 0)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    have hd : ContinuousOn (fderiv ℝ f) U :=
      (hf.fderiv_of_isOpen (m := ∞) hU le_rfl).continuousOn
    exact ((hd.comp (Continuous.continuousOn (by fun_prop))
      fun a ha => hstar q hq a ha).clm_apply continuousOn_const).const_smul _
  rw [meanVelocity, ← intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp

omit hU hstar hf in
/-- At scale `0` the path is straight. -/
theorem contraction_zero [CompleteSpace F] (c : ℝ) (q : ℝ × W) :
    contraction f c 0 q = f (0, q.2) + (c * q.1) • fderiv ℝ f (0, q.2) (1, 0) := by
  rw [contraction, zero_mul, meanVelocity_zero]

/-- At a scale other than `0` the path is the given one at the shrunk time, stretched. -/
theorem contraction_eq [CompleteSpace F] {t : ℝ} (ht : t ≠ 0) (c : ℝ) {q : ℝ × W}
    (hq : (t * q.1, q.2) ∈ U) :
    contraction f c t q = f (0, q.2) + (c / t) • (f (t * q.1, q.2) - f (0, q.2)) := by
  rw [contraction, ← smul_meanVelocity hU hstar hf hq, smul_smul]
  congr 2
  field_simp

/-- The rescaled path is smooth jointly in the stretch, the scale, the time and the parameter,
also at scale `0`. -/
theorem contDiffOn_contraction [CompleteSpace F] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c t : E → ℝ} {r : E → ℝ × W} {O : Set E} (hc : ContDiffOn ℝ ∞ c O)
    (ht : ContDiffOn ℝ ∞ t O) (hr : ContDiffOn ℝ ∞ r O)
    (hmem : ∀ x ∈ O, (t x * (r x).1, (r x).2) ∈ U) :
    ContDiffOn ℝ ∞ (fun x => contraction f (c x) (t x) (r x)) O := by
  refine (hf.comp (contDiffOn_const.prodMk hr.snd) fun x hx => ?_).add ((hc.mul hr.fst).smul
    ((contDiffOn_meanVelocity hU hstar hf).comp ((ht.mul hr.fst).prodMk hr.snd) hmem))
  simpa using hstar _ (hmem x hx) 0 (left_mem_Icc.2 zero_le_one)

/-- The velocity of the rescaled path is the stretched velocity at the shrunk time. -/
theorem hasDerivAt_contraction [CompleteSpace F] (c t v : ℝ) {s : W} (hv : (t * v, s) ∈ U) :
    HasDerivAt (fun v => contraction f c t (v, s)) (c • fderiv ℝ f (t * v, s) (1, 0)) v := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [contraction_zero, zero_mul]
    simpa using ((((hasDerivAt_id v).const_mul c).smul_const _).const_add (f (0, s)))
  · have hl : HasDerivAt (fun v => (t * v, s)) (t, (0 : W)) v := by
      simpa using ((hasDerivAt_id v).const_mul t).prodMk (hasDerivAt_const v s)
    have h := ((((hf.differentiableOn (by simp) _ hv).differentiableAt
      (hU.mem_nhds hv)).hasFDerivAt.comp_hasDerivAt v hl).sub_const (f (0, s))).const_smul
        (c / t) |>.const_add (f (0, s))
    rw [show (t, (0 : W)) = t • ((1 : ℝ), (0 : W)) by simp, map_smul, smul_smul,
      div_mul_cancel₀ c ht] at h
    have hev : ∀ᶠ v' in 𝓝 v, (t * v', s) ∈ U :=
      hl.continuousAt.preimage_mem_nhds (hU.mem_nhds hv)
    exact h.congr_of_eventuallyEq (hev.mono fun v' h' => contraction_eq hU hstar hf ht c h')

omit hU hstar hf in
/-- A bound on the velocity bounds the distance from the point at time `0`. -/
theorem norm_contraction_sub_le (c t : ℝ) {q : ℝ × W} {C : ℝ}
    (hC : ∀ a ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ f (a * (t * q.1), q.2) (1, 0)‖ ≤ C) :
    ‖contraction f c t q - f (0, q.2)‖ ≤ |c| * |q.1| * C := by
  rw [contraction, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa [meanVelocity] using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
    (b := 1) (f := fun a => fderiv ℝ f (a * (t * q.1), q.2) (1, 0)) (C := C) fun a ha => by
      rw [uIoc_of_le zero_le_one] at ha
      exact hC a (Ioc_subset_Icc_self ha)

end TangleGeneral
