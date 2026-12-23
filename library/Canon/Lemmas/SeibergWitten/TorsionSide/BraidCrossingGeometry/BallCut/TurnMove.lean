/-
A compactly supported motion of the turns of a smoothing.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BraidSmoothing
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Moving the turns of a smoothing

In the coordinates `(u, u * re z, im z)` the turns of a smoothing and the curves
`± (U v, v / U v)` are graphs over the same line, so they are carried onto each other by shifts of
`u` which fix these coordinates otherwise.  Repeating a small shift makes a diffeomorphism which is
the identity outside a compact part of the window.

## Main results

* `SeibergWitten.TorsionSide.BallCut.exists_turnMove`: the motion.
-/

open Set Filter Function Kirby.CrossingCircle
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

/-- The coordinates `(u, u * re z, im z)`. -/
private def shearCoord (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, ((p.1 * p.2.re : ℝ) : ℂ) + (p.2.im : ℂ) * Complex.I)

private theorem contDiff_shearCoord : ContDiff ℝ ∞ shearCoord :=
  contDiff_fst.prodMk ((Complex.ofRealCLM.contDiff.comp
    (contDiff_fst.mul (Complex.reCLM.contDiff.comp contDiff_snd))).add
      ((Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp contDiff_snd)).mul
        contDiff_const))

private theorem eq_of_shearCoord_eq {p q : ℝ × ℂ} (h : shearCoord p = shearCoord q)
    (hp : p.1 ≠ 0) : p = q := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [shearCoord] at h1 h2
  have hre := congrArg Complex.re h2
  have him := congrArg Complex.im h2
  simp at hre him
  refine Prod.ext h1 (Complex.ext ?_ him)
  rw [← h1] at hre
  exact mul_left_cancel₀ hp hre

private theorem fderiv_shearCoord_injective {p : ℝ × ℂ} (hp : p.1 ≠ 0) :
    Injective (fderiv ℝ shearCoord p) := by
  have hd : HasFDerivAt shearCoord ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (Complex.ofRealCLM.comp (p.1 • Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ) +
        p.2.re • ContinuousLinearMap.fst ℝ ℝ ℂ) +
        Complex.I • Complex.ofRealCLM.comp
          (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))) p :=
    (hasFDerivAt_fst).prodMk ((Complex.ofRealCLM.hasFDerivAt.comp p
      (hasFDerivAt_fst.mul (Complex.reCLM.hasFDerivAt.comp p hasFDerivAt_snd))).add
        ((Complex.ofRealCLM.hasFDerivAt.comp p
          (Complex.imCLM.hasFDerivAt.comp p hasFDerivAt_snd)).mul_const Complex.I))
  rw [hd.fderiv, injective_iff_map_eq_zero]
  rintro ⟨h, k⟩ e
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  simp at e1 e2
  subst e1
  have hre := congrArg Complex.re e2
  have him := congrArg Complex.im e2
  simp [hp] at hre him
  exact Prod.ext rfl (Complex.ext hre him)

/-- A shift of `u` in the coordinates. -/
private def step (δ : ℝ × ℂ → ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1 + δ (shearCoord p),
    p.2 - ((p.2.re * (δ (shearCoord p) / (p.1 + δ (shearCoord p))) : ℝ) : ℂ))

private theorem step_of_eq_zero {δ : ℝ × ℂ → ℝ} {p : ℝ × ℂ} (hp : δ (shearCoord p) = 0) :
    step δ p = p := by
  simp [step, hp]

/-- A shift which is small, smooth, and absent near `u = 0` and for large `|u|`. -/
private structure IsShift (δ : ℝ × ℂ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ δ
  near : ∀ q : ℝ × ℂ, |q.1| ≤ 2 / 5 → δ q = 0
  far : ∀ q : ℝ × ℂ, 2 ≤ |q.1| → δ q = 0
  slope : ∀ q, |fderiv ℝ δ q ((1, 0) : ℝ × ℂ)| < 1

namespace IsShift

variable {δ : ℝ × ℂ → ℝ} (h : IsShift δ)
include h

private theorem strictMono (w : ℂ) : StrictMono fun u : ℝ => u + δ (u, w) := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => u + δ (u, w))
      (1 + fderiv ℝ δ (u, w) ((1, 0) : ℝ × ℂ)) u := fun u =>
    (hasDerivAt_id u).add ((h.contDiff.differentiable (by simp) (u, w)).hasFDerivAt.comp_hasDerivAt
      u ((hasDerivAt_id u).prodMk (hasDerivAt_const u w)))
  exact strictMono_of_deriv_pos fun u => by
    rw [(hd u).deriv]
    linarith [(abs_lt.1 (h.slope (u, w))).1]

private theorem add_ne_zero {u : ℝ} (hu : u ≠ 0) (w : ℂ) : u + δ (u, w) ≠ 0 := fun e =>
  hu ((h.strictMono w).injective
    (show u + δ (u, w) = 0 + δ (0, w) by rw [e, h.near (0, w) (by norm_num), add_zero]))

private theorem shearCoord_step (p : ℝ × ℂ) :
    shearCoord (step δ p) = (p.1 + δ (shearCoord p), (shearCoord p).2) := by
  refine Prod.ext rfl ?_
  set d := δ (shearCoord p) with hd
  have key : (p.1 + d) * (p.2.re - p.2.re * (d / (p.1 + d))) = p.1 * p.2.re := by
    rcases eq_or_ne p.1 0 with hu | hu
    · simp [hd, h.near (shearCoord p) (show |(shearCoord p).1| ≤ 2 / 5 by
        simp [shearCoord, hu]; norm_num), hu]
    · have hne : p.1 + d ≠ 0 := h.add_ne_zero hu _
      field_simp
      ring
  show (((p.1 + d) * (p.2 - ((p.2.re * (d / (p.1 + d)) : ℝ) : ℂ)).re : ℝ) : ℂ) +
      ((p.2 - ((p.2.re * (d / (p.1 + d)) : ℝ) : ℂ)).im : ℂ) * Complex.I = (shearCoord p).2
  rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, key]
  rfl

private theorem eventually_step_eq {p : ℝ × ℂ} (hp : |p.1| < 2 / 5) :
    step δ =ᶠ[𝓝 p] id :=
  ((isOpen_lt continuous_fst.abs continuous_const).eventually_mem hp).mono
    fun q (hq : |q.1| < 2 / 5) => step_of_eq_zero (h.near (shearCoord q) hq.le)

private theorem contDiff_step : ContDiff ℝ ∞ (step δ) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  rcases lt_or_ge |p.1| (2 / 5) with hp | hp
  · exact contDiffAt_id.congr_of_eventuallyEq (h.eventually_step_eq hp)
  · have hu : p.1 ≠ 0 := fun e => by rw [e] at hp; norm_num at hp
    have hs : ContDiffAt ℝ ∞ (fun q => δ (shearCoord q)) p :=
      (h.contDiff.comp contDiff_shearCoord).contDiffAt
    exact (contDiffAt_fst.add hs).prodMk (contDiffAt_snd.sub
      (Complex.ofRealCLM.contDiff.contDiffAt.comp p
        ((Complex.reCLM.contDiff.contDiffAt.comp p contDiffAt_snd).mul
          (hs.div (contDiffAt_fst.add hs) (h.add_ne_zero hu _)))))

private theorem bijective_step : Bijective (step δ) := by
  constructor
  · intro p q e
    have e' := congrArg shearCoord e
    rw [h.shearCoord_step, h.shearCoord_step] at e'
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e'
    simp only at e1 e2
    have hu : p.1 = q.1 := (h.strictMono (shearCoord p).2).injective (by
      show p.1 + δ (p.1, (shearCoord p).2) = q.1 + δ (q.1, (shearCoord p).2)
      rw [show δ (q.1, (shearCoord p).2) = δ (shearCoord q) by rw [e2]; rfl]
      exact e1)
    rcases eq_or_ne p.1 0 with h0 | h0
    · rwa [step_of_eq_zero (h.near _ (by simp [shearCoord, h0]; norm_num)),
        step_of_eq_zero (h.near _ (by simp [shearCoord, ← hu, h0]; norm_num))] at e
    · exact eq_of_shearCoord_eq (Prod.ext hu e2) h0
  · intro q
    rcases eq_or_ne q.1 0 with h0 | h0
    · exact ⟨q, step_of_eq_zero (h.near _ (by simp [shearCoord, h0]; norm_num))⟩
    set w := (shearCoord q).2
    set M := max 2 |q.1|
    have hM0 : 0 < M := lt_max_of_lt_left two_pos
    have hM : δ (-M, w) = 0 ∧ δ (M, w) = 0 :=
      ⟨h.far _ (by simp [M, abs_of_pos hM0]), h.far _ (by simp [M, abs_of_pos hM0])⟩
    have hcont : Continuous fun u : ℝ => u + δ (u, w) :=
      continuous_id.add (h.contDiff.continuous.comp (continuous_id.prodMk continuous_const))
    obtain ⟨u, -, hu⟩ := intermediate_value_Icc (show -M ≤ M by linarith) hcont.continuousOn
      (show q.1 ∈ Icc (-M + δ (-M, w)) (M + δ (M, w)) by
        rw [hM.1, hM.2, add_zero, add_zero]
        exact abs_le.1 (le_max_right 2 |q.1|))
    have hu0 : u ≠ 0 := fun e => h0 (by
      rw [← hu, e]
      show (0 : ℝ) + δ (0, w) = 0
      rw [h.near (0, w) (by norm_num), add_zero])
    refine ⟨(u, ((w.re / u : ℝ) : ℂ) + (w.im : ℂ) * Complex.I), ?_⟩
    have hw : shearCoord (u, ((w.re / u : ℝ) : ℂ) + (w.im : ℂ) * Complex.I) = (u, w) :=
      Prod.ext rfl (Complex.ext (by simp [shearCoord]; field_simp) (by simp [shearCoord]))
    refine (eq_of_shearCoord_eq ?_ h0).symm
    rw [h.shearCoord_step, hw]
    exact Prod.ext hu.symm rfl

private theorem fderiv_step_injective (p : ℝ × ℂ) : Injective (fderiv ℝ (step δ) p) := by
  rcases lt_or_ge |p.1| (2 / 5) with hp | hp
  · rw [(h.eventually_step_eq hp).fderiv_eq, fderiv_id]
    exact injective_id
  have hu : p.1 ≠ 0 := fun e => by rw [e] at hp; norm_num at hp
  have hG : HasFDerivAt (fun q : ℝ × ℂ => (q.1 + δ q, q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ + fderiv ℝ δ (shearCoord p)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℂ)) (shearCoord p) :=
    (hasFDerivAt_fst.add (h.contDiff.differentiable (by simp) _).hasFDerivAt).prodMk
      hasFDerivAt_snd
  have hS : ∀ q, HasFDerivAt shearCoord (fderiv ℝ shearCoord q) q := fun q =>
    (contDiff_shearCoord.differentiable (by simp) q).hasFDerivAt
  have hcomp := (hS (step δ p)).comp p (h.contDiff_step.differentiable (by simp) p).hasFDerivAt
  have hfun : shearCoord ∘ step δ = (fun q : ℝ × ℂ => (q.1 + δ q, q.2)) ∘ shearCoord :=
    funext fun q => h.shearCoord_step q
  rw [hfun] at hcomp
  have heq := hcomp.unique (hG.comp p (hS p))
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h0 := DFunLike.congr_fun heq x
  simp only [ContinuousLinearMap.coe_comp, comp_apply, hx, map_zero] at h0
  set y := fderiv ℝ shearCoord p x with hy
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h0.symm
  simp at e1 e2
  have hy' : y = y.1 • ((1, 0) : ℝ × ℂ) := Prod.ext (by simp) (by simp [e2])
  rw [hy', map_smul] at e1
  simp at e1
  have hy1 : y.1 * (1 + fderiv ℝ δ (shearCoord p) ((1, 0) : ℝ × ℂ)) = 0 := by linarith
  have hy0 : y = 0 := Prod.ext ((mul_eq_zero.1 hy1).resolve_right
    (by linarith [(abs_lt.1 (h.slope (shearCoord p))).1])) e2
  exact fderiv_shearCoord_injective hu (hy0.trans (map_zero _).symm)

end IsShift

/-- A smooth map with injective differentials which is the identity near `0` has positive
Jacobian. -/
private theorem det_fderiv_pos {J : ℝ × ℂ → ℝ × ℂ} (hJ : ContDiff ℝ ∞ J)
    (hinj : ∀ p, Injective (fderiv ℝ J p)) (h0 : J =ᶠ[𝓝 0] id) (p : ℝ × ℂ) :
    0 < (fderiv ℝ J p).det := by
  have hne : ∀ q, (fderiv ℝ J q).det ≠ 0 := fun q =>
    ((LinearEquiv.ofInjectiveEndo (fderiv ℝ J q).toLinearMap (hinj q)).isUnit_det').ne_zero
  have hc : Continuous fun q => (fderiv ℝ J q).det :=
    ContinuousLinearMap.continuous_det.comp (hJ.continuous_fderiv (by simp))
  have h1 : (fderiv ℝ J 0).det = 1 := by
    rw [h0.fderiv_eq, fderiv_id]
    exact LinearMap.det_id
  by_contra hp
  obtain ⟨q, hq⟩ := intermediate_value_univ p 0 hc
    (show (0 : ℝ) ∈ Icc (fderiv ℝ J p).det (fderiv ℝ J 0).det from
      ⟨not_lt.1 hp, h1.symm ▸ zero_le_one⟩)
  exact hne q hq

/-- The cut-off of the shift in `u`. -/
private def shiftCut (u : ℝ) : ℝ :=
  Real.smoothTransition (10 * u - 4) * Real.smoothTransition (17 / 2 - 5 * u)

private theorem shiftCut_eq_one {u : ℝ} (h : 1 / 2 ≤ u) (h' : u ≤ 13 / 10) : shiftCut u = 1 := by
  rw [shiftCut, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

private theorem shiftCut_eq_zero {u : ℝ} (h : u ≤ 2 / 5 ∨ 17 / 10 ≤ u) : shiftCut u = 0 := by
  rcases h with h | h <;> rw [shiftCut]
  · rw [Real.smoothTransition.zero_of_nonpos (x := 10 * u - 4) (by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := 17 / 2 - 5 * u) (by linarith), mul_zero]

private theorem contDiff_shiftCut : ContDiff ℝ ∞ shiftCut :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

/-- The whole shift. -/
private def totalShift (U : ℝ → ℝ) (q : ℝ × ℂ) : ℝ :=
  (shiftCut q.1 - shiftCut (-q.1)) * (U q.2.re - bandWidth q.2.re) *
    Real.smoothTransition (2 - 4 * q.2.im ^ 2)

private theorem of_totalShift_ne_zero {U : ℝ → ℝ} (hfar : ∀ v, 6 / 5 ≤ |v| → U v = |v|)
    {q : ℝ × ℂ} (hq : totalShift U q ≠ 0) :
    2 / 5 < |q.1| ∧ |q.1| < 17 / 10 ∧ |q.2.re| < 6 / 5 ∧ |q.2.im| < 3 / 4 := by
  rw [totalShift, mul_ne_zero_iff, mul_ne_zero_iff] at hq
  obtain ⟨⟨h1, h2⟩, h3⟩ := hq
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc <;> rw [not_lt] at hc
  · refine h1 ?_
    have := abs_le.1 hc
    rw [shiftCut_eq_zero (.inl this.2), shiftCut_eq_zero (.inl (by linarith)), sub_self]
  · refine h1 ?_
    rcases le_abs.1 hc with h | h
    · rw [shiftCut_eq_zero (.inr h), shiftCut_eq_zero (.inl (by linarith)), sub_self]
    · rw [shiftCut_eq_zero (.inl (by linarith)), shiftCut_eq_zero (.inr h), sub_self]
  · exact h2 (by rw [hfar _ hc, bandWidth_of_one_le (by linarith), sub_self])
  · exact h3 (Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs q.2.im]))

private theorem exists_isShift {U : ℝ → ℝ} (hU : ContDiff ℝ ∞ U)
    (hfar : ∀ v, 6 / 5 ≤ |v| → U v = |v|) :
    ∃ N : ℕ, 0 < N ∧ IsShift fun q => (N : ℝ)⁻¹ * totalShift U q := by
  have hs : ContDiff ℝ ∞ (totalShift U) :=
    (((contDiff_shiftCut.comp contDiff_fst).sub (contDiff_shiftCut.comp contDiff_fst.neg)).mul
      ((hU.sub contDiff_bandWidth).comp (Complex.reCLM.contDiff.comp contDiff_snd))).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul
        ((Complex.imCLM.contDiff.comp contDiff_snd).pow 2))))
  have hsupp : HasCompactSupport (totalShift U) := by
    refine HasCompactSupport.intro (K := Icc (-2 : ℝ) 2 ×ˢ Metric.closedBall (0 : ℂ) 2)
      (isCompact_Icc.prod (isCompact_closedBall _ _)) fun q hq => ?_
    by_contra hne
    obtain ⟨-, h2, h3, h4⟩ := of_totalShift_ne_zero hfar hne
    refine hq ⟨abs_le.1 (by linarith), mem_closedBall_zero_iff.2 ?_⟩
    linarith [Complex.norm_le_abs_re_add_abs_im q.2]
  obtain ⟨C, hC⟩ := ((hs.continuous_fderiv (by simp)).clm_apply
    continuous_const).bounded_above_of_compact_support (hsupp.fderiv_apply ℝ ((1, 0) : ℝ × ℂ))
  obtain ⟨N, hN⟩ := exists_nat_gt (max C 0)
  have hN0 : (0 : ℝ) < N := (le_max_right C 0).trans_lt hN
  have hzero : ∀ q : ℝ × ℂ, (|q.1| ≤ 2 / 5 ∨ 17 / 10 ≤ |q.1|) →
      (N : ℝ)⁻¹ * totalShift U q = 0 := fun q hq => by
    refine mul_eq_zero_of_right _ ?_
    by_contra hne
    obtain ⟨h1, h2, -⟩ := of_totalShift_ne_zero hfar hne
    rcases hq with hq | hq <;> linarith
  refine ⟨N, Nat.cast_pos.1 hN0, contDiff_const.mul hs, fun q hq => hzero q (.inl hq),
    fun q hq => hzero q (.inr (by linarith)), fun q => ?_⟩
  rw [fderiv_const_mul (hs.differentiable (by simp) q), smul_apply,
    smul_eq_mul, abs_mul, abs_inv, abs_of_pos hN0, inv_mul_lt_iff₀ hN0, mul_one]
  exact ((hC q).trans (le_max_left C 0)).trans_lt hN

/-- The half width lies in `[1 / 2, 13 / 10]` in the middle. -/
private theorem bandWidth_bounds {v : ℝ} (hv : |v| ≤ 6 / 5) :
    1 / 2 ≤ bandWidth v ∧ bandWidth v ≤ 13 / 10 := by
  constructor
  · rcases le_or_gt |v| (1 / 2) with h | h
    · rw [bandWidth_of_abs_le h]
      norm_num
    · linarith [abs_le_bandWidth v]
  · rcases le_or_gt |v| 1 with h | h
    · linarith [bandWidth_le_one h]
    · rw [bandWidth_of_one_le h.le]
      linarith

/-- **The turns can be moved in a compact part of the window**: a diffeomorphism with positive
Jacobian, the identity outside such a part, carries the turns to the curves `± (U v, v / U v)`. -/
theorem exists_turnMove {U : ℝ → ℝ} (hU : ContDiff ℝ ∞ U)
    (hbd : ∀ v, |v| ≤ 6 / 5 → 4 / 5 ≤ U v ∧ U v ≤ 13 / 10)
    (hfar : ∀ v, 6 / 5 ≤ |v| → U v = |v|) :
    ∃ J : ℝ × ℂ → ℝ × ℂ, Bijective J ∧ ContDiff ℝ ∞ J ∧ (∀ p, 0 < (fderiv ℝ J p).det) ∧
      (∃ K, IsCompact K ∧ K ⊆ {p | |p.1| < 19 / 10 ∧ ‖p.2‖ < 4} ∧ ∀ p ∉ K, J p = p) ∧
      ∀ s v : ℝ, (s = 1 ∨ s = -1) →
        J (s * bandWidth v, ((s * clampProfile v : ℝ) : ℂ)) =
          (s * U v, ((s * (v / U v) : ℝ) : ℂ)) := by
  obtain ⟨N, hN, h⟩ := exists_isShift hU hfar
  set δ : ℝ × ℂ → ℝ := fun q => (N : ℝ)⁻¹ * totalShift U q with hδ
  set T := step δ
  have hT : ∀ k, ContDiff ℝ ∞ T^[k] ∧ ∀ p, Injective (fderiv ℝ T^[k] p) := by
    intro k
    induction k with
    | zero => exact ⟨contDiff_id, fun p => by rw [iterate_zero, fderiv_id]; exact injective_id⟩
    | succ k ih =>
      rw [iterate_succ']
      refine ⟨h.contDiff_step.comp ih.1, fun p => ?_⟩
      rw [fderiv_comp p (h.contDiff_step.differentiable (by simp) _)
        (ih.1.differentiable (by simp) p)]
      exact (h.fderiv_step_injective _).comp (ih.2 p)
  refine ⟨T^[N], h.bijective_step.iterate N, (hT N).1,
    det_fderiv_pos (hT N).1 (hT N).2 ?_, ?_, fun s v hs => ?_⟩
  · exact ((isOpen_lt continuous_fst.abs continuous_const).eventually_mem
      (show |(0 : ℝ × ℂ).1| < 2 / 5 by norm_num)).mono fun p (hp : |p.1| < 2 / 5) =>
        iterate_fixed (step_of_eq_zero (h.near (shearCoord p) hp.le)) N
  · refine ⟨Icc (-(17 / 10)) (17 / 10) ×ˢ Metric.closedBall (0 : ℂ) (15 / 4),
      isCompact_Icc.prod (isCompact_closedBall _ _), fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨h1, h2⟩ := hp
      exact ⟨(abs_le.2 h1).trans_lt (by norm_num),
        (mem_closedBall_zero_iff.1 h2).trans_lt (by norm_num)⟩
    · refine iterate_fixed (step_of_eq_zero (mul_eq_zero_of_right _ ?_)) N
      by_contra hne
      obtain ⟨h1, h2, h3, h4⟩ := of_totalShift_ne_zero hfar hne
      simp [shearCoord, abs_mul] at h1 h2 h3 h4
      refine hp ⟨abs_le.1 h2.le, mem_closedBall_zero_iff.2 ?_⟩
      have : |p.2.re| ≤ 3 := by nlinarith [abs_nonneg p.2.re]
      linarith [Complex.norm_le_abs_re_add_abs_im p.2]
  -- along the segment between the two graphs every step is a translation
  set φ := U v - bandWidth v with hφ
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hmem : ∀ k : ℕ, (k : ℝ) ≤ N → φ ≠ 0 →
      1 / 2 ≤ bandWidth v + k / N * φ ∧ bandWidth v + k / N * φ ≤ 13 / 10 := fun k hk hne => by
    have hv : |v| ≤ 6 / 5 := by
      by_contra hc
      exact hne (by rw [hφ, hfar v (not_le.1 hc).le,
        bandWidth_of_one_le (by linarith [not_le.1 hc]), sub_self])
    obtain ⟨b1, b2⟩ := bandWidth_bounds hv
    obtain ⟨u1, u2⟩ := hbd v hv
    have t0 : 0 ≤ (k : ℝ) / N := by positivity
    have t1 : (k : ℝ) / N ≤ 1 := (div_le_one hN').2 hk
    constructor <;> nlinarith
  have hiter : ∀ k : ℕ, (k : ℝ) ≤ N →
      T^[k] (s * bandWidth v, ((s * clampProfile v : ℝ) : ℂ)) =
        (s * (bandWidth v + k / N * φ), ((s * (v / (bandWidth v + k / N * φ)) : ℝ) : ℂ)) := by
    intro k hk
    induction k with
    | zero => simp [clampProfile_eq_div]
    | succ k ih =>
      rw [Nat.cast_succ] at hk ⊢
      rw [iterate_succ_apply', ih (by linarith)]
      have hsucc : bandWidth v + ((k : ℝ) + 1) / N * φ =
          bandWidth v + k / N * φ + (N : ℝ)⁻¹ * φ := by ring
      rw [hsucc]
      set u := bandWidth v + k / N * φ with hu
      have hu0 : u ≠ 0 ∧ u + (N : ℝ)⁻¹ * φ ≠ 0 := by
        rcases eq_or_ne φ 0 with h0 | h0
        · simp [hu, h0, (bandWidth_pos v).ne']
        · have := (hmem (k + 1) (by push_cast; linarith) h0).1
          push_cast at this
          constructor <;> linarith [(hmem k (by linarith) h0).1]
      have hcoord : shearCoord (s * u, ((s * (v / u) : ℝ) : ℂ)) = (s * u, (v : ℂ)) := by
        refine Prod.ext rfl (Complex.ext ?_ (by simp [shearCoord]))
        have := hu0.1
        rcases hs with rfl | rfl <;> simp [shearCoord] <;> field_simp
      have hshift : δ (s * u, (v : ℂ)) = s * ((N : ℝ)⁻¹ * φ) := by
        rcases eq_or_ne φ 0 with h0 | h0
        · simp only [hδ, totalShift, Complex.ofReal_re, ← hφ, h0]
          ring
        obtain ⟨l1, l2⟩ := hmem k (by linarith) h0
        have hη : Real.smoothTransition (2 - 4 * (0 : ℝ) ^ 2) = 1 :=
          Real.smoothTransition.one_of_one_le (by norm_num)
        have hcut : shiftCut u = 1 := shiftCut_eq_one l1 l2
        have hneg : shiftCut (-u) = 0 := shiftCut_eq_zero (.inl (by linarith))
        simp only [hδ, totalShift, Complex.ofReal_re, Complex.ofReal_im, ← hφ, hη]
        rcases hs with rfl | rfl <;> simp [hcut, hneg]
      show step δ _ = _
      simp only [step, hcoord, hshift]
      obtain ⟨hu1, hu2⟩ := hu0
      have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      have key : s * (v / u) -
          s * (v / u) * (s * ((N : ℝ)⁻¹ * φ) / (s * u + s * ((N : ℝ)⁻¹ * φ))) =
            s * (v / (u + (N : ℝ)⁻¹ * φ)) := by
        rw [← mul_add, mul_div_mul_left _ _ hs0,
          show (N : ℝ)⁻¹ * φ / (u + (N : ℝ)⁻¹ * φ) = 1 - u / (u + (N : ℝ)⁻¹ * φ) by
            rw [eq_sub_iff_add_eq, ← add_div, add_comm ((N : ℝ)⁻¹ * φ) u, div_self hu2],
          mul_sub, mul_one, sub_sub_cancel, mul_assoc, div_mul_div_cancel₀ hu1]
      refine Prod.ext (by ring) ?_
      simp only [Complex.ofReal_re]
      rw [← Complex.ofReal_sub, key]
  have h1 : bandWidth v + (N : ℝ) / N * φ = U v := by
    rw [div_self hN'.ne', hφ]; ring
  rw [hiter N le_rfl, h1]

end SeibergWitten.TorsionSide.BallCut

end
