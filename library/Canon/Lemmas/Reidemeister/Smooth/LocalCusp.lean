/-
Local analysis of a nondegenerate cusp in a smooth family of plane curves.
-/
import Canon.Lemmas.Reidemeister.PlaneLines
import Canon.Lemmas.Reidemeister.Smooth.DividedDifference
import Canon.Lemmas.Reidemeister.Smooth.FoldLemma
import Canon.Lemmas.Reidemeister.Smooth.PlaneDet

/-!
# Local form of a nondegenerate cusp

For the smooth proof of the hard direction of Reidemeister's theorem, the plane projections of an
isotopy are put in general position with respect to the time parameter; the projection then fails
to be a regular diagram at finitely many times only, in one of three ways.  This file treats the
first one, a zero of the velocity of one arc: pure calculus, no knots.

A double point of the curve `c u` at the parameters `m - h` and `m + h` is a zero of the central
mean `Reidemeister.Smooth.centralMean (c u) m h` of the velocity of `c u` over `[m - h, m + h]`,
which is a smooth function of `(u, m, h)` up to and including `h = 0`, where it is the velocity.
At a cusp this function has a fold in the sense of `Reidemeister.Smooth.exists_fold`: its
derivative in `h` vanishes for `h = 0`, and the two nondegeneracy conditions of the fold are the
two conditions on the cusp.  The two zeros on the good side of the critical time have half
lengths of opposite signs, so they are one double point, and at a zero the determinant of the two
velocities is `2 * h ^ 2` times the singularity determinant of the fold, which gives the
transversality of the double point together with its sign.

## Main results

* `Reidemeister.Smooth.fderiv_foldDet_centralMean`: the derivative of the singularity determinant
  of the central mean in the half length, at half length zero.
* `Reidemeister.Smooth.planeDet_deriv_eq_of_centralMean_eq_zero`: the determinant of the
  velocities at a double point.
* `Reidemeister.Smooth.exists_local_cusp_signed`: the local form of a nondegenerate cusp, with
  the side on which the double point appears and the sign of its determinant.
* `Reidemeister.Smooth.exists_local_cusp`: the local form of a nondegenerate cusp.
-/

open scoped Topology ContDiff
open Set Filter
open Diagram (planeDet)

namespace Reidemeister.Smooth

section Lines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of a differentiable map of three real variables along the first axis. -/
theorem hasDerivAt_comp_fst {F : ℝ × ℝ × ℝ → E} (hF : Differentiable ℝ F) (u m h : ℝ) :
    HasDerivAt (fun v => F (v, m, h)) (fderiv ℝ F (u, m, h) (1, 0, 0)) u := by
  have h1 : HasDerivAt (fun v : ℝ => (v, m, h)) ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u (m, h))
  exact (hF _).hasFDerivAt.comp_hasDerivAt u h1

/-- The derivative of a differentiable map of three real variables along the second axis. -/
theorem hasDerivAt_comp_mid {F : ℝ × ℝ × ℝ → E} (hF : Differentiable ℝ F) (u m h : ℝ) :
    HasDerivAt (fun v => F (u, v, h)) (fderiv ℝ F (u, m, h) (0, 1, 0)) m := by
  have h1 : HasDerivAt (fun v : ℝ => (u, v, h)) ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) m :=
    (hasDerivAt_const m u).prodMk ((hasDerivAt_id m).prodMk (hasDerivAt_const m h))
  exact (hF _).hasFDerivAt.comp_hasDerivAt m h1

/-- The derivative of a differentiable map of three real variables along the third axis. -/
theorem hasDerivAt_comp_last {F : ℝ × ℝ × ℝ → E} (hF : Differentiable ℝ F) (u m h : ℝ) :
    HasDerivAt (fun v => F (u, m, v)) (fderiv ℝ F (u, m, h) (0, 0, 1)) h := by
  have h1 : HasDerivAt (fun v : ℝ => (u, m, v)) ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) h :=
    (hasDerivAt_const h u).prodMk ((hasDerivAt_const h m).prodMk (hasDerivAt_id h))
  exact (hF _).hasFDerivAt.comp_hasDerivAt h h1

end Lines

variable {c : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}

/-- The partial derivative in the time of the central mean of the velocity, on intervals of
length zero. -/
theorem fderiv_centralMean_fst (hc : ContDiff ℝ ∞ (Function.uncurry c)) (u m : ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ × ℝ => centralMean (c q.1) q.2.1 q.2.2) (u, m, 0) (1, 0, 0) =
      deriv (fun v => deriv (c v) m) u := by
  have h := hasDerivAt_comp_fst ((contDiff_centralMean hc).differentiable (by simp)) u m 0
  simp only [centralMean_zero] at h
  exact h.deriv.symm

/-- The partial derivative in the midpoint of the central mean of the velocity. -/
theorem fderiv_centralMean_mid (hc : ContDiff ℝ ∞ (Function.uncurry c)) (u m h : ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ × ℝ => centralMean (c q.1) q.2.1 q.2.2) (u, m, h) (0, 1, 0) =
      centralMean (deriv (c u)) m h :=
  (hasDerivAt_comp_mid ((contDiff_centralMean hc).differentiable (by simp)) u m h).unique
    (hasDerivAt_centralMean_left (contDiff_family_apply hc u) m h)

/-- The partial derivative in the half length of the central mean of the velocity. -/
theorem fderiv_centralMean_last (hc : ContDiff ℝ ∞ (Function.uncurry c)) (u m h : ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ × ℝ => centralMean (c q.1) q.2.1 q.2.2) (u, m, h) (0, 0, 1) =
      h • centralThird (c u) m h :=
  (hasDerivAt_comp_last ((contDiff_centralMean hc).differentiable (by simp)) u m h).unique
    (hasDerivAt_centralMean (contDiff_family_apply hc u) m h)

/-- The singularity determinant of the central mean of the velocity. -/
theorem foldDet_centralMean (hc : ContDiff ℝ ∞ (Function.uncurry c)) (u m h : ℝ) :
    foldDet planeDetL (fun q : ℝ × ℝ × ℝ => centralMean (c q.1) q.2.1 q.2.2) (u, m, h) =
      h * planeDet (centralThird (c u) m h) (centralMean (deriv (c u)) m h) := by
  rw [foldDet, fderiv_centralMean_last hc, fderiv_centralMean_mid hc, planeDetL_apply,
    planeDet_smul_left]

/-- On intervals of length zero, the derivative in the half length of the singularity determinant
of the central mean of the velocity is a third of the determinant of the third and second
derivatives of the curve. -/
theorem fderiv_foldDet_centralMean (hc : ContDiff ℝ ∞ (Function.uncurry c)) (u m : ℝ) :
    fderiv ℝ (foldDet planeDetL fun q : ℝ × ℝ × ℝ => centralMean (c q.1) q.2.1 q.2.2) (u, m, 0)
      (0, 0, 1) = 1 / 3 * planeDet (iteratedDeriv 3 (c u) m) (iteratedDeriv 2 (c u) m) := by
  have hK : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => centralMean (c q.1) q.2.1 q.2.2 :=
    contDiff_centralMean hc
  have hfd : Differentiable ℝ
      (foldDet planeDetL fun q : ℝ × ℝ × ℝ => centralMean (c q.1) q.2.1 q.2.2) :=
    (contDiff_foldDet planeDetL (hK.of_le (WithTop.coe_le_coe.2 le_top))).differentiable (by simp)
  -- the singularity determinant is the half length times a differentiable function
  have hψ : Differentiable ℝ fun q : ℝ × ℝ × ℝ =>
      planeDetL (centralThird (c q.1) q.2.1 q.2.2) (centralMean (deriv (c q.1)) q.2.1 q.2.2) :=
    (contDiff_areaForm (n := 1) planeDetL ((contDiff_centralThird hc).of_le
      (WithTop.coe_le_coe.2 le_top)) ((contDiff_centralMean (c := fun u => deriv (c u))
      (contDiff_deriv_snd hc)).of_le (WithTop.coe_le_coe.2 le_top))).differentiable (by simp)
  have h1 := hasDerivAt_comp_last hfd u m 0
  have h2 := (hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_comp_last hψ u m 0)
  have h3 : (fun v => foldDet planeDetL
      (fun q : ℝ × ℝ × ℝ => centralMean (c q.1) q.2.1 q.2.2) (u, m, v)) =
      (fun v : ℝ => v) * fun v => planeDetL (centralThird (c u) m v)
        (centralMean (deriv (c u)) m v) := by
    funext v
    rw [foldDet_centralMean hc, Pi.mul_apply, planeDetL_apply]
  rw [h3] at h1
  rw [h1.unique h2]
  have hi2 : iteratedDeriv 2 (c u) m = deriv (deriv (c u)) m := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hi3 : iteratedDeriv 3 (c u) m = deriv (deriv (deriv (c u))) m := by
    rw [iteratedDeriv_succ]
    congr 1
    funext x
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  simp only [id, one_mul, zero_mul, add_zero, planeDetL_apply, centralThird_zero,
    centralMean_zero, planeDet_smul_left, hi2, hi3]

/-- At a zero of the central mean of the velocity over `[m - h, m + h]`, that is, at a double
point of the curve for `h ≠ 0`, the determinant of the velocities at the two end points is
`2 * h ^ 2` times the singularity determinant of the central mean. -/
theorem planeDet_deriv_eq_of_centralMean_eq_zero (hc : ContDiff ℝ ∞ (Function.uncurry c))
    {u m h : ℝ} (hz : centralMean (c u) m h = 0) :
    planeDet (deriv (c u) (m - h)) (deriv (c u) (m + h)) = 2 * h ^ 2 *
      foldDet planeDetL (fun q : ℝ × ℝ × ℝ => centralMean (c q.1) q.2.1 q.2.2) (u, m, h) := by
  have hg := contDiff_family_apply hc u
  rw [foldDet_centralMean hc, deriv_add_eq hg, deriv_sub_eq hg, hz]
  simp only [planeDet, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
    smul_eq_mul]
  ring

/-- **The cusp, with its signs.**  Let `c u` be a jointly smooth family of plane curves such that
the velocity of `c e` vanishes at `t₀`, and let `A` be the determinant of the time derivative of
the velocity and the acceleration there, `B` the determinant of the acceleration and the third
derivative, both nonzero.  Then in every small window round `t₀` and for all times `u` close to
`e`: the velocity of `c u` vanishes in the window only for `u = e`, at `t₀`; the curve `c u` is
injective on the window if `A * B * (u - e) ≤ 0`; and if `0 < A * B * (u - e)` it has exactly one
double point in the window, at which the determinant of the two velocities has the sign
of `-B`. -/
theorem exists_local_cusp_signed (hc : ContDiff ℝ ∞ (Function.uncurry c)) {e t₀ : ℝ}
    (h0 : deriv (c e) t₀ = 0)
    (hnd : planeDet (deriv (fun u => deriv (c u) t₀) e) (iteratedDeriv 2 (c e) t₀) ≠ 0)
    (hcusp : planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) ≠ 0) :
    ∀ ρ₀ > 0, ∃ ρ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ∃ δ > 0,
      (∀ u t, |u - e| < δ → t ∈ Icc (t₀ - ρ) (t₀ + ρ) → deriv (c u) t = 0 → u = e ∧ t = t₀) ∧
      (∀ u, |u - e| < δ →
        planeDet (deriv (fun u => deriv (c u) t₀) e) (iteratedDeriv 2 (c e) t₀) *
          planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) * (u - e) ≤ 0 →
        InjOn (c u) (Icc (t₀ - ρ) (t₀ + ρ))) ∧
      ∀ u, |u - e| < δ →
        0 < planeDet (deriv (fun u => deriv (c u) t₀) e) (iteratedDeriv 2 (c e) t₀) *
          planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) * (u - e) →
        ∃ a b, t₀ - ρ < a ∧ a < b ∧ b < t₀ + ρ ∧ c u a = c u b ∧
          planeDet (deriv (c u) a) (deriv (c u) b) *
            planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) < 0 ∧
          ∀ x ∈ Icc (t₀ - ρ) (t₀ + ρ), ∀ y ∈ Icc (t₀ - ρ) (t₀ + ρ), x < y → c u x = c u y →
            x = a ∧ y = b := by
  intro ρ₀ hρ₀
  -- the central mean of the velocity, and what is used of it
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 2),
      Φ = fun q => centralMean (c q.1) q.2.1 q.2.2 := ⟨_, rfl⟩
  have hK : ContDiff ℝ 2 Φ := by
    rw [hΦ]
    exact (contDiff_centralMean hc).of_le (WithTop.coe_le_coe.2 le_top)
  have hΦ0 : ∀ u t, Φ (u, t, 0) = deriv (c u) t := by
    intro u t
    rw [hΦ]
    exact centralMean_zero (c u) t
  have hΦsub : ∀ u m h, c u (m + h) - c u (m - h) = (2 * h) • Φ (u, m, h) := by
    intro u m h
    rw [hΦ]
    exact sub_eq_smul_centralMean (contDiff_family_apply hc u) m h
  have hΦdet : ∀ u m h, Φ (u, m, h) = 0 → planeDet (deriv (c u) (m - h)) (deriv (c u) (m + h)) =
      2 * h ^ 2 * foldDet planeDetL Φ (u, m, h) := by
    intro u m h hz
    rw [hΦ] at hz ⊢
    exact planeDet_deriv_eq_of_centralMean_eq_zero hc hz
  have hz0 : Φ (e, t₀, 0) = 0 := by rw [hΦ0, h0]
  have hκ : fderiv ℝ Φ (e, t₀, 0) (0, 0, 1) = 0 := by
    rw [hΦ, fderiv_centralMean_last hc, zero_smul]
  have hNeq : planeDetL (fderiv ℝ Φ (e, t₀, 0) (0, 1, 0)) (fderiv ℝ Φ (e, t₀, 0) (1, 0, 0)) =
      -planeDet (deriv (fun u => deriv (c u) t₀) e) (iteratedDeriv 2 (c e) t₀) := by
    rw [hΦ, fderiv_centralMean_mid hc, fderiv_centralMean_fst hc, planeDetL_apply,
      centralMean_zero, planeDet_swap, iteratedDeriv_succ, iteratedDeriv_one]
  have hdeq : fderiv ℝ (foldDet planeDetL Φ) (e, t₀, 0) (0, 0, 1) =
      -(1 / 3 * planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀)) := by
    rw [hΦ, fderiv_foldDet_centralMean hc, planeDet_swap]
    ring
  generalize hA : planeDet (deriv (fun u => deriv (c u) t₀) e) (iteratedDeriv 2 (c e) t₀) = A
    at hnd hNeq ⊢
  generalize hB : planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) = B
    at hcusp hdeq ⊢
  have hN : planeDetL (fderiv ℝ Φ (e, t₀, 0) (0, 1, 0)) (fderiv ℝ Φ (e, t₀, 0) (1, 0, 0)) ≠ 0 := by
    rw [hNeq]
    exact neg_ne_zero.2 hnd
  have hd : fderiv ℝ (foldDet planeDetL Φ) (e, t₀, 0) (0, 0, 1) ≠ 0 := by
    rw [hdeq]
    exact neg_ne_zero.2 (mul_ne_zero (by norm_num) hcusp)
  have hsign : ∀ u, planeDetL (fderiv ℝ Φ (e, t₀, 0) (0, 1, 0))
      (fderiv ℝ Φ (e, t₀, 0) (1, 0, 0)) * fderiv ℝ (foldDet planeDetL Φ) (e, t₀, 0) (0, 0, 1) *
      (u - e) = 1 / 3 * (A * B * (u - e)) := by
    intro u
    rw [hNeq, hdeq]
    ring
  have hue : ∀ u, A * B * (u - e) = 0 → u = e := by
    intro u h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (mul_ne_zero hnd hcusp)
    · linarith
  -- a large box, in which the zeros of the central mean are counted
  obtain ⟨ρa, ρb, δ₁, hρa, hρa', hρb, -, hδ₁, -, He, H⟩ :=
    exists_fold isAreaForm_planeDetL.finrank_eq isAreaForm_planeDetL.self hK hz0 hκ hN hd hρ₀
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = min ρa ρb := ⟨_, rfl⟩
  have hρpos : 0 < ρ := hρdef ▸ lt_min hρa hρb
  have hρle_a : ρ ≤ ρa := hρdef ▸ min_le_left _ _
  have hρle_b : ρ ≤ ρb := hρdef ▸ min_le_right _ _
  -- a small box, in which the double point is found
  obtain ⟨ρa₂, ρb₂, δ₂, -, hρa₂', -, hρb₂', hδ₂, -, -, H₂⟩ :=
    exists_fold isAreaForm_planeDetL.finrank_eq isAreaForm_planeDetL.self hK hz0 hκ hN hd
      (show 0 < ρ / 3 by positivity)
  -- double points in the window are zeros of the central mean in the large box
  have hdouble : ∀ u x y, x ∈ Icc (t₀ - ρ) (t₀ + ρ) → y ∈ Icc (t₀ - ρ) (t₀ + ρ) → x < y →
      c u x = c u y → Φ (u, (x + y) / 2, (y - x) / 2) = 0 ∧
        |(x + y) / 2 - t₀| ≤ ρa ∧ |(y - x) / 2 - 0| ≤ ρb ∧ 0 < (y - x) / 2 := by
    intro u x y hx hy hxy hc'
    have h1 := hΦsub u ((x + y) / 2) ((y - x) / 2)
    have h2 : (x + y) / 2 + (y - x) / 2 = y := by ring
    have h3 : (x + y) / 2 - (y - x) / 2 = x := by ring
    rw [h2, h3, hc', sub_self] at h1
    have h4 : 2 * ((y - x) / 2) ≠ 0 := by
      intro h
      linarith
    refine ⟨(smul_eq_zero.1 h1.symm).resolve_left h4, ?_, ?_, by linarith⟩
    · rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    · rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  refine ⟨ρ, hρpos, hρle_a.trans hρa', min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_, ?_, ?_⟩
  · -- zeros of the velocity are zeros of the central mean with half length zero
    intro u t hu ht hv
    have hu₁ : |u - e| < δ₁ := lt_of_lt_of_le hu (min_le_left _ _)
    have hzero : Φ (u, t, 0) = 0 := by rw [hΦ0, hv]
    have hta : |t - t₀| ≤ ρa := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    have hb0 : |(0 : ℝ) - 0| ≤ ρb := by simpa using hρb.le
    obtain ⟨Hneg, Hpos⟩ := H u hu₁
    rcases lt_trichotomy (A * B * (u - e)) 0 with hlt | heq | hgt
    · exact absurd hzero (Hneg (by rw [hsign]; linarith) t 0 hta hb0)
    · obtain rfl := hue u heq
      exact ⟨rfl, (He t 0 hta hb0 hzero).1⟩
    · obtain ⟨a₁, b₁, a₂, b₂, -, -, -, hb₁, hb₂, -, -, -, -, -, -, huniq⟩ :=
        Hpos (by rw [hsign]; linarith)
      rcases huniq t 0 hta hb0 hzero with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith
  · -- no double point on the wrong side
    intro u hu hS
    have hu₁ : |u - e| < δ₁ := lt_of_lt_of_le hu (min_le_left _ _)
    obtain ⟨Hneg, -⟩ := H u hu₁
    have key : ∀ x y, x ∈ Icc (t₀ - ρ) (t₀ + ρ) → y ∈ Icc (t₀ - ρ) (t₀ + ρ) → x < y →
        c u x ≠ c u y := by
      intro x y hx hy hlt hxy
      obtain ⟨hz, hm, hh, hpos⟩ := hdouble u x y hx hy hlt hxy
      rcases hS.lt_or_eq with hlt' | heq
      · exact Hneg (by rw [hsign]; linarith) _ _ hm hh hz
      · obtain rfl := hue u heq
        have := (He _ _ hm hh hz).2
        linarith
    intro x hx y hy hxy
    rcases lt_trichotomy x y with h | h | h
    · exact absurd hxy (key x y hx hy h)
    · exact h
    · exact absurd hxy.symm (key y x hy hx h)
  · -- the double point on the right side
    intro u hu hS
    have hu₁ : |u - e| < δ₁ := lt_of_lt_of_le hu (min_le_left _ _)
    have hu₂ : |u - e| < δ₂ := lt_of_lt_of_le hu (min_le_right _ _)
    obtain ⟨-, Hpos⟩ := H u hu₁
    obtain ⟨-, Hpos₂⟩ := H₂ u hu₂
    obtain ⟨a₁, b₁, a₂, b₂, -, -, -, hb₁, hb₂, -, -, -, -, -, -, huniq⟩ :=
      Hpos (by rw [hsign]; linarith)
    obtain ⟨a₁', b₁', a₂', b₂', -, ha₂', -, -, hb₂', hb₂'', -, hz', -, hfd, -, -⟩ :=
      Hpos₂ (by rw [hsign]; linarith)
    rw [abs_lt] at ha₂'
    -- the zero in the small box is the zero with positive half length of the large box
    have hbig : a₂' = a₂ ∧ b₂' = b₂ := by
      have hm : |a₂' - t₀| ≤ ρa := by
        rw [abs_le]
        constructor <;> linarith
      have hh : |b₂' - 0| ≤ ρb := by
        rw [abs_le]
        constructor <;> linarith
      rcases huniq a₂' b₂' hm hh hz' with ⟨-, h⟩ | h
      · linarith
      · exact h
    refine ⟨a₂' - b₂', a₂' + b₂', by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
    · have h1 := hΦsub u a₂' b₂'
      rw [hz', smul_zero] at h1
      exact (sub_eq_zero.1 h1).symm
    · rw [hΦdet u a₂' b₂' hz']
      rw [hdeq] at hfd
      have hb2 : 0 < b₂' ^ 2 := by positivity
      nlinarith
    · intro x hx y hy hxy hc'
      obtain ⟨hz, hm, hh, hpos⟩ := hdouble u x y hx hy hxy hc'
      rcases huniq _ _ hm hh hz with ⟨-, h⟩ | ⟨h1, h2⟩
      · linarith
      · constructor <;> linarith [hbig.1, hbig.2]

/-- **The cusp.**  Let `c u` be a jointly smooth family of plane curves such that the velocity of
`c e` vanishes at `t₀`, the time derivative of the velocity and the acceleration are independent
there, and so are the acceleration and the third derivative.  Then in every small window round
`t₀` and for all times `u` close to `e`: the velocity of `c u` vanishes in the window only for
`u = e`, at `t₀`; on one side of `e`, and at `e`, the curve `c u` is injective on the window; on
the other side it has exactly one double point in the window, and that one is transversal. -/
theorem exists_local_cusp (hc : ContDiff ℝ ∞ (Function.uncurry c)) {e t₀ : ℝ}
    (h0 : deriv (c e) t₀ = 0)
    (hnd : planeDet (deriv (fun u => deriv (c u) t₀) e) (iteratedDeriv 2 (c e) t₀) ≠ 0)
    (hcusp : planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) ≠ 0) :
    ∀ ρ₀ > 0, ∃ ρ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ∃ δ > 0, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ u t, |u - e| < δ → t ∈ Icc (t₀ - ρ) (t₀ + ρ) → deriv (c u) t = 0 → u = e ∧ t = t₀) ∧
      (∀ u, 0 ≤ σ * (e - u) → σ * (e - u) < δ → InjOn (c u) (Icc (t₀ - ρ) (t₀ + ρ))) ∧
      ∀ u, 0 < σ * (u - e) → σ * (u - e) < δ →
        ∃ a b, t₀ - ρ < a ∧ a < b ∧ b < t₀ + ρ ∧ c u a = c u b ∧
          planeDet (deriv (c u) a) (deriv (c u) b) ≠ 0 ∧
          ∀ x ∈ Icc (t₀ - ρ) (t₀ + ρ), ∀ y ∈ Icc (t₀ - ρ) (t₀ + ρ), x < y → c u x = c u y →
            x = a ∧ y = b := by
  intro ρ₀ hρ₀
  obtain ⟨ρ, hρ, hρ', δ, hδ, H1, H2, H3⟩ := exists_local_cusp_signed hc h0 hnd hcusp ρ₀ hρ₀
  refine ⟨ρ, hρ, hρ', δ, hδ, ?_⟩
  have hS := mul_ne_zero hnd hcusp
  generalize planeDet (deriv (fun u => deriv (c u) t₀) e) (iteratedDeriv 2 (c e) t₀) *
    planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) = S at H2 H3 hS
  rcases lt_or_gt_of_ne hS with hneg | hpos
  · refine ⟨-1, Or.inr rfl, H1, ?_, ?_⟩
    · intro u hu1 hu2
      refine H2 u ?_ ?_
      · rw [abs_lt]
        constructor <;> linarith
      · nlinarith
    · intro u hu1 hu2
      obtain ⟨a, b, h1, h2, h3, h4, h5, h6⟩ := H3 u (by rw [abs_lt]; constructor <;> linarith)
        (by nlinarith)
      exact ⟨a, b, h1, h2, h3, h4, left_ne_zero_of_mul (ne_of_lt h5), h6⟩
  · refine ⟨1, Or.inl rfl, H1, ?_, ?_⟩
    · intro u hu1 hu2
      refine H2 u ?_ ?_
      · rw [abs_lt]
        constructor <;> linarith
      · nlinarith
    · intro u hu1 hu2
      obtain ⟨a, b, h1, h2, h3, h4, h5, h6⟩ := H3 u (by rw [abs_lt]; constructor <;> linarith)
        (by nlinarith)
      exact ⟨a, b, h1, h2, h3, h4, left_ne_zero_of_mul (ne_of_lt h5), h6⟩

end Reidemeister.Smooth
