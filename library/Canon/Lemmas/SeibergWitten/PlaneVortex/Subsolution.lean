/-
Solutions of the vortex equation above a subsolution.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Iteration
import Canon.Lemmas.SeibergWitten.PlaneVortex.Resolvent
import Canon.Lemmas.SeibergWitten.PlaneVortex.Uniqueness

/-!
# Solutions above a subsolution

For an entire function `P` the curvature equation for the vortex `P exp g` is
`Δ g = κ (|P|² exp (2 g) - 1)`. The solution of this equation above a subsolution `g₀` is the limit
of an increasing sequence. Each member solves a linear equation with the previous one on the right,
cut off outside a disc. The bound `|P exp g| ≤ 1` passes from each member to the next by the maximum
principle, because `log |P|` is harmonic off the zeros of `P`.

## Main results

* `SeibergWitten.PlaneVortex.exists_laplacian_eq`: the solution.
-/

open Complex Filter FloerAnalysis InnerProductSpace Laplacian Metric Set
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.PlaneVortex

/-- The Laplacian of a smooth function is smooth. -/
theorem contDiff_laplacian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (Δ f) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact .sum fun i _ => (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ _).contDiff.comp
    (hf.iteratedFDeriv_right le_rfl)

/-- A function on a disc is bounded by its values on the boundary and its Laplacian. -/
private theorem le_of_le_laplacian {u : ℂ → ℝ} {r C M : ℝ} (hu : ContDiff ℝ 2 u) (hC : 0 ≤ C)
    (h : ∀ z ∈ ball (0 : ℂ) r, -C ≤ Δ u z) (hM : ∀ z ∈ sphere (0 : ℂ) r, u z ≤ M) {z : ℂ}
    (hz : z ∈ closedBall 0 r) : u z ≤ M + (C + 1) * r ^ 2 := by
  have h1 : ContDiff ℝ 2 fun z : ℂ => ‖z‖ ^ 2 := contDiff_norm_sq ℝ
  have h2 : ContDiff ℝ 2 ((C + 1) • fun z : ℂ => ‖z‖ ^ 2) := h1.const_smul (C + 1)
  obtain ⟨x, hx, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn ⟨z, hz⟩
    (hu.continuous.add h2.continuous).continuousOn
  have h3 : u z + (C + 1) * ‖z‖ ^ 2 ≤ u x + (C + 1) * ‖x‖ ^ 2 := hmax hz
  rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with hlt | heq
  · have h4 : x ∈ ball (0 : ℂ) r := mem_ball_zero_iff.2 hlt
    have h5 := (hmax.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds h4)
      ball_subset_closedBall)).laplacian_nonpos (hu.add h2).contDiffAt
    have h6 : Δ (u + (C + 1) • fun z : ℂ => ‖z‖ ^ 2) x = Δ u x + (C + 1) * 4 := by
      rw [hu.contDiffAt.laplacian_add h2.contDiffAt, laplacian_smul _ h1.contDiffAt,
        laplacian_normSq, smul_eq_mul]
    have h7 := h6.symm.trans_le h5
    linarith [h x h4]
  · have h4 := hM x (mem_sphere_zero_iff_norm.2 heq)
    rw [heq] at h3
    nlinarith [sq_nonneg ‖z‖]

/-- The square of the absolute value of a product with an exponential. -/
private theorem norm_sq_mul_exp {a : ℂ} (ha : a ≠ 0) (t : ℝ) :
    ‖a‖ ^ 2 * Real.exp (2 * t) = Real.exp (2 * (Real.log ‖a‖ + t)) := by
  rw [mul_add, Real.exp_add, two_mul (Real.log _), Real.exp_add,
    Real.exp_log (norm_pos_iff.2 ha), sq]

variable {κ : ℝ} {P : ℂ → ℂ} {g₀ : ℂ → ℝ}

/-- The bound `|P exp g| ≤ 1` passes to the next function of the iteration. -/
private theorem norm_sq_mul_exp_le_one (hκ : 0 < κ) (hP : Differentiable ℂ P) {g g' : ℂ → ℝ}
    (hg₀ : ∀ z, ‖P z‖ ^ 2 * Real.exp (2 * g₀ z) ≤ 1) (hg' : ContDiff ℝ 2 g')
    (h0 : Tendsto (fun z => g' z - g₀ z) (cocompact ℂ) (𝓝 0))
    (h : ∀ z, 2 * κ * (g' z - g z) + κ * (‖P z‖ ^ 2 * Real.exp (2 * g z) - 1) ≤ Δ g' z) (z : ℂ) :
    ‖P z‖ ^ 2 * Real.exp (2 * g' z) ≤ 1 := by
  by_contra! hz
  have h1 : ∀ᶠ x in cocompact ℂ, ‖P x‖ ^ 2 * Real.exp (2 * g' x) ≤
      ‖P z‖ ^ 2 * Real.exp (2 * g' z) := by
    have h2 : Tendsto (fun x => Real.exp (2 * (g' x - g₀ x))) (cocompact ℂ) (𝓝 1) :=
      (Real.continuous_exp.tendsto' _ _ (by simp)).comp (h0.const_mul 2)
    filter_upwards [h2.eventually_lt_const hz] with x hx
    refine le_trans ?_ hx.le
    calc ‖P x‖ ^ 2 * Real.exp (2 * g' x)
        = (‖P x‖ ^ 2 * Real.exp (2 * g₀ x)) * Real.exp (2 * (g' x - g₀ x)) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
      _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le (hg₀ x)
  have h2 : Continuous fun x => ‖P x‖ ^ 2 * Real.exp (2 * g' x) := by
    have := hP.continuous
    have := hg'.continuous
    fun_prop
  obtain ⟨x, hx⟩ := h2.exists_forall_ge' z h1
  have h3 := hz.trans_le (hx z)
  have h4 : P x ≠ 0 := fun h => by
    rw [h, norm_zero] at h3
    linarith
  have h5 := (hP.analyticAt x).harmonicAt_log_norm h4
  have h6 : IsLocalMax ((fun y => Real.log ‖P y‖) + g') x := by
    filter_upwards [hP.continuous.continuousAt.eventually_ne h4] with y hy
    have h7 := hx y
    rw [norm_sq_mul_exp hy, norm_sq_mul_exp h4, Real.exp_le_exp] at h7
    exact le_of_mul_le_mul_left h7 two_pos
  have h7 := h6.laplacian_nonpos (h5.1.add hg'.contDiffAt)
  rw [h5.1.laplacian_add hg'.contDiffAt, h5.2.self_of_nhds, Pi.zero_apply, zero_add] at h7
  have h8 : ‖P x‖ ^ 2 * Real.exp (2 * g x) =
      ‖P x‖ ^ 2 * Real.exp (2 * g' x) * Real.exp (-(2 * (g' x - g x))) := by
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have h9 := lt_mul_of_one_lt_left (Real.exp_pos (-(2 * (g' x - g x)))) h3
  rw [← h8] at h9
  nlinarith [(h x).trans h7, Real.add_one_le_exp (-(2 * (g' x - g x)))]

/-- **Existence above a subsolution.** If `g₀` satisfies `κ (|P|² exp (2 g₀) - 1) ≤ Δ g₀` and
`|P exp g₀| ≤ 1`, there is a solution `g` of `Δ g = κ (|P|² exp (2 g) - 1)` with `g₀ ≤ g` and
`|P exp g| ≤ 1`. -/
theorem exists_laplacian_eq (hκ : 0 < κ) (hP : Differentiable ℂ P) {R : ℝ}
    (hR : ∀ z, R ≤ ‖z‖ → P z ≠ 0) (hg₀ : ContDiff ℝ ∞ g₀)
    (hle : ∀ z, ‖P z‖ ^ 2 * Real.exp (2 * g₀ z) ≤ 1)
    (hsub : ∀ z, κ * (‖P z‖ ^ 2 * Real.exp (2 * g₀ z) - 1) ≤ Δ g₀ z) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ (∀ z, g₀ z ≤ g z) ∧
      (∀ z, ‖P z‖ ^ 2 * Real.exp (2 * g z) ≤ 1) ∧
      ∀ z, Δ g z = κ * (‖P z‖ ^ 2 * Real.exp (2 * g z) - 1) := by
  let Φ (z : ℂ) (t : ℝ) : ℝ :=
    2 * κ * t - κ * (‖P z‖ ^ 2 * Real.exp (2 * (g₀ z + t)) - 1) + Δ g₀ z
  have hΦ : ContDiff ℝ ∞ fun p : ℂ × ℝ => Φ p.1 p.2 := by
    have h1 : ContDiff ℝ ∞ fun z => ‖P z‖ ^ 2 := (hP.contDiff.restrict_scalars ℝ).norm_sq ℝ
    exact ((contDiff_const.mul contDiff_snd).sub (contDiff_const.mul
      (((h1.comp contDiff_fst).mul (Real.contDiff_exp.comp (contDiff_const.mul
        ((hg₀.comp contDiff_fst).add contDiff_snd)))).sub contDiff_const))).add
      ((contDiff_laplacian hg₀).comp contDiff_fst)
  have hΦm {z : ℂ} {s t : ℝ} (hst : s ≤ t) (h : ‖P z‖ ^ 2 * Real.exp (2 * (g₀ z + t)) ≤ 1) :
      Φ z s ≤ Φ z t := by
    have h1 : ‖P z‖ ^ 2 * Real.exp (2 * (g₀ z + s)) =
        ‖P z‖ ^ 2 * Real.exp (2 * (g₀ z + t)) * Real.exp (-(2 * (t - s))) := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    have h2 := Real.add_one_le_exp (-(2 * (t - s)))
    have h3 : 0 ≤ ‖P z‖ ^ 2 * Real.exp (2 * (g₀ z + t)) := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    have h5 := mul_le_mul_of_nonneg_right h (mul_nonneg zero_le_two (sub_nonneg.2 hst))
    rw [← h1] at h4
    have h6 : 0 ≤ κ * (2 * (t - s) + ‖P z‖ ^ 2 * Real.exp (2 * (g₀ z + s)) -
        ‖P z‖ ^ 2 * Real.exp (2 * (g₀ z + t))) := mul_nonneg hκ.le (by linarith)
    simp only [Φ]
    linarith
  have hΦ0 (z : ℂ) : 0 ≤ Φ z 0 := by
    simp only [Φ, add_zero]
    linarith [hsub z]
  let χ (n : ℕ) : ContDiffBump (0 : ℂ) := ⟨n + 1, n + 2, by positivity, by linarith⟩
  have hχ (n : ℕ) (z : ℂ) : χ n z ≤ χ (n + 1) z := by
    rcases le_total ‖z‖ (n + 2) with hz | hz
    · have h1 : z ∈ closedBall (0 : ℂ) (χ (n + 1)).rIn := by
        rw [mem_closedBall_zero_iff]
        push_cast [χ]
        linarith
      exact (χ n).le_one.trans_eq ((χ (n + 1)).one_of_mem_closedBall h1).symm
    · rw [(χ n).zero_of_le_dist (hz.trans_eq (dist_zero_right z).symm)]
      exact (χ (n + 1)).nonneg
  -- the iteration
  have hκ' : 0 < 2 * κ := by positivity
  have step (n : ℕ) (w : ℂ → ℝ) (hw : ContDiff ℝ ∞ w) : ∃ w' : ℂ → ℝ, ContDiff ℝ ∞ w' ∧
      Tendsto w' (cocompact ℂ) (𝓝 0) ∧ ∀ z, 2 * κ * w' z - Δ w' z = χ n z * Φ z (w z) :=
    exists_sub_laplacian_eq hκ' ((χ n).contDiff.mul (hΦ.comp (contDiff_id.prodMk hw)))
      (χ n).hasCompactSupport.mul_right
  choose! S hS1 hS2 hS3 using step
  let w (n : ℕ) : ℂ → ℝ := Nat.rec 0 (fun n w => S n w) n
  have hw (n : ℕ) : ContDiff ℝ ∞ (w n) := by
    induction n with
    | zero => exact contDiff_const
    | succ n ih => exact hS1 n _ ih
  have hw0 (n : ℕ) : Tendsto (w n) (cocompact ℂ) (𝓝 0) := by
    cases n with
    | zero => exact tendsto_const_nhds
    | succ n => exact hS2 n _ (hw n)
  have hwS (n : ℕ) (z : ℂ) : Δ (w (n + 1)) z = 2 * κ * w (n + 1) z - χ n z * Φ z (w n z) := by
    linarith [hS3 n _ (hw n) z]
  have hw2 (n : ℕ) : ContDiff ℝ 2 (w n) := contDiff_infty.1 (hw n) 2
  have hg2 : ContDiff ℝ 2 g₀ := contDiff_infty.1 hg₀ 2
  have key (n : ℕ) : ∀ z, 0 ≤ w n z ∧ ‖P z‖ ^ 2 * Real.exp (2 * (g₀ z + w n z)) ≤ 1 ∧
      w n z ≤ w (n + 1) z := by
    have hcomp {v v' : ℂ → ℝ} (hv : ContDiff ℝ 2 v) (hv' : ContDiff ℝ 2 v')
        (h0 : Tendsto v (cocompact ℂ) (𝓝 0)) (h0' : Tendsto v' (cocompact ℂ) (𝓝 0))
        (h : ∀ z, 2 * κ * v z - Δ v z ≤ 2 * κ * v' z - Δ v' z) (z : ℂ) : v z ≤ v' z := by
      refine sub_nonpos.1 (nonpos_of_laplacian_nonneg (hv.sub hv') (by simpa using h0.sub h0')
        (fun x hx => ?_) z)
      have h1 : Δ (fun z => v z - v' z) x = Δ v x - Δ v' x :=
        hv.contDiffAt.laplacian_sub hv'.contDiffAt
      rw [h1]
      linarith [h x, mul_pos hκ' hx]
    induction n with
    | zero =>
      refine fun z => ⟨le_rfl, (by simpa [w] using hle z), hcomp (hw2 0) (hw2 1) (hw0 0) (hw0 1)
        (fun x => ?_) z⟩
      have h1 : Δ (w 0) x = 0 := congrFun laplacian_const x
      have h2 : 0 ≤ χ 0 x * Φ x (w 0 x) := mul_nonneg (χ 0).nonneg (hΦ0 x)
      have h3 : w 0 x = 0 := rfl
      have h4 : Δ (w 1) x = 2 * κ * w 1 x - χ 0 x * Φ x (w 0 x) := hwS 0 x
      rw [h1, h3]
      linarith
    | succ n ih =>
      have h3 (z : ℂ) : 0 ≤ Φ z (w n z) := (hΦ0 z).trans (hΦm (ih z).1 (ih z).2.1)
      have h4 (z : ℂ) : ‖P z‖ ^ 2 * Real.exp (2 * (g₀ z + w (n + 1) z)) ≤ 1 := by
        refine norm_sq_mul_exp_le_one hκ hP (g := fun z => g₀ z + w n z) hle
          (hg2.add (hw2 (n + 1))) (by simpa using hw0 (n + 1)) (fun z => ?_) z
        have h5 : Δ (fun z => g₀ z + w (n + 1) z) z = Δ g₀ z + Δ (w (n + 1)) z :=
          hg2.contDiffAt.laplacian_add (hw2 (n + 1)).contDiffAt
        have h6 : χ n z * Φ z (w n z) ≤ Φ z (w n z) := mul_le_of_le_one_left (h3 z) (χ n).le_one
        rw [h5, hwS]
        simp only [Φ] at h6 ⊢
        linarith
      refine fun z => ⟨(ih z).1.trans (ih z).2.2, h4 z, hcomp (hw2 (n + 1)) (hw2 (n + 2))
        (hw0 (n + 1)) (hw0 (n + 2)) (fun x => ?_) z⟩
      rw [hwS, hwS, sub_sub_cancel, sub_sub_cancel]
      exact mul_le_mul (hχ n x) (hΦm (ih x).2.2 (h4 x)) (h3 x) (χ (n + 1)).nonneg
  have hM (r : ℝ) : ∃ M, ∀ n, ∀ z ∈ ball (0 : ℂ) r, |w n z| ≤ M := by
    have h1 (z : ℂ) (hz : z ∈ sphere (0 : ℂ) (max r R)) : P z ≠ 0 :=
      hR z ((le_max_right r R).trans_eq (mem_sphere_zero_iff_norm.1 hz).symm)
    obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) (max r R)).exists_bound_of_continuousOn
      (f := fun z => Real.log ‖P z‖ + g₀ z) ((hP.continuous.norm.continuousOn.log
        fun z hz => norm_ne_zero_iff.2 (h1 z hz)).add hg₀.continuous.continuousOn)
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (max r R)).exists_bound_of_continuousOn
      (contDiff_laplacian hg₀).continuous.continuousOn
    refine ⟨M + (κ + |C| + 1) * max r R ^ 2, fun n z hz => ?_⟩
    rw [abs_of_nonneg (key n z).1]
    refine (key n z).2.2.trans (le_of_le_laplacian (hw2 (n + 1)) (by positivity) (fun x hx => ?_)
      (fun x hx => ?_) (ball_subset_closedBall (ball_subset_ball (le_max_left r R) hz)))
    · have h2 : 0 ≤ Φ x (w n x) := (hΦ0 x).trans (hΦm (key n x).1 (key n x).2.1)
      have h3 : χ n x * Φ x (w n x) ≤ Φ x (w n x) := mul_le_of_le_one_left h2 (χ n).le_one
      have h4 := (le_abs_self _).trans ((hC x (ball_subset_closedBall hx)).trans (le_abs_self C))
      have h5 : 0 ≤ κ * (‖P x‖ ^ 2 * Real.exp (2 * (g₀ x + w n x))) := by positivity
      have h6 := mul_le_mul_of_nonneg_left (key n x).2.2 hκ'.le
      rw [hwS]
      simp only [Φ] at h3 ⊢
      linarith
    · have h2 := (key (n + 1) x).2.1
      rw [norm_sq_mul_exp (h1 x hx), Real.exp_le_one_iff] at h2
      linarith [neg_le_of_abs_le (hM x hx)]
  obtain ⟨g, hg, hlim, heq⟩ := exists_tendsto_of_laplacian_eq
    (Ψ := fun p => 2 * κ * p.2.2 - Φ p.1 p.2.1)
    ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).sub
      (hΦ.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))) hw
    (fun z => monotone_nat_of_le_succ fun n => (key n z).2.2) hM fun r => by
      filter_upwards [eventually_ge_atTop ⌈r⌉₊] with n hn z hz
      have h1 : z ∈ closedBall (0 : ℂ) (χ n).rIn := mem_closedBall_zero_iff.2
        ((mem_ball_zero_iff.1 hz).le.trans ((Nat.ceil_le.1 hn).trans (lt_add_one _).le))
      rw [hwS, (χ n).one_of_mem_closedBall h1, one_mul]
  refine ⟨fun z => g₀ z + g z, hg₀.add hg, fun z => le_add_of_nonneg_right
    (ge_of_tendsto' (hlim z) fun n => (key n z).1), fun z => ?_, fun z => ?_⟩
  · have h1 : Continuous fun t => ‖P z‖ ^ 2 * Real.exp (2 * (g₀ z + t)) := by fun_prop
    exact le_of_tendsto' ((h1.tendsto (g z)).comp (hlim z)) fun n => (key n z).2.1
  · have h1 : Δ (fun z => g₀ z + g z) z = Δ g₀ z + Δ g z :=
      hg2.contDiffAt.laplacian_add (contDiff_infty.1 hg 2).contDiffAt
    rw [h1, heq]
    simp only [Φ]
    ring

end SeibergWitten.PlaneVortex
