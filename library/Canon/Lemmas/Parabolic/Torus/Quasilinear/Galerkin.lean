/-
Galerkin approximations of quasilinear systems on the torus.
-/
import Canon.Lemmas.Parabolic.Torus.Quasilinear.Synth
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Galerkin approximations

Let `e` be a finite orthonormal family of smooth periodic functions such that the projection on
its span is orthogonal for every inner product `ip k`. The projected system
`U' = P (rhs t U)` is an ordinary differential equation for the coefficients.

* `Parabolic.QuasilinearSystem.exists_galerkin_solution`: it has a solution on a given interval whose energy
  of order `k₀` stays below `B`, as soon as twice the inner product of order `k₀` of a state with
  the right hand side is at most `C` for energies up to `B + 1`, and the initial energy plus `C`
  times the length of the interval is at most `B`.
* `Parabolic.QuasilinearSystem.hasDerivWithinAt_sobTuple_galerkin`: the evolution of every energy.
* `Parabolic.add_one_le_mul_exp`: the Grönwall bound for `y' ≤ C (1 + y)`.
-/

open scoped ContDiff Topology NNReal
open MeasureTheory Set

noncomputable section

namespace Parabolic

/-- If `y' ≤ C (1 + y)` on an interval then `1 + y` grows at most like the exponential. -/
theorem add_one_le_mul_exp {a b C : ℝ} {y y' : ℝ → ℝ}
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (y' t) (Icc a b) t)
    (h : ∀ t ∈ Icc a b, y' t ≤ C * (1 + y t)) :
    ∀ t ∈ Icc a b, 1 + y t ≤ (1 + y a) * Real.exp (C * (t - a)) := by
  set z : ℝ → ℝ := fun t => (1 + y t) * Real.exp (-(C * (t - a))) with hz
  have hd : ∀ t ∈ Icc a b, HasDerivWithinAt z
      ((y' t - C * (1 + y t)) * Real.exp (-(C * (t - a)))) (Icc a b) t := by
    intro t ht
    have he : HasDerivWithinAt (fun r => Real.exp (-(C * (r - a))))
        (Real.exp (-(C * (t - a))) * -C) (Icc a b) t := by
      simpa using ((((hasDerivWithinAt_id t (Icc a b)).sub_const a).const_mul C).neg).exp
    refine ((hy t ht).const_add 1 |>.mul he).congr_deriv ?_
    ring
  have hanti : AntitoneOn z (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun t ht => (hd t ht).continuousWithinAt)
      (f' := fun t => (y' t - C * (1 + y t)) * Real.exp (-(C * (t - a))))
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset) fun t ht => ?_
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (h t (interior_subset ht)))
      (Real.exp_pos _).le
  intro t ht
  have := hanti (left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1
  simp only [hz, sub_self, mul_zero, Real.exp_zero, Real.exp_neg, inv_one, mul_one] at this
  rwa [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at this

/-- A global field, Lipschitz in the value and bounded, has a solution on a given interval. -/
theorem exists_solution_of_bounded_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {G : ℝ → E → E} {a b : ℝ} (hab : a ≤ b) {K M : ℝ≥0}
    (hlip : ∀ t ∈ Icc a b, LipschitzWith K (G t))
    (hcont : ∀ x, ContinuousOn (G · x) (Icc a b))
    (hbound : ∀ t ∈ Icc a b, ∀ x, ‖G t x‖ ≤ M) (x₀ : E) :
    ∃ α : ℝ → E, α a = x₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt α (G t (α t)) (Icc a b) t := by
  have h : IsPicardLindelof G (⟨a, left_mem_Icc.2 hab⟩ : Icc a b) x₀
      (M * (b - a).toNNReal) 0 M K :=
    { lipschitzOnWith := fun t ht => (hlip t ht).lipschitzOnWith
      continuousOn := fun x _ => hcont x
      norm_le := fun t ht x _ => hbound t ht x
      mul_max_le := by
        simp [Real.coe_toNNReal _ (sub_nonneg.2 hab), max_eq_left (sub_nonneg.2 hab)] }
  exact h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

variable {d m L : ℕ} {ι : Type*} [Fintype ι]

namespace QuasilinearSystem

variable (S : QuasilinearSystem d m L)

/-- The integrand of the coefficient of the right hand side against a member of the family. -/
private def integrand (e : ι → (Fin d → ℝ) → ℝ) (i : Fin m) (k : ι)
    (z : (ℝ × (Fin m → ι → ℝ)) × (Fin d → ℝ)) : ℝ :=
  S.rhs z.1.1 (fun j => synth e (z.1.2 j)) i z.2 * e k z.2

/-- The integrand is smooth in the time, the coefficients and the point. -/
private theorem contDiff_integrand (hS : S.IsAdmissible) {e : ι → (Fin d → ℝ) → ℝ}
    (he : ∀ k, ContDiff ℝ ∞ (e k)) (i : Fin m) (k : ι) :
    ContDiff ℝ ∞ (S.integrand e i k) := by
  have hc : ∀ j l, ContDiff ℝ ∞
      fun z : (ℝ × (Fin m → ι → ℝ)) × (Fin d → ℝ) => z.1.2 j l := fun j l => by fun_prop
  have hsyn : ∀ (w : ι → (Fin d → ℝ) → ℝ), (∀ l, ContDiff ℝ ∞ (w l)) → ∀ j, ContDiff ℝ ∞
      fun z : (ℝ × (Fin m → ι → ℝ)) × (Fin d → ℝ) => synth w (z.1.2 j) z.2 :=
    fun w hw j => ContDiff.sum fun l _ => (hc j l).mul ((hw l).comp contDiff_snd)
  have hu : ContDiff ℝ ∞
      fun z : (ℝ × (Fin m → ι → ℝ)) × (Fin d → ℝ) => fun j => synth e (z.1.2 j) z.2 :=
    contDiff_pi.2 fun j => hsyn e he j
  have hq : ContDiff ℝ ∞ fun z : (ℝ × (Fin m → ι → ℝ)) × (Fin d → ℝ) =>
      fun a j => alongField (S.X a) (synth e (z.1.2 j)) z.2 := by
    refine contDiff_pi.2 fun a => contDiff_pi.2 fun j => ?_
    simp only [alongField_synth (S.X a) he]
    exact hsyn _ (fun l => contDiff_alongField (hS.contDiff_X a) (he l)) j
  have hww : ∀ a b, ContDiff ℝ ∞ fun z : (ℝ × (Fin m → ι → ℝ)) × (Fin d → ℝ) =>
      alongFields (S.X a) (S.X b) (synth e (z.1.2 i)) z.2 := by
    intro a b
    simp only [alongFields_synth (hS.contDiff_X b) he]
    exact hsyn _ (fun l => contDiff_alongField (hS.contDiff_X a)
      (contDiff_alongField (hS.contDiff_X b) (he l))) i
  have ht : ContDiff ℝ ∞ fun z : (ℝ × (Fin m → ι → ℝ)) × (Fin d → ℝ) => z.1.1 :=
    contDiff_fst.fst
  refine ContDiff.mul (ContDiff.add (ContDiff.sum fun a _ => ContDiff.sum fun b _ => ?_) ?_)
    ((he k).comp contDiff_snd)
  · exact ((hS.contDiff_A a b).comp (ht.prodMk (contDiff_snd.prodMk hu))).mul (hww a b)
  · exact (hS.contDiff_f i).comp (ht.prodMk (contDiff_snd.prodMk (hu.prodMk hq)))

/-- The vector field of the projected system on the coefficients. -/
def galerkinField (e : ι → (Fin d → ℝ) → ℝ) (t : ℝ) (c : Fin m → ι → ℝ) : Fin m → ι → ℝ :=
  fun i => coef e (S.rhs t (fun j => synth e (c j)) i)

/-- The vector field of the projected system is continuous. -/
theorem continuous_galerkinField (hS : S.IsAdmissible) {e : ι → (Fin d → ℝ) → ℝ}
    (he : ∀ k, ContDiff ℝ ∞ (e k)) :
    Continuous fun z : ℝ × (Fin m → ι → ℝ) => S.galerkinField e z.1 z.2 := by
  refine continuous_pi fun i => continuous_pi fun k => ?_
  exact continuous_parametric_integral_of_continuous
    (f := fun (z : ℝ × (Fin m → ι → ℝ)) x => S.integrand e i k (z, x))
    (S.contDiff_integrand hS he i k).continuous isCompact_cube

/-- On bounded times and coefficients the vector field of the projected system is Lipschitz. -/
theorem exists_lipschitz_galerkinField (hS : S.IsAdmissible) {e : ι → (Fin d → ℝ) → ℝ}
    (he : ∀ k, ContDiff ℝ ∞ (e k)) (a b r : ℝ) :
    ∃ K ≥ (0 : ℝ), ∀ t ∈ Icc a b, ∀ c ∈ Metric.closedBall 0 r, ∀ c' ∈ Metric.closedBall 0 r,
      ‖S.galerkinField e t c - S.galerkinField e t c'‖ ≤ K * ‖c - c'‖ := by
  set D : Set ((ℝ × (Fin m → ι → ℝ)) × (Fin d → ℝ)) :=
    (Icc a b ×ˢ Metric.closedBall 0 r) ×ˢ cube d with hD
  have hconv : Convex ℝ D :=
    ((convex_Icc a b).prod (convex_closedBall 0 r)).prod (convex_Icc 0 1)
  have hcomp : IsCompact D := (isCompact_Icc.prod (isCompact_closedBall _ _)).prod isCompact_cube
  choose K hK using fun p : Fin m × ι =>
    (S.contDiff_integrand hS he p.1 p.2).contDiffOn.exists_lipschitzOnWith
      (by simp) hconv hcomp
  refine ⟨∑ p, (K p : ℝ) * volume.real (cube d), Finset.sum_nonneg fun p _ => by positivity,
    fun t ht c hc c' hc' => ?_⟩
  have h0 : (0 : ℝ) ≤ (∑ p, (K p : ℝ) * volume.real (cube d)) * ‖c - c'‖ :=
    mul_nonneg (Finset.sum_nonneg fun p _ => by positivity) (norm_nonneg _)
  refine (pi_norm_le_iff_of_nonneg h0).2 fun i => (pi_norm_le_iff_of_nonneg h0).2 fun k => ?_
  simp only [galerkinField, coef, Pi.sub_apply]
  have hint : ∀ w, Continuous fun x => S.integrand e i k ((t, w), x) := fun w =>
    (S.contDiff_integrand hS he i k).continuous.comp (by fun_prop)
  rw [show (∫ x in cube d, S.rhs t (fun j => synth e (c j)) i x * e k x) -
      ∫ x in cube d, S.rhs t (fun j => synth e (c' j)) i x * e k x =
      ∫ x in cube d, (S.integrand e i k ((t, c), x) - S.integrand e i k ((t, c'), x)) from
    (integral_sub ((hint c).continuousOn.integrableOn_compact isCompact_cube)
      ((hint c').continuousOn.integrableOn_compact isCompact_cube)).symm]
  refine (norm_setIntegral_le_of_norm_le_const (μ := volume) isCompact_cube.measure_lt_top
    (C := (K (i, k) : ℝ) * ‖c - c'‖) fun x hx => ?_).trans ?_
  · have := (hK (i, k)).norm_sub_le (x := ((t, c), x)) ⟨⟨ht, hc⟩, hx⟩
      (y := ((t, c'), x)) ⟨⟨ht, hc'⟩, hx⟩
    simpa [Prod.norm_def] using this
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun p => (K p : ℝ) * volume.real (cube d))
        (fun p _ => by positivity) (Finset.mem_univ (i, k))) (norm_nonneg _)

/-- The evolution of an energy along a solution of the projected system. -/
theorem hasDerivWithinAt_sobTuple_galerkin (hS : S.IsAdmissible) {e : ι → (Fin d → ℝ) → ℝ}
    (he : ∀ k, ContDiff ℝ ∞ (e k) ∧ IsPeriodic (e k)) {n : ℕ}
    (hproj : ∀ (c : ι → ℝ) (h : (Fin d → ℝ) → ℝ), IsPeriodic h → ContDiff ℝ ∞ h →
      ip n (synth e c) (synth e (coef e h)) = ip n (synth e c) h)
    {c : ℝ → Fin m → ι → ℝ} {s : Set ℝ} {t : ℝ}
    (hc : HasDerivWithinAt c (S.galerkinField e t (c t)) s t) :
    HasDerivWithinAt (fun r => sobTuple n fun j => synth e (c r j))
      (2 * ∑ i, ip n (synth e (c t i)) (S.rhs t (fun j => synth e (c t j)) i)) s t := by
  refine (hasDerivWithinAt_sobTuple_synth (fun k => (he k).1) n hc).congr_deriv ?_
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  exact hproj (c t i) _
    (S.isPeriodic_rhs hS t (fun j => isPeriodic_synth (fun k => (he k).2) _) i)
    (S.contDiff_rhs hS t (fun j => contDiff_synth (fun k => (he k).1) _) i)

/-- The projected system has a solution whose energy of order `k₀` stays at most `B`. -/
theorem exists_galerkin_solution (hS : S.IsAdmissible) {e : ι → (Fin d → ℝ) → ℝ}
    (he : ∀ k, ContDiff ℝ ∞ (e k) ∧ IsPeriodic (e k))
    (horth : ∀ c, sob 0 (synth e c) = ∑ k, c k ^ 2) {k₀ : ℕ}
    (hproj : ∀ (c : ι → ℝ) (h : (Fin d → ℝ) → ℝ), IsPeriodic h → ContDiff ℝ ∞ h →
      ip k₀ (synth e c) (synth e (coef e h)) = ip k₀ (synth e c) h)
    {a b B C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hbound : ∀ t ∈ Icc a b, ∀ c : Fin m → ι → ℝ,
      sobTuple k₀ (fun j => synth e (c j)) ≤ B + 1 →
      2 * ∑ i, ip k₀ (synth e (c i)) (S.rhs t (fun j => synth e (c j)) i) ≤ C)
    (c₀ : Fin m → ι → ℝ)
    (h₀ : sobTuple k₀ (fun j => synth e (c₀ j)) + C * (b - a) ≤ B) :
    ∃ c : ℝ → Fin m → ι → ℝ, c a = c₀ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt c (S.galerkinField e t (c t)) (Icc a b) t) ∧
      ∀ t ∈ Icc a b, sobTuple k₀ (fun j => synth e (c t j)) ≤ B := by
  set y : (Fin m → ι → ℝ) → ℝ := fun c => sobTuple k₀ fun j => synth e (c j) with hy
  have hy0 : ∀ c i k, c i k ^ 2 ≤ y c := by
    intro c i k
    have h1 : c i k ^ 2 ≤ sob 0 (synth e (c i)) := by
      rw [horth]
      exact Finset.single_le_sum (f := fun l => c i l ^ 2) (fun l _ => sq_nonneg _)
        (Finset.mem_univ k)
    have h2 : sob 0 (synth e (c i)) ≤ sob k₀ (synth e (c i)) :=
      (monotone_nat_of_le_succ fun n => sob_le_succ n _) (Nat.zero_le k₀)
    exact h1.trans (h2.trans (Finset.single_le_sum (f := fun j => sob k₀ (synth e (c j)))
      (fun j _ => sob_nonneg _ _) (Finset.mem_univ i)))
  have hB : 0 ≤ B := le_trans (add_nonneg (Finset.sum_nonneg fun j _ => sob_nonneg _ _)
    (mul_nonneg hC (sub_nonneg.2 hab))) h₀
  -- the coefficients live in the cube of radius `r`; the field is cut off outside
  set r : ℝ := B + 2 with hr
  set cl : (Fin m → ι → ℝ) → Fin m → ι → ℝ := fun c i k => max (-r) (min r (c i k)) with hcl
  have hcl_mem : ∀ c, cl c ∈ Metric.closedBall (0 : Fin m → ι → ℝ) r := by
    intro c
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by linarith)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (by linarith)).2 fun k => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcl_lip : LipschitzWith 1 cl := LipschitzWith.of_dist_le_mul fun c c' => by
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
    simp only [hcl, Pi.sub_apply, Real.norm_eq_abs]
    have h1 : |c i k - c' i k| ≤ ‖c - c'‖ := (norm_le_pi_norm ((c - c') i) k).trans
      (norm_le_pi_norm (c - c') i)
    rw [max_comm (-r) (min r (c i k)), max_comm (-r) (min r (c' i k))]
    refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
    simpa using h1
  -- where the cut-off is positive the projection on the cube is trivial
  have hcl_eq : ∀ c, y (cl c) < B + 1 → cl c = c := by
    intro c hc
    funext i k
    have h1 := hy0 (cl c) i k
    simp only [hcl] at h1 ⊢
    rcases le_total (-r) (c i k) with hlo | hlo
    · rcases le_total (c i k) r with hhi | hhi
      · rw [min_eq_right hhi, max_eq_right hlo]
      · rw [min_eq_left hhi, max_eq_right (by linarith)] at h1
        nlinarith
    · rw [min_eq_right (by linarith), max_eq_left hlo] at h1
      nlinarith
  set θ : (Fin m → ι → ℝ) → ℝ := fun c => max 0 (min 1 (B + 1 - y c)) with hθ
  have hθ01 : ∀ c, 0 ≤ θ c ∧ θ c ≤ 1 := fun c =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  set G : ℝ → (Fin m → ι → ℝ) → Fin m → ι → ℝ :=
    fun t c => θ (cl c) • S.galerkinField e t (cl c) with hG
  obtain ⟨Ky, hKy⟩ := (contDiff_sobTuple_synth (m := m) (fun k => (he k).1) k₀).contDiffOn
    |>.exists_lipschitzOnWith (by simp) (convex_closedBall (0 : Fin m → ι → ℝ) r)
      (isCompact_closedBall _ _)
  obtain ⟨KG, hKG0, hKG⟩ := S.exists_lipschitz_galerkinField hS (fun k => (he k).1) a b r
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).prod
    (isCompact_closedBall (0 : Fin m → ι → ℝ) r) |>.exists_bound_of_continuousOn
      (S.continuous_galerkinField hS fun k => (he k).1).continuousOn
  have hMn : ∀ t ∈ Icc a b, ∀ c, ‖S.galerkinField e t (cl c)‖ ≤ M.toNNReal := fun t ht c =>
    (hM (t, cl c) ⟨ht, hcl_mem c⟩).trans (Real.le_coe_toNNReal M)
  have hlip : ∀ t ∈ Icc a b, LipschitzWith (Ky * M.toNNReal + KG.toNNReal) (G t) := by
    intro t ht
    refine LipschitzWith.of_dist_le_mul fun c c' => ?_
    simp only [dist_eq_norm, hG]
    have hcc : ‖cl c - cl c'‖ ≤ ‖c - c'‖ := by
      simpa [dist_eq_norm] using hcl_lip.dist_le_mul c c'
    have hθl : |θ (cl c) - θ (cl c')| ≤ Ky * ‖c - c'‖ := by
      have h1 : |y (cl c) - y (cl c')| ≤ Ky * ‖cl c - cl c'‖ := by
        simpa [Real.norm_eq_abs] using hKy.norm_sub_le (hcl_mem c) (hcl_mem c')
      simp only [hθ]
      rw [max_comm 0 (min 1 (B + 1 - y (cl c))), max_comm 0 (min 1 (B + 1 - y (cl c')))]
      refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
      rw [sub_self, abs_zero, sub_sub_sub_cancel_left, abs_sub_comm,
        max_eq_right (abs_nonneg (y (cl c) - y (cl c')))]
      exact h1.trans (mul_le_mul_of_nonneg_left hcc Ky.2)
    have hGl := (hKG t ht _ (hcl_mem c) _ (hcl_mem c')).trans
      (mul_le_mul_of_nonneg_left hcc hKG0)
    calc ‖θ (cl c) • S.galerkinField e t (cl c) - θ (cl c') • S.galerkinField e t (cl c')‖
        = ‖(θ (cl c) - θ (cl c')) • S.galerkinField e t (cl c) +
            θ (cl c') • (S.galerkinField e t (cl c) - S.galerkinField e t (cl c'))‖ := by
          rw [sub_smul, smul_sub]; abel_nf
      _ ≤ |θ (cl c) - θ (cl c')| * ‖S.galerkinField e t (cl c)‖ +
            θ (cl c') * ‖S.galerkinField e t (cl c) - S.galerkinField e t (cl c')‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (hθ01 _).1]
      _ ≤ (Ky * ‖c - c'‖) * M.toNNReal + 1 * (KG * ‖c - c'‖) :=
          add_le_add (mul_le_mul hθl (hMn t ht c) (norm_nonneg _) (by positivity))
            (mul_le_mul (hθ01 _).2 hGl (norm_nonneg _) zero_le_one)
      _ = _ := by
          simp only [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hKG0]
          ring
  have hcont : ∀ c, ContinuousOn (G · c) (Icc a b) := fun c => by
    have h := ((S.continuous_galerkinField hS fun k => (he k).1).comp
      (continuous_id.prodMk (continuous_const (y := cl c)))).const_smul (θ (cl c))
    simpa only [hG, Function.comp_def, Pi.smul_def, id_eq] using h.continuousOn
  have hbd : ∀ t ∈ Icc a b, ∀ c, ‖G t c‖ ≤ M.toNNReal := fun t ht c => by
    rw [hG, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hθ01 _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hθ01 _).2).trans (hMn t ht c)
  obtain ⟨c, hca, hc⟩ := exists_solution_of_bounded_lipschitz hab hlip hcont hbd c₀
  -- the energy grows at most linearly
  have hyd : ∀ t ∈ Icc a b, ∃ v ≤ C,
      HasDerivWithinAt (fun s => y (c s)) v (Icc a b) t := by
    intro t ht
    rcases le_or_gt (B + 1) (y (cl (c t))) with hge | hlt
    · refine ⟨0, hC, ?_⟩
      have hz : G t (c t) = 0 := by
        simp only [hG, hθ]
        rw [min_eq_right (by linarith), max_eq_left (by linarith), zero_smul]
      have h0 : HasDerivWithinAt c 0 (Icc a b) t := hz ▸ hc t ht
      refine (hasDerivWithinAt_sobTuple_synth (fun k => (he k).1) k₀ h0).congr_deriv ?_
      have : ∀ f : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ f → ip k₀ f (synth e (0 : ι → ℝ)) = 0 :=
        fun f hf => by simp [ip_synth_right (fun k => (he k).1) (0 : ι → ℝ) k₀ hf]
      simp only [Pi.zero_apply, this _ (contDiff_synth (fun k => (he k).1) _),
        Finset.sum_const_zero, mul_zero]
    · have heq := hcl_eq _ hlt
      rw [heq] at hlt
      refine ⟨θ (c t) * (2 * ∑ i, ip k₀ (synth e (c t i))
        (S.rhs t (fun j => synth e (c t j)) i)), ?_, ?_⟩
      · exact (mul_le_mul_of_nonneg_left (hbound t ht (c t) hlt.le) (hθ01 _).1).trans
          (mul_le_of_le_one_left hC (hθ01 _).2)
      · have h0 : HasDerivWithinAt c (θ (c t) • S.galerkinField e t (c t)) (Icc a b) t := by
          simpa only [hG, heq] using hc t ht
        refine (hasDerivWithinAt_sobTuple_synth (fun k => (he k).1) k₀ h0).congr_deriv ?_
        rw [mul_left_comm, Finset.mul_sum _ _ (θ (c t))]
        refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
        rw [← hproj (c t i) _
            (S.isPeriodic_rhs hS t (fun j => isPeriodic_synth (fun k => (he k).2) _) i)
            (S.contDiff_rhs hS t (fun j => contDiff_synth (fun k => (he k).1) _) i)]
        rw [ip_synth_right (fun k => (he k).1) _ k₀ (contDiff_synth (fun k => (he k).1) _),
          ip_synth_right (fun k => (he k).1) _ k₀ (contDiff_synth (fun k => (he k).1) _),
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by
          simp only [Pi.smul_apply, smul_eq_mul, galerkinField]; ring
  choose! v hv hvd using hyd
  have hlin : ∀ t ∈ Icc a b, y (c t) ≤ B := by
    have hd : ∀ t ∈ Icc a b,
        HasDerivWithinAt (fun s => y (c s) - C * (s - a)) (v t - C) (Icc a b) t := fun t ht =>
      ((hvd t ht).sub (((hasDerivWithinAt_id t (Icc a b)).sub_const a).const_mul C)).congr_deriv
        (by simp)
    have hanti : AntitoneOn (fun s => y (c s) - C * (s - a)) (Icc a b) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
        (fun t ht => (hd t ht).continuousWithinAt) (f' := fun t => v t - C)
        (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
        fun t ht => sub_nonpos.2 (hv t (interior_subset ht))
    intro t ht
    have h1 := hanti (left_mem_Icc.2 hab) ht ht.1
    simp only [sub_self, mul_zero, sub_zero, hca] at h1
    have h2 : C * (t - a) ≤ C * (b - a) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hC
    simp only [hy] at h1 ⊢
    linarith
  refine ⟨c, hca, fun t ht => ?_, hlin⟩
  have hcl1 : cl (c t) = c t := by
    funext i k
    have h1 := hy0 (c t) i k
    have h2 := hlin t ht
    simp only [hcl]
    rw [min_eq_right (by nlinarith), max_eq_right (by nlinarith)]
  have hθ1 : θ (c t) = 1 := by
    have := hlin t ht
    simp only [hθ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  simpa only [hG, hcl1, hθ1, one_smul] using hc t ht

end QuasilinearSystem

end Parabolic
