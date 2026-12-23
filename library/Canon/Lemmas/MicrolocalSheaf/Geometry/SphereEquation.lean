/-
Points of a perturbed sphere in a prescribed direction, and smooth dependence of fixed points.
-/
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Points of a perturbed sphere in a prescribed direction

For small `h : ℝ` and `e : E`, the equation `w = e + a • u`, `‖w‖ ^ 2 = 1 + h`, `0 < a`, with
`u` a unit vector, has the root `MicrolocalSheaf.radialRoot h e u`.  When `h` and `e` depend on
`w` with small Lipschitz constants this is a contraction, and fixed points of smooth families of
contractions depend smoothly on the parameters.

## Main statements

* `MicrolocalSheaf.eq_radialStep`: uniqueness of the positive root.
* `MicrolocalSheaf.existsUnique_radialStep_eq`: the perturbed equation has one solution.
* `MicrolocalSheaf.contDiffOn_of_eq_of_lipschitz`: fixed points of a smooth family of
  contractions form a smooth function.
-/

open Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal

noncomputable section

namespace MicrolocalSheaf

section Root

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radicand in the positive root of `‖e + a • u‖ ^ 2 = 1 + h`. -/
def radialRadicand (h : ℝ) (e u : E) : ℝ := 1 + h - ‖e‖ ^ 2 + ⟪e, u⟫ ^ 2

/-- The positive root `a` of `‖e + a • u‖ ^ 2 = 1 + h`, for a unit vector `u`. -/
def radialRoot (h : ℝ) (e u : E) : ℝ := -⟪e, u⟫ + √(radialRadicand h e u)

/-- The point `e + a • u` with `a` the positive root. -/
def radialStep (h : ℝ) (e u : E) : E := e + radialRoot h e u • u

variable {h h' : ℝ} {e e' u : E}

/-- The inner product with a unit vector is bounded by the norm. -/
theorem abs_inner_le_of_norm_eq_one (hu : ‖u‖ = 1) : |⟪e, u⟫| ≤ ‖e‖ := by
  simpa [hu] using abs_real_inner_le_norm e u

/-- The radicand stays away from zero for small data. -/
theorem one_half_le_radialRadicand (hh : |h| ≤ 1 / 4) (he : ‖e‖ ≤ 1 / 4) :
    1 / 2 ≤ radialRadicand h e u := by
  have h1 : ‖e‖ ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg e) he 2
  have h2 := neg_abs_le h
  unfold radialRadicand
  nlinarith [sq_nonneg ⟪e, u⟫]

/-- The root is at least `2/5` for small data. -/
theorem two_fifths_le_radialRoot (hu : ‖u‖ = 1) (hh : |h| ≤ 1 / 4) (he : ‖e‖ ≤ 1 / 4) :
    2 / 5 ≤ radialRoot h e u := by
  have h1 := one_half_le_radialRadicand (u := u) hh he
  have h2 : 13 / 20 ≤ √(radialRadicand h e u) := Real.le_sqrt_of_sq_le (by linarith)
  have h3 := (abs_le.1 ((abs_inner_le_of_norm_eq_one hu).trans he)).2
  unfold radialRoot
  linarith

/-- The step lies on the sphere of radius squared `1 + h`. -/
theorem norm_radialStep_sq (hu : ‖u‖ = 1) (hh : |h| ≤ 1 / 4) (he : ‖e‖ ≤ 1 / 4) :
    ‖radialStep h e u‖ ^ 2 = 1 + h := by
  have h1 := one_half_le_radialRadicand (u := u) hh he
  have h2 : √(radialRadicand h e u) ^ 2 = radialRadicand h e u := Real.sq_sqrt (by linarith)
  rw [radialStep, norm_add_sq_real, norm_smul, real_inner_smul_right, hu, mul_one,
    Real.norm_eq_abs, sq_abs]
  unfold radialRoot
  rw [radialRadicand] at h2 ⊢
  linarith [h2]

/-- A positive multiple of `u` that puts `e` on the sphere is the root. -/
theorem eq_radialStep {a : ℝ} {w : E} (hu : ‖u‖ = 1) (hh : |h| ≤ 1 / 4) (he : ‖e‖ ≤ 1 / 4)
    (ha : 0 < a) (hw : w = e + a • u) (hn : ‖w‖ ^ 2 = 1 + h) :
    a = radialRoot h e u ∧ w = radialStep h e u := by
  have key : a = radialRoot h e u := by
    have h1 := one_half_le_radialRadicand (u := u) hh he
    have h2 : √(radialRadicand h e u) ^ 2 = radialRadicand h e u := Real.sq_sqrt (by linarith)
    have h3 : 13 / 20 ≤ √(radialRadicand h e u) := Real.le_sqrt_of_sq_le (by linarith)
    have h4 := (abs_le.1 ((abs_inner_le_of_norm_eq_one hu).trans he)).1
    rw [hw, norm_add_sq_real, norm_smul, real_inner_smul_right, hu, mul_one,
      Real.norm_eq_abs, sq_abs] at hn
    have h5 : (a + ⟪e, u⟫) ^ 2 = √(radialRadicand h e u) ^ 2 := by
      rw [h2, radialRadicand]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h5 with h6 | h6
    · unfold radialRoot; linarith
    · linarith
  exact ⟨key, by rw [hw, radialStep, key]⟩

/-- The step depends in a Lipschitz way on the data. -/
theorem norm_radialStep_sub_le (hu : ‖u‖ = 1) (hh : |h| ≤ 1 / 4) (he : ‖e‖ ≤ 1 / 4)
    (hh' : |h'| ≤ 1 / 4) (he' : ‖e'‖ ≤ 1 / 4) :
    ‖radialStep h e u - radialStep h' e' u‖ ≤ 3 * (|h - h'| + ‖e - e'‖) := by
  have hb : |⟪e, u⟫ - ⟪e', u⟫| ≤ ‖e - e'‖ := by
    rw [← inner_sub_left]; exact abs_inner_le_of_norm_eq_one hu
  have hb1 := (abs_inner_le_of_norm_eq_one (e := e) hu).trans he
  have hb2 := (abs_inner_le_of_norm_eq_one (e := e') hu).trans he'
  have hr : |radialRadicand h e u - radialRadicand h' e' u| ≤ |h - h'| + ‖e - e'‖ := by
    have h1 : |‖e‖ ^ 2 - ‖e'‖ ^ 2| ≤ ‖e - e'‖ / 2 := by
      have h3 := abs_norm_sub_norm_le e e'
      have h4 : |‖e‖ + ‖e'‖| ≤ 1 / 2 := by
        rw [abs_of_nonneg (by positivity)]; linarith
      rw [sq_sub_sq, abs_mul]
      nlinarith [abs_nonneg (‖e‖ - ‖e'‖)]
    have h2 : |⟪e, u⟫ ^ 2 - ⟪e', u⟫ ^ 2| ≤ ‖e - e'‖ / 2 := by
      have h4 : |⟪e, u⟫ + ⟪e', u⟫| ≤ 1 / 2 := (abs_add_le _ _).trans (by linarith)
      rw [sq_sub_sq, abs_mul]
      nlinarith [abs_nonneg (⟪e, u⟫ - ⟪e', u⟫)]
    have h5 : radialRadicand h e u - radialRadicand h' e' u =
        (h - h') + (-(‖e‖ ^ 2 - ‖e'‖ ^ 2) + (⟪e, u⟫ ^ 2 - ⟪e', u⟫ ^ 2)) := by
      unfold radialRadicand; ring
    rw [h5]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans ?_))
    rw [abs_neg]; linarith
  have hs : |√(radialRadicand h e u) - √(radialRadicand h' e' u)| ≤ |h - h'| + ‖e - e'‖ := by
    have h1 := one_half_le_radialRadicand (u := u) hh he
    have h2 := one_half_le_radialRadicand (u := u) hh' he'
    have s1 : 1 / 2 ≤ √(radialRadicand h e u) := Real.le_sqrt_of_sq_le (by linarith)
    have s2 : 1 / 2 ≤ √(radialRadicand h' e' u) := Real.le_sqrt_of_sq_le (by linarith)
    have h3 : (√(radialRadicand h e u) - √(radialRadicand h' e' u)) *
        (√(radialRadicand h e u) + √(radialRadicand h' e' u)) =
        radialRadicand h e u - radialRadicand h' e' u := by
      have e1 := Real.mul_self_sqrt (show (0 : ℝ) ≤ radialRadicand h e u by linarith)
      have e2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ radialRadicand h' e' u by linarith)
      linear_combination e1 - e2
    rw [← h3, abs_mul] at hr
    have h4 : 1 ≤ |√(radialRadicand h e u) + √(radialRadicand h' e' u)| := by
      rw [abs_of_nonneg (by positivity)]; linarith
    nlinarith [abs_nonneg (√(radialRadicand h e u) - √(radialRadicand h' e' u))]
  have hroot : |radialRoot h e u - radialRoot h' e' u| ≤ |h - h'| + 2 * ‖e - e'‖ := by
    have h5 : radialRoot h e u - radialRoot h' e' u = -(⟪e, u⟫ - ⟪e', u⟫) +
        (√(radialRadicand h e u) - √(radialRadicand h' e' u)) := by
      unfold radialRoot; ring
    rw [h5]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]; linarith
  have h6 : radialStep h e u - radialStep h' e' u =
      (e - e') + (radialRoot h e u - radialRoot h' e' u) • u := by
    unfold radialStep; module
  rw [h6]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, hu, mul_one, Real.norm_eq_abs]
  nlinarith [abs_nonneg (h - h'), norm_nonneg (e - e')]

/-- With data depending on the point with small Lipschitz constants, the step is a contraction. -/
theorem lipschitzWith_radialStep {f : E → ℝ} {g : E → E} (hu : ‖u‖ = 1)
    (hf : ∀ w, |f w| ≤ 1 / 4) (hg : ∀ w, ‖g w‖ ≤ 1 / 4)
    (hf' : LipschitzWith (1 / 20) f) (hg' : LipschitzWith (1 / 20) g) :
    LipschitzWith (1 / 2) fun w => radialStep (f w) (g w) u := by
  refine LipschitzWith.of_dist_le_mul fun w w' => ?_
  rw [dist_eq_norm]
  refine (norm_radialStep_sub_le hu (hf w) (hg w) (hf w') (hg w')).trans ?_
  have h1 := hf'.dist_le_mul w w'
  have h2 := hg'.dist_le_mul w w'
  simp only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat] at h1 h2 ⊢
  nlinarith [norm_nonneg (w - w')]

/-- A contracting radial equation has exactly one solution. -/
theorem existsUnique_radialStep_eq [CompleteSpace E] {f : E → ℝ} {g : E → E} (hu : ‖u‖ = 1)
    (hf : ∀ w, |f w| ≤ 1 / 4) (hg : ∀ w, ‖g w‖ ≤ 1 / 4)
    (hf' : LipschitzWith (1 / 20) f) (hg' : LipschitzWith (1 / 20) g) :
    ∃! w, radialStep (f w) (g w) u = w := by
  have hc : ContractingWith (1 / 2) fun w => radialStep (f w) (g w) u :=
    ⟨by norm_num, lipschitzWith_radialStep hu hf hg hf' hg'⟩
  exact ⟨ContractingWith.fixedPoint _ hc, hc.fixedPoint_isFixedPt,
    fun w hw => hc.fixedPoint_unique hw⟩

end Root

section FixedPoint

variable {Q W : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- Fixed points of a smooth family of contractions depend smoothly on the parameter. -/
theorem contDiffOn_of_eq_of_lipschitz {s : Set Q} (hs : IsOpen s) {T : Q → W → W} {f : Q → W}
    {k : ℝ≥0} (hk : k < 1)
    (hT : ContDiffOn ℝ ∞ (fun v : Q × W => T v.1 v.2) (s ×ˢ Set.univ))
    (hL : ∀ q ∈ s, LipschitzWith k (T q)) (hf : ∀ q ∈ s, T q (f q) = f q) :
    ContDiffOn ℝ ∞ f s := by
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  have hTv : ContDiffAt ℝ ∞ (fun v : Q × W => T v.1 v.2) (q, f q) :=
    hT.contDiffAt (prod_mem_nhds (hs.mem_nhds hq) univ_mem)
  have hk' : (0 : ℝ) < 1 - k := by
    have : (k : ℝ) < 1 := by exact_mod_cast hk
    linarith
  -- continuity of `f` at `q`
  have hfc : ContinuousAt f q := by
    have hc : Tendsto (fun q' => ‖T q' (f q) - T q (f q)‖ / (1 - k)) (𝓝 q) (𝓝 0) := by
      have h1 : ContinuousAt (fun q' => T q' (f q)) q :=
        hTv.continuousAt.comp (f := fun q' => (q', f q))
          (continuousAt_id.prodMk continuousAt_const)
      simpa using ((h1.sub (continuousAt_const (y := T q (f q)))).norm.div_const (1 - (k : ℝ))).tendsto
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hc
    filter_upwards [hs.mem_nhds hq] with q' hq'
    have h1 : ‖f q' - f q‖ ≤ k * ‖f q' - f q‖ + ‖T q' (f q) - T q (f q)‖ := by
      calc ‖f q' - f q‖ = ‖(T q' (f q') - T q' (f q)) + (T q' (f q) - T q (f q))‖ := by
            rw [hf q' hq', hf q hq]; abel_nf
        _ ≤ _ := (norm_add_le _ _).trans
            (add_le_add ((hL q' hq').norm_sub_le _ _) le_rfl)
    rw [le_div_iff₀ hk']
    linarith
  -- the implicit equation and its partial derivative
  set G : Q × W → W := fun v => v.2 - T v.1 v.2 with hG
  have hGc : ContDiffAt ℝ ∞ G (q, f q) := contDiffAt_snd.sub hTv
  have hTw : ContDiffAt ℝ ∞ (T q) (f q) := hTv.comp (f q) (contDiffAt_const.prodMk contDiffAt_id)
  have hn : ‖fderiv ℝ (T q) (f q)‖ ≤ k := norm_fderiv_le_of_lipschitz ℝ (hL q hq)
  have hpart : (fderiv ℝ G (q, f q)).comp (.inr ℝ Q W) =
      ContinuousLinearMap.id ℝ W - fderiv ℝ (T q) (f q) := by
    have h1 : HasFDerivAt (fun w => G (q, w))
        ((fderiv ℝ G (q, f q)).comp (.inr ℝ Q W)) (f q) :=
      ((hGc.differentiableAt (by simp)).hasFDerivAt).comp (f q) (hasFDerivAt_prodMk_right q (f q))
    have h2 : HasFDerivAt (fun w => G (q, w))
        (ContinuousLinearMap.id ℝ W - fderiv ℝ (T q) (f q)) (f q) :=
      (hasFDerivAt_id (f q)).sub (hTw.differentiableAt (by simp)).hasFDerivAt
    exact h1.unique h2
  have hinv : ((fderiv ℝ G (q, f q)).comp (.inr ℝ Q W)).IsInvertible := by
    have hlt : ‖fderiv ℝ (T q) (f q)‖ < 1 := lt_of_le_of_lt hn (by exact_mod_cast hk)
    obtain ⟨v, hv⟩ : IsUnit (1 - fderiv ℝ (T q) (f q)) := (Units.oneSub _ hlt).isUnit
    rw [hpart]
    exact ⟨ContinuousLinearEquiv.ofUnit v, hv⟩
  have hψ := hGc.contDiffAt_implicitFunction (by simp) hinv
  refine hψ.congr_of_eventuallyEq ?_
  have h3 : Tendsto (fun q' => (q', f q')) (𝓝 q) (𝓝 (q, f q)) :=
    (continuousAt_id.prodMk hfc).tendsto
  filter_upwards [h3.eventually (hGc.eventually_apply_eq_iff_implicitFunction (by simp) hinv),
    hs.mem_nhds hq] with q' h4 hq'
  exact (h4.1 (by simp [hG, hf q' hq', hf q hq])).symm

end FixedPoint

end MicrolocalSheaf
