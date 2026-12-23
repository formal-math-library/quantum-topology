/-
Two close admissible arcs are joined by monotone moves.
-/
import Canon.Lemmas.Skein.Homotopy.ArcMove
import Canon.Lemmas.Skein.Homotopy.GenericNodes
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Hybrids of two close arcs

Let `a` and `b` be admissible arcs of `ℝ³` which meet only at equal parameters, and suppose that
the window is cut by a grid of step `h` into subwindows on each of which both arcs advance in
the direction of one linear functional, at a rate which is large against the distance of the two
arcs divided by `h`.  Then `a` and `b` are joined by a chain of monotone moves
(`Skein.Homotopy.exists_pos_forall_reflTransGen_isMonotoneMove`).

The chain consists of the *hybrids* of `a` and `b`: the `i`-th hybrid is `b` to the left of the
`i`-th grid point and `a` to its right, with a smooth transition in a short zone about the grid
point.  In the zone the hybrid is perturbed by a generic small cubic polynomial, so that it misses
the two arcs and the set to be avoided; it advances in the direction of the functionals of the
two adjacent subwindows, so that it is an embedded arc, and two consecutive hybrids differ by a
monotone move.

## Main definitions and results

* `Skein.Homotopy.step`: a smooth step from `1` to `0` about a parameter.
* `Skein.Homotopy.arcHybrid`: the hybrid of two arcs with a polynomial perturbation in the zone.
* `Skein.Homotopy.exists_isAdmissibleArc_arcHybrid`: a generic small perturbation makes a hybrid
  admissible.
* `Skein.Homotopy.exists_pos_forall_reflTransGen_isMonotoneMove`: close arcs are joined by
  monotone moves.
-/

open Set Filter Topology MeasureTheory

open scoped ContDiff

noncomputable section

namespace Skein.Homotopy

/-! ### The smooth step -/

/-- A smooth step about the parameter `t`: a function with values in `[0, 1]` which is `1` up to
`t - δ` and `0` from `t + δ` on. -/
def step (t δ s : ℝ) : ℝ :=
  Real.smoothTransition ((t + δ - s) / (2 * δ))

/-- The step is smooth. -/
theorem contDiff_step (t δ : ℝ) : ContDiff ℝ ∞ (step t δ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

/-- The step is nonnegative. -/
theorem step_nonneg (t δ s : ℝ) : 0 ≤ step t δ s :=
  Real.smoothTransition.nonneg _

/-- The step is at most one. -/
theorem step_le_one (t δ s : ℝ) : step t δ s ≤ 1 :=
  Real.smoothTransition.le_one _

/-- To the left of the zone the step is one. -/
theorem step_eq_one {t δ s : ℝ} (hδ : 0 < δ) (hs : s ≤ t - δ) : step t δ s = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- To the right of the zone the step is zero. -/
theorem step_eq_zero {t δ s : ℝ} (hδ : 0 < δ) (hs : t + δ ≤ s) : step t δ s = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- In the zone and to its left the step is positive. -/
theorem step_pos {t δ s : ℝ} (hδ : 0 < δ) (hs : s < t + δ) : 0 < step t δ s :=
  Real.smoothTransition.pos_of_pos (div_pos (by linarith) (by linarith))

/-- In the zone and to its right the step is less than one. -/
theorem step_lt_one {t δ s : ℝ} (hδ : 0 < δ) (hs : t - δ < s) : step t δ s < 1 := by
  refine Real.smoothTransition.lt_one_of_lt_one ?_
  rw [div_lt_one (by linarith)]
  linarith

/-- The derivative of `Real.smoothTransition` is bounded. -/
theorem exists_forall_abs_deriv_smoothTransition_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x, |deriv Real.smoothTransition x| ≤ C := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hC x hx).trans (le_max_left _ _)
  · have h0 : deriv Real.smoothTransition x = 0 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · have h1 : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
        rw [h1.deriv_eq, deriv_const]
      · have h1 : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
          filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
          exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
        rw [h1.deriv_eq, deriv_const]
    rw [h0, abs_zero]
    exact le_trans zero_le_one (le_max_right _ _)

/-- The derivative of the step is bounded by a bound of the derivative of
`Real.smoothTransition` divided by the width of the zone. -/
theorem abs_deriv_step_le {C : ℝ} (hC : ∀ x, |deriv Real.smoothTransition x| ≤ C) (t : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : |deriv (step t δ) s| ≤ C / (2 * δ) := by
  have h1 : HasDerivAt (fun s : ℝ => (t + δ - s) / (2 * δ)) (-1 / (2 * δ)) s := by
    have h2 : HasDerivAt (fun s : ℝ => t + δ - s) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (t + δ)
    exact h2.div_const _
  have h3 : HasDerivAt (step t δ)
      (deriv Real.smoothTransition ((t + δ - s) / (2 * δ)) * (-1 / (2 * δ))) s :=
    (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt).comp s h1
  rw [h3.deriv, abs_mul, abs_div, abs_neg, abs_one, abs_of_pos (by linarith : (0 : ℝ) < 2 * δ),
    mul_one_div]
  exact div_le_div_of_nonneg_right (hC _) (by linarith)

/-- To the left of the zone the derivative of the step vanishes. -/
theorem deriv_step_of_le {t δ s : ℝ} (hδ : 0 < δ) (hs : s ≤ t - δ) : deriv (step t δ) s = 0 := by
  refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
  rw [step_eq_one hδ hs]
  exact step_le_one _ _ _

/-- To the right of the zone the derivative of the step vanishes. -/
theorem deriv_step_of_ge {t δ s : ℝ} (hδ : 0 < δ) (hs : t + δ ≤ s) : deriv (step t δ) s = 0 := by
  refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
  rw [step_eq_zero hδ hs]
  exact step_nonneg _ _ _

/-! ### Hybrids -/

/-- The **hybrid** of the arcs `a` and `b` about the parameter `t`: the arc `b` up to `t - δ`, the
arc `a` from `t + δ` on, and in the zone between them the blend of the two arcs by the step, plus
the cubic polynomial curve with coefficients `w` times a weight which is positive exactly in the
zone. -/
def arcHybrid (a b : ℝ → EuclideanSpace ℝ (Fin 3)) (t δ : ℝ) (w : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  a s + step t δ s • (b s - a s) + (step t δ s * (1 - step t δ s)) • Generic.poly w s

variable {a b : ℝ → EuclideanSpace ℝ (Fin 3)} {t δ s : ℝ}

/-- To the left of the zone the hybrid is the arc `b`. -/
theorem arcHybrid_of_le (hδ : 0 < δ) (w : Fin 4 → EuclideanSpace ℝ (Fin 3)) (hs : s ≤ t - δ) :
    arcHybrid a b t δ w s = b s := by
  simp [arcHybrid, step_eq_one hδ hs]

/-- To the right of the zone the hybrid is the arc `a`. -/
theorem arcHybrid_of_ge (hδ : 0 < δ) (w : Fin 4 → EuclideanSpace ℝ (Fin 3)) (hs : t + δ ≤ s) :
    arcHybrid a b t δ w s = a s := by
  simp [arcHybrid, step_eq_zero hδ hs]

/-- Where the two arcs agree, the unperturbed hybrid agrees with them. -/
theorem arcHybrid_zero_of_eq (t δ : ℝ) (h : b s = a s) : arcHybrid a b t δ 0 s = a s := by
  simp [arcHybrid, h, Generic.poly]

/-- The weight of the perturbation does not vanish in the zone. -/
theorem step_mul_one_sub_step_ne_zero (hδ : 0 < δ) (h1 : t - δ < s) (h2 : s < t + δ) :
    step t δ s * (1 - step t δ s) ≠ 0 :=
  mul_ne_zero (step_pos hδ h2).ne' (sub_pos.2 (step_lt_one hδ h1)).ne'

/-- The velocity of a hybrid. -/
theorem hasDerivAt_arcHybrid (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) (t δ : ℝ)
    (w : Fin 4 → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    HasDerivAt (arcHybrid a b t δ w)
      (deriv a s + (step t δ s • (deriv b s - deriv a s) + deriv (step t δ) s • (b s - a s)) +
        ((step t δ s * (1 - step t δ s)) • Generic.dpoly w s +
          (deriv (step t δ) s * (1 - step t δ s) + step t δ s * -deriv (step t δ) s) •
            Generic.poly w s)) s := by
  have hσ : HasDerivAt (step t δ) (deriv (step t δ) s) s :=
    ((contDiff_step t δ).differentiable (by simp) s).hasDerivAt
  have h1 := (ha s).hasDerivAt
  have h2 := (hb s).hasDerivAt
  have h3 := hσ.smul (h2.sub h1)
  have h4 := hσ.mul (hσ.const_sub 1)
  have h5 := h4.smul (Generic.hasDerivAt_poly w s)
  exact (h1.add h3).add h5

/-- To the left of the zone the velocity of the hybrid is the velocity of the arc `b`. -/
theorem deriv_arcHybrid_of_le (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) (hδ : 0 < δ)
    (w : Fin 4 → EuclideanSpace ℝ (Fin 3)) (hs : s ≤ t - δ) :
    deriv (arcHybrid a b t δ w) s = deriv b s := by
  rw [(hasDerivAt_arcHybrid ha hb t δ w s).deriv, deriv_step_of_le hδ hs, step_eq_one hδ hs]
  simp

/-- To the right of the zone the velocity of the hybrid is the velocity of the arc `a`. -/
theorem deriv_arcHybrid_of_ge (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) (hδ : 0 < δ)
    (w : Fin 4 → EuclideanSpace ℝ (Fin 3)) (hs : t + δ ≤ s) :
    deriv (arcHybrid a b t δ w) s = deriv a s := by
  rw [(hasDerivAt_arcHybrid ha hb t δ w s).deriv, deriv_step_of_ge hδ hs, step_eq_zero hδ hs]
  simp

/-- The velocity of a hybrid is continuous in the perturbation and the parameter together. -/
theorem continuous_deriv_arcHybrid (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (t δ : ℝ) :
    Continuous fun z : (Fin 4 → EuclideanSpace ℝ (Fin 3)) × ℝ =>
      deriv (arcHybrid a b t δ z.1) z.2 := by
  have h : (fun z : (Fin 4 → EuclideanSpace ℝ (Fin 3)) × ℝ => deriv (arcHybrid a b t δ z.1) z.2) =
      fun z =>
      deriv a z.2 + (step t δ z.2 • (deriv b z.2 - deriv a z.2) +
        deriv (step t δ) z.2 • (b z.2 - a z.2)) +
      ((step t δ z.2 * (1 - step t δ z.2)) • Generic.dpoly z.1 z.2 +
        (deriv (step t δ) z.2 * (1 - step t δ z.2) + step t δ z.2 * -deriv (step t δ) z.2) •
          Generic.poly z.1 z.2) :=
    funext fun z => (hasDerivAt_arcHybrid (ha.differentiable (by simp))
      (hb.differentiable (by simp)) t δ z.1 z.2).deriv
  rw [h]
  have hda : Continuous fun z : (Fin 4 → EuclideanSpace ℝ (Fin 3)) × ℝ => deriv a z.2 :=
    (ha.continuous_deriv (by simp)).comp continuous_snd
  have hdb : Continuous fun z : (Fin 4 → EuclideanSpace ℝ (Fin 3)) × ℝ => deriv b z.2 :=
    (hb.continuous_deriv (by simp)).comp continuous_snd
  have ha0 : Continuous fun z : (Fin 4 → EuclideanSpace ℝ (Fin 3)) × ℝ => a z.2 :=
    ha.continuous.comp continuous_snd
  have hb0 : Continuous fun z : (Fin 4 → EuclideanSpace ℝ (Fin 3)) × ℝ => b z.2 :=
    hb.continuous.comp continuous_snd
  have hσ : Continuous fun z : (Fin 4 → EuclideanSpace ℝ (Fin 3)) × ℝ => step t δ z.2 :=
    (contDiff_step t δ).continuous.comp continuous_snd
  have hdσ : Continuous fun z : (Fin 4 → EuclideanSpace ℝ (Fin 3)) × ℝ => deriv (step t δ) z.2 :=
    ((contDiff_step t δ).continuous_deriv (by simp)).comp continuous_snd
  have hp : Continuous fun z : (Fin 4 → EuclideanSpace ℝ (Fin 3)) × ℝ => Generic.poly z.1 z.2 :=
    (Generic.contDiff_poly (n := 0)).continuous
  have hdp : Continuous fun z : (Fin 4 → EuclideanSpace ℝ (Fin 3)) × ℝ => Generic.dpoly z.1 z.2 :=
    (Generic.contDiff_dpoly (n := 0)).continuous
  exact (hda.add ((hσ.smul (hdb.sub hda)).add (hdσ.smul (hb0.sub ha0)))).add
    (((hσ.mul (continuous_const.sub hσ)).smul hdp).add
      (((hdσ.mul (continuous_const.sub hσ)).add (hσ.mul hdσ.neg)).smul hp))

/-- **The unperturbed hybrid advances.**  Where both arcs advance in the direction of the linear
functional `ℓ` at rate at least `μ`, and `μ` is large against the distance of the two arcs
divided by the width of the zone, the unperturbed hybrid advances in the direction of `ℓ`. -/
theorem apply_deriv_arcHybrid_zero_pos {C : ℝ} (hC : ∀ x, |deriv Real.smoothTransition x| ≤ C)
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) (t : ℝ) (hδ : 0 < δ)
    (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    {μ : ℝ} (h1 : μ ≤ ℓ (deriv a s)) (h2 : μ ≤ ℓ (deriv b s))
    (h3 : C / (2 * δ) * (‖ℓ‖ * ‖b s - a s‖) < μ) : 0 < ℓ (deriv (arcHybrid a b t δ 0) s) := by
  have hp : Generic.poly (0 : Fin 4 → EuclideanSpace ℝ (Fin 3)) s = 0 := by simp [Generic.poly]
  have hdp : Generic.dpoly (0 : Fin 4 → EuclideanSpace ℝ (Fin 3)) s = 0 := by simp [Generic.dpoly]
  rw [(hasDerivAt_arcHybrid ha hb t δ 0 s).deriv, hp, hdp, smul_zero, smul_zero, add_zero, add_zero,
    map_add, map_add, map_smul, map_smul, map_sub, smul_eq_mul, smul_eq_mul]
  have e0 := step_nonneg t δ s
  have e1 := step_le_one t δ s
  have e2 : |deriv (step t δ) s * ℓ (b s - a s)| ≤ C / (2 * δ) * (‖ℓ‖ * ‖b s - a s‖) := by
    rw [abs_mul]
    exact mul_le_mul (abs_deriv_step_le hC t hδ s) (ℓ.le_opNorm _) (abs_nonneg _)
      ((abs_nonneg _).trans (abs_deriv_step_le hC t hδ s))
  have e3 := neg_le_of_abs_le e2
  nlinarith [mul_nonneg (sub_nonneg.2 e1) (sub_nonneg.2 h1), mul_nonneg e0 (sub_nonneg.2 h2)]

/-! ### Generic hybrids -/

/-- **A generic small perturbation makes the hybrid admissible.**  Let `a` and `b` be admissible
arcs which meet only at equal parameters, with a zone inside the inner window, and let the
unperturbed hybrid advance in the direction of `ℓ₁` on the compact set `K₁` and in the direction of
`ℓ₂` on the compact set `K₂`.  Then for a suitable perturbation the hybrid is an admissible arc
which still advances in these directions on these sets. -/
theorem exists_isAdmissibleArc_arcHybrid {m r₁ r : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin 3)}
    {T : Set (EuclideanSpace ℝ (Fin 3))} {q : ℕ}
    (Y : Fin q → ℝ → EuclideanSpace ℝ (Fin 3)) (O : Fin q → Set ℝ) (hO : ∀ j, IsOpen (O j))
    (hY : ∀ j, ContDiffOn ℝ 1 (Y j) (O j)) (hT : T ⊆ ⋃ j, Y j '' O j)
    (ha : IsAdmissibleArc m r₁ r α T a) (hb : IsAdmissibleArc m r₁ r α T b)
    (hab : ∀ s s', |s - m| < r → |s' - m| < r → b s = a s' → s = s') (hδ : 0 < δ)
    (h1 : m - r₁ ≤ t - δ) (h2 : t + δ ≤ m + r₁) {K₁ K₂ : Set ℝ} (hK₁ : IsCompact K₁)
    (hK₂ : IsCompact K₂) (ℓ₁ ℓ₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (hℓ₁ : ∀ s ∈ K₁, 0 < ℓ₁ (deriv (arcHybrid a b t δ 0) s))
    (hℓ₂ : ∀ s ∈ K₂, 0 < ℓ₂ (deriv (arcHybrid a b t δ 0) s)) :
    ∃ w, IsAdmissibleArc m r₁ r α T (arcHybrid a b t δ w) ∧
      (∀ s ∈ K₁, 0 < ℓ₁ (deriv (arcHybrid a b t δ w) s)) ∧
      ∀ s ∈ K₂, 0 < ℓ₂ (deriv (arcHybrid a b t δ w) s) := by
  set base : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => a s + step t δ s • (b s - a s) with hbase
  set ρ : ℝ → ℝ := fun s => step t δ s * (1 - step t δ s) with hρ
  have hbs : ContDiff ℝ ∞ base :=
    ha.contDiff.add ((contDiff_step t δ).smul (hb.contDiff.sub ha.contDiff))
  have hρs : ContDiff ℝ ∞ ρ := (contDiff_step t δ).mul (contDiff_const.sub (contDiff_step t δ))
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hda := ha.contDiff.differentiable (by simp)
  have hdb := hb.contDiff.differentiable (by simp)
  -- the generic conditions
  have g1 := Generic.ae_deriv_curve_ne_zero (volume : Measure (Fin 4 → EuclideanSpace ℝ (Fin 3)))
    (hbs.of_le (WithTop.coe_le_coe.2 le_top)) (hρs.of_le (WithTop.coe_le_coe.2 le_top))
    (by rw [hdim]; norm_num)
  have g2 := Generic.ae_curve_ne (volume : Measure (Fin 4 → EuclideanSpace ℝ (Fin 3)))
    (hbs.of_le (WithTop.coe_le_coe.2 le_top)) (hρs.of_le (WithTop.coe_le_coe.2 le_top))
    (by rw [hdim]; norm_num)
  have g3 := Generic.ae_curve_ne_curve (volume : Measure (Fin 4 → EuclideanSpace ℝ (Fin 3)))
    (hbs.of_le (WithTop.coe_le_coe.2 le_top)) (hρs.of_le (WithTop.coe_le_coe.2 le_top))
    isOpen_univ (ha.contDiff.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn
    (by rw [hdim]; norm_num)
  have g4 := Generic.ae_curve_ne_curve (volume : Measure (Fin 4 → EuclideanSpace ℝ (Fin 3)))
    (hbs.of_le (WithTop.coe_le_coe.2 le_top)) (hρs.of_le (WithTop.coe_le_coe.2 le_top))
    isOpen_univ (hb.contDiff.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn
    (by rw [hdim]; norm_num)
  have g5 : ∀ᵐ w ∂(volume : Measure (Fin 4 → EuclideanSpace ℝ (Fin 3))), ∀ j : Fin q,
      ∀ s t' : ℝ, ρ s ≠ 0 →
      t' ∈ O j → base s + ρ s • Generic.poly w s ≠ Y j t' :=
    ae_all_iff.2 fun j => Generic.ae_curve_ne_curve _ (hbs.of_le (WithTop.coe_le_coe.2 le_top))
      (hρs.of_le (WithTop.coe_le_coe.2 le_top)) (hO j) (hY j) (by rw [hdim]; norm_num)
  -- the open conditions
  have n1 : ∀ᶠ w in 𝓝 (0 : Fin 4 → EuclideanSpace ℝ (Fin 3)), ∀ s ∈ K₁,
      0 < ℓ₁ (deriv (arcHybrid a b t δ w) s) := by
    refine hK₁.eventually_forall_of_forall_eventually fun s hs => ?_
    have hc : Continuous fun z : (Fin 4 → EuclideanSpace ℝ (Fin 3)) × ℝ =>
        ℓ₁ (deriv (arcHybrid a b t δ z.1) z.2) :=
      ℓ₁.continuous.comp (continuous_deriv_arcHybrid ha.contDiff hb.contDiff t δ)
    exact hc.continuousAt.eventually (lt_mem_nhds (hℓ₁ s hs))
  have n2 : ∀ᶠ w in 𝓝 (0 : Fin 4 → EuclideanSpace ℝ (Fin 3)), ∀ s ∈ K₂,
      0 < ℓ₂ (deriv (arcHybrid a b t δ w) s) := by
    refine hK₂.eventually_forall_of_forall_eventually fun s hs => ?_
    have hc : Continuous fun z : (Fin 4 → EuclideanSpace ℝ (Fin 3)) × ℝ =>
        ℓ₂ (deriv (arcHybrid a b t δ z.1) z.2) :=
      ℓ₂.continuous.comp (continuous_deriv_arcHybrid ha.contDiff hb.contDiff t δ)
    exact hc.continuousAt.eventually (lt_mem_nhds (hℓ₂ s hs))
  obtain ⟨V, hVn, hVo, h0V⟩ := mem_nhds_iff.1 (n1.and n2)
  obtain ⟨w, ⟨hw1, hw2, hw3, hw4, hw5⟩, hwV⟩ :=
    (Measure.dense_of_ae (g1.and (g2.and (g3.and (g4.and g5))))).exists_mem_open hVo ⟨0, h0V⟩
  obtain ⟨hn1, hn2⟩ := hVn hwV
  have hHs : ContDiff ℝ ∞ (arcHybrid a b t δ w) := by
    have h4 : ContDiff ℝ ∞ fun s : ℝ => Generic.poly w s :=
      (Generic.contDiff_poly (V := EuclideanSpace ℝ (Fin 3))).comp (f := fun s : ℝ => (w, s))
        (contDiff_const.prodMk contDiff_id)
    exact hbs.add (hρs.smul h4)
  -- every parameter is to the left of the zone, to its right, or in it
  have hcase : ∀ s, (s ≤ t - δ ∧ arcHybrid a b t δ w s = b s) ∨
      (t + δ ≤ s ∧ arcHybrid a b t δ w s = a s) ∨ ρ s ≠ 0 := by
    intro s
    rcases le_or_gt s (t - δ) with h | h
    · exact Or.inl ⟨h, arcHybrid_of_le hδ w h⟩
    · rcases le_or_gt (t + δ) s with h' | h'
      · exact Or.inr (Or.inl ⟨h', arcHybrid_of_ge hδ w h'⟩)
      · exact Or.inr (Or.inr (step_mul_one_sub_step_ne_zero hδ h h'))
  refine ⟨w, ⟨hHs, ?_, ?_, ?_, ?_⟩, hn1, hn2⟩
  · -- off the inner window
    intro s hs
    rcases le_abs'.1 hs with h | h
    · rw [arcHybrid_of_le hδ w (by linarith), hb.eq_of_le s hs]
    · rw [arcHybrid_of_ge hδ w (by linarith), ha.eq_of_le s hs]
  · -- immersed
    intro s hs
    rcases le_or_gt s (t - δ) with h | h
    · rw [deriv_arcHybrid_of_le hda hdb hδ w h]
      exact hb.deriv_ne s hs
    · rcases le_or_gt (t + δ) s with h' | h'
      · rw [deriv_arcHybrid_of_ge hda hdb hδ w h']
        exact ha.deriv_ne s hs
      · exact hw1 s (step_mul_one_sub_step_ne_zero hδ h h')
  · -- injective
    intro s hs s' hs' hss'
    rw [Metric.mem_ball, Real.dist_eq] at hs hs'
    rcases hcase s with ⟨-, e⟩ | ⟨-, e⟩ | h <;> rcases hcase s' with ⟨-, e'⟩ | ⟨-, e'⟩ | h'
    · rw [e, e'] at hss'
      exact hb.injOn (by rwa [Metric.mem_ball, Real.dist_eq])
        (by rwa [Metric.mem_ball, Real.dist_eq]) hss'
    · rw [e, e'] at hss'
      exact hab s s' hs hs' hss'
    · rw [e] at hss'
      exact absurd hss'.symm (hw4 s' s h' (mem_univ _))
    · rw [e, e'] at hss'
      exact (hab s' s hs' hs hss'.symm).symm
    · rw [e, e'] at hss'
      exact ha.injOn (by rwa [Metric.mem_ball, Real.dist_eq])
        (by rwa [Metric.mem_ball, Real.dist_eq]) hss'
    · rw [e] at hss'
      exact absurd hss'.symm (hw3 s' s h' (mem_univ _))
    · rw [e'] at hss'
      exact absurd hss' (hw4 s s' h (mem_univ _))
    · rw [e'] at hss'
      exact absurd hss' (hw3 s s' h (mem_univ _))
    · by_contra hne
      exact hw2 s s' h h' hne hss'
  · -- off the set to be missed
    intro s hs hmem
    rcases hcase s with ⟨-, e⟩ | ⟨-, e⟩ | h
    · rw [e] at hmem
      exact hb.notMem s hs hmem
    · rw [e] at hmem
      exact ha.notMem s hs hmem
    · obtain ⟨j, t', ht', e⟩ := mem_iUnion.1 (hT hmem)
      exact hw5 j s t' h ht' e.symm

/-! ### The chain of hybrids -/

/-- **Close arcs are joined by monotone moves.**  There is a constant `C` with the following
property.  Let `a` and `b` be admissible arcs which meet only at equal parameters, and let a grid
`t₀, t₀ + h, …, t₀ + p h` in the inner window be such that `b` is `a` up to a quarter step after
the first grid point and from a quarter step before the last grid point on, and such that on each
subwindow from half a step before a grid point to half a step after the next one both arcs advance
in the direction of a linear functional `ℓ` at a rate `μ` with `C / h * (‖ℓ‖ * ‖b s - a s‖) < μ`.
Then `a` and `b` are joined by a chain of monotone moves. -/
theorem exists_pos_forall_reflTransGen_isMonotoneMove :
    ∃ C : ℝ, 0 < C ∧ ∀ {m r₁ r : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin 3)}
      {T : Set (EuclideanSpace ℝ (Fin 3))} {q : ℕ} (Y : Fin q → ℝ → EuclideanSpace ℝ (Fin 3))
      (O : Fin q → Set ℝ), (∀ j, IsOpen (O j)) → (∀ j, ContDiffOn ℝ 1 (Y j) (O j)) →
      T ⊆ ⋃ j, Y j '' O j → ∀ {a b : ℝ → EuclideanSpace ℝ (Fin 3)}, IsAdmissibleArc m r₁ r α T a →
      IsAdmissibleArc m r₁ r α T b →
      (∀ s s', |s - m| < r → |s' - m| < r → b s = a s' → s = s') →
      ∀ (p : ℕ) (t₀ h : ℝ), 0 < h → 0 < p → m - r₁ ≤ t₀ → t₀ + p * h ≤ m + r₁ →
      m - r ≤ t₀ - h / 2 → t₀ + p * h + h / 2 ≤ m + r →
      (∀ s, s ≤ t₀ + h / 4 ∨ t₀ + p * h - h / 4 ≤ s → b s = a s) →
      (∀ i < p, ∃ (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (μ : ℝ),
        ∀ s ∈ Icc (t₀ + i * h - h / 2) (t₀ + (i + 1) * h + h / 2),
          μ ≤ ℓ (deriv a s) ∧ μ ≤ ℓ (deriv b s) ∧ C / h * (‖ℓ‖ * ‖b s - a s‖) < μ) →
      Relation.ReflTransGen (IsMonotoneMove m r₁ r α T) a b := by
  obtain ⟨C₀, hC₀, hC⟩ := exists_forall_abs_deriv_smoothTransition_le
  refine ⟨2 * C₀, by positivity, ?_⟩
  intro m r₁ r α T q Y O hO hY hT a b ha hb hab p t₀ h hh hp h1 h2 h3 h4 hends hmono
  choose! ℓ μ hℓ using hmono
  have hδ : 0 < h / 4 := by positivity
  have hda := ha.contDiff.differentiable (by simp)
  have hdb := hb.contDiff.differentiable (by simp)
  -- the unperturbed hybrids advance on the subwindows
  have hpos0 : ∀ i < p, ∀ t : ℝ, ∀ s ∈ Icc (t₀ + i * h - h / 2) (t₀ + (i + 1) * h + h / 2),
      0 < ℓ i (deriv (arcHybrid a b t (h / 4) 0) s) := by
    intro i hi t s hs
    obtain ⟨e1, e2, e3⟩ := hℓ i hi s hs
    refine apply_deriv_arcHybrid_zero_pos hC hda hdb t hδ (ℓ i) e1 e2 ?_
    have e4 : C₀ / (2 * (h / 4)) = 2 * C₀ / h := by
      field_simp
      ring
    rw [e4]
    exact e3
  -- the first hybrid is `a`, the last one is `b`
  have efirst : arcHybrid a b (t₀ + (0 : ℕ) * h) (h / 4) 0 = a := by
    funext s
    rcases le_or_gt s (t₀ + h / 4) with hs | hs
    · exact arcHybrid_zero_of_eq _ _ (hends s (Or.inl hs))
    · exact arcHybrid_of_ge hδ 0 (by push_cast; linarith)
  have elast : arcHybrid a b (t₀ + p * h) (h / 4) 0 = b := by
    funext s
    rcases le_or_gt s (t₀ + p * h - h / 4) with hs | hs
    · exact arcHybrid_of_le hδ 0 hs
    · rw [arcHybrid_zero_of_eq _ _ (hends s (Or.inr hs.le)), hends s (Or.inr hs.le)]
  have hgrid : ∀ i : ℕ, i ≤ p → (i : ℝ) * h ≤ p * h := fun i hi =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hh.le
  have hgrid0 : ∀ i : ℕ, 0 ≤ (i : ℝ) * h := fun i => mul_nonneg (Nat.cast_nonneg i) hh.le
  -- the perturbations
  have key : ∀ i ≤ p, ∃ w : Fin 4 → EuclideanSpace ℝ (Fin 3), (i = 0 → w = 0) ∧ (i = p → w = 0) ∧
      IsAdmissibleArc m r₁ r α T (arcHybrid a b (t₀ + i * h) (h / 4) w) ∧
      (i < p → ∀ s ∈ Icc (t₀ + i * h - h / 2) (t₀ + (i + 1) * h + h / 2),
        0 < ℓ i (deriv (arcHybrid a b (t₀ + i * h) (h / 4) w) s)) ∧
      ∀ k, k + 1 = i → ∀ s ∈ Icc (t₀ + k * h - h / 2) (t₀ + (k + 1) * h + h / 2),
        0 < ℓ k (deriv (arcHybrid a b (t₀ + i * h) (h / 4) w) s) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · refine ⟨0, fun _ => rfl, fun _ => rfl, ?_, fun hi' s hs => hpos0 0 hi' _ s hs,
        fun k hk => absurd hk (Nat.succ_ne_zero k)⟩
      rw [efirst]
      exact ha
    · rcases eq_or_lt_of_le hi with rfl | hip
      · refine ⟨0, fun _ => rfl, fun _ => rfl, ?_, fun hi' => absurd hi' (lt_irrefl _),
          fun k hk s hs => hpos0 k (by omega) _ s hs⟩
        rw [elast]
        exact hb
      · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        have hk1 := hgrid0 (k + 1)
        have hk2 := hgrid (k + 1) hi
        have hk3 : h ≤ ((k + 1 : ℕ) : ℝ) * h := by
          push_cast
          nlinarith [hgrid0 k]
        have hk4 : ((k + 1 : ℕ) : ℝ) * h + h ≤ p * h := by
          have := hgrid (k + 1 + 1) hip
          push_cast at this ⊢
          linarith
        obtain ⟨w, hw, hw1, hw2⟩ := exists_isAdmissibleArc_arcHybrid Y O hO hY hT ha hb hab
          (t := t₀ + ((k + 1 : ℕ) : ℝ) * h) hδ (by linarith) (by linarith)
          isCompact_Icc isCompact_Icc (ℓ k) (ℓ (k + 1)) (hpos0 k (by omega) _)
          (hpos0 (k + 1) hip _)
        refine ⟨w, fun h0 => absurd h0 (Nat.succ_ne_zero k), fun h0 => absurd h0 hip.ne, hw,
          fun _ => hw2, ?_⟩
        intro k' hk'
        obtain rfl : k' = k := by omega
        exact hw1
  choose! w hw0 hwp hwA hwB hwC using key
  -- the chain
  have chain : ∀ i ≤ p, Relation.ReflTransGen (IsMonotoneMove m r₁ r α T) a
      (arcHybrid a b (t₀ + i * h) (h / 4) (w i)) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [hw0 0 (Nat.zero_le _) rfl, efirst]
    | succ i ih =>
      intro hi
      have hi1 := hgrid0 i
      have hi2 := hgrid (i + 1) hi
      push_cast at hi2
      refine (ih (by omega)).tail ⟨hwA i (by omega), hwA (i + 1) hi, t₀ + i * h + h / 2,
        3 * h / 4, h, ℓ i, by positivity, by linarith, ?_, ?_, ?_, ?_⟩
      · intro s hs
        rw [abs_lt] at hs ⊢
        constructor <;> linarith [hs.1, hs.2]
      · intro s hs
        rcases le_abs'.1 hs with hs' | hs'
        · rw [arcHybrid_of_le hδ _ (by push_cast; linarith), arcHybrid_of_le hδ _ (by linarith)]
        · rw [arcHybrid_of_ge hδ _ (by push_cast; linarith), arcHybrid_of_ge hδ _ (by linarith)]
      · intro s hs
        rw [abs_lt] at hs
        exact hwB i (by omega) (by omega) s ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · intro s hs
        rw [abs_lt] at hs
        exact hwC (i + 1) hi i rfl s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hfin := chain p le_rfl
  rwa [hwp p le_rfl rfl, elast] at hfin

end Skein.Homotopy
