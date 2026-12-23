import Canon.Lemmas.CobordismLow.Sites.BirthLevels
import Canon.Lemmas.TangleGeneral.AxisFamily
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The smooth tilt which removes the critical points of a span

A family of functions with positive third derivative rises at both ends of a span.  Where its
slope has an inflection in the span, a multiple of the linear function vanishing there is added:
one which is zero as soon as the least slope is well positive and large where it is not.  The
multiple and its product with the inflection are smooth in the parameter, although the inflection
need not exist everywhere.  The tilt adds no critical point in the span, keeps the critical values
between those of the start and leaves none at the end.

## Main definitions

* `TangleGeneral.spanInflection g w`: the inflection.
* `TangleGeneral.spanTiltRate g P Q w`: the added slope.
* `TangleGeneral.spanTilted g P Q`: the tilted functions, at all times.
* `TangleGeneral.IsRisingSpan g P Q`: the hypotheses.

## Main results

* `TangleGeneral.IsRisingSpan.contDiff_spanTilted`: the tilt is smooth.
* `TangleGeneral.IsRisingSpan.deriv_spanTilted_pos`: at the end there is no critical point.
* `TangleGeneral.IsRisingSpan.exists_criticalValues`: the critical values during the tilt.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral

variable {E : Type*}

/-- The zero of the second derivative, and an arbitrary number where there is none. -/
def spanInflection (g : ℝ × E → ℝ) (w : E) : ℝ :=
  Function.invFun (iteratedDeriv 2 fun X ↦ g (X, w)) 0

open Classical in
/-- The added slope: zero without an inflection in the span and where the least slope is above
the harmonic sum of the slopes at the ends, more than its negative where it is not positive. -/
def spanTiltRate (g : ℝ × E → ℝ) (P Q : E → ℝ) (w : E) : ℝ :=
  if iteratedDeriv 2 (fun X ↦ g (X, w)) (P w) < 0 ∧ 0 < iteratedDeriv 2 (fun X ↦ g (X, w)) (Q w)
  then √(1 + deriv (fun X ↦ g (X, w)) (spanInflection g w) ^ 2) * Real.smoothTransition
    (1 - deriv (fun X ↦ g (X, w)) (spanInflection g w) *
      ((deriv (fun X ↦ g (X, w)) (P w) + deriv (fun X ↦ g (X, w)) (Q w)) /
        (deriv (fun X ↦ g (X, w)) (P w) * deriv (fun X ↦ g (X, w)) (Q w))))
  else 0

/-- The functions tilted at the inflection, with the time as last parameter. -/
def spanTilted (g : ℝ × E → ℝ) (P Q : E → ℝ) (z : ℝ × E × ℝ) : ℝ :=
  g (z.1, z.2.1) + z.2.2 * spanTiltRate g P Q z.2.1 * (z.1 - spanInflection g z.2.1)

/-- The tilt starts at the functions. -/
@[simp]
theorem spanTilted_zero (g : ℝ × E → ℝ) (P Q : E → ℝ) (X : ℝ) (w : E) :
    spanTilted g P Q (X, w, 0) = g (X, w) := by
  simp [spanTilted]

/-- The added slope is not negative. -/
theorem spanTiltRate_nonneg (g : ℝ × E → ℝ) (P Q : E → ℝ) (w : E) :
    0 ≤ spanTiltRate g P Q w := by
  unfold spanTiltRate
  split_ifs
  · exact mul_nonneg (Real.sqrt_nonneg _) (Real.smoothTransition.nonneg _)
  · exact le_rfl

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth family of functions with positive third derivative rising at both ends of a span. -/
structure IsRisingSpan (g : ℝ × E → ℝ) (P Q : E → ℝ) : Prop where
  /-- The family is smooth. -/
  smooth : ContDiff ℝ ∞ g
  /-- Its third derivative is positive. -/
  third : ∀ X w, 0 < iteratedDeriv 3 (fun Y ↦ g (Y, w)) X
  /-- The left end moves smoothly. -/
  contDiff_left : ContDiff ℝ ∞ P
  /-- The right end moves smoothly. -/
  contDiff_right : ContDiff ℝ ∞ Q
  /-- The left end comes first. -/
  lt : ∀ w, P w < Q w
  /-- It rises at the left end. -/
  rise_left : ∀ w, 0 < deriv (fun Y ↦ g (Y, w)) (P w)
  /-- It rises at the right end. -/
  rise_right : ∀ w, 0 < deriv (fun Y ↦ g (Y, w)) (Q w)

namespace IsRisingSpan

variable {g : ℝ × E → ℝ} {P Q : E → ℝ} (h : IsRisingSpan g P Q)
include h

/-- Each function is smooth. -/
theorem contDiff_slice (w : E) : ContDiff ℝ ∞ fun X ↦ g (X, w) :=
  h.smooth.comp (contDiff_id.prodMk contDiff_const)

/-- The derivatives along the line are smooth in point and parameter. -/
theorem contDiff_iteratedDeriv (i : ℕ) :
    ContDiff ℝ ∞ fun z : ℝ × E ↦ iteratedDeriv i (fun X ↦ g (X, z.2)) z.1 := by
  have hF : ContDiff ℝ ∞ fun q : (Fin 1 → ℝ) × E ↦ g (q.1 0, q.2) :=
    h.smooth.comp (((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_fst).prodMk contDiff_snd)
  refine contDiffOn_univ.1 ((contDiffOn_iteratedDeriv_axisRestriction (p := (0 : Fin 1))
    isOpen_univ hF.contDiffOn i).congr_mono (fun z _ ↦ ?_) fun z _ ↦ mem_univ _)
  exact congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv i f z.1)
    (funext fun X ↦ by simp [CobordismGeneral.axisRestriction])

/-- The slope is smooth in point and parameter. -/
theorem contDiff_deriv : ContDiff ℝ ∞ fun z : ℝ × E ↦ deriv (fun X ↦ g (X, z.2)) z.1 := by
  simpa [iteratedDeriv_one] using h.contDiff_iteratedDeriv 1

/-- The second derivative increases. -/
theorem strictMono_second (w : E) : StrictMono (iteratedDeriv 2 fun X ↦ g (X, w)) :=
  strictMono_of_deriv_pos fun X ↦ by
    rw [← iteratedDeriv_succ]
    exact h.third X w

/-- The slope is differentiable, with the second derivative as derivative. -/
theorem hasDerivAt_deriv (w : E) (X : ℝ) :
    HasDerivAt (deriv fun Y ↦ g (Y, w)) (iteratedDeriv 2 (fun Y ↦ g (Y, w)) X) X := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (((h.contDiff_slice w).deriv' (n := ∞)).differentiable (by simp) X).hasDerivAt

/-- After a point with second derivative not negative the slope is at least the one there. -/
theorem deriv_le_of_ge {w : E} {a X : ℝ} (ha : 0 ≤ iteratedDeriv 2 (fun Y ↦ g (Y, w)) a)
    (hX : a ≤ X) : deriv (fun Y ↦ g (Y, w)) a ≤ deriv (fun Y ↦ g (Y, w)) X := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici a)
    (fun Y _ ↦ (h.hasDerivAt_deriv w Y).continuousAt.continuousWithinAt)
    (fun Y _ ↦ (h.hasDerivAt_deriv w Y).differentiableAt.differentiableWithinAt)
    (fun Y hY ↦ ?_) self_mem_Ici hX hX
  rw [interior_Ici] at hY
  rw [(h.hasDerivAt_deriv w Y).deriv]
  exact ha.trans ((h.strictMono_second w).monotone hY.le)

/-- Before a point with second derivative not positive the slope is at least the one there. -/
theorem deriv_le_of_le {w : E} {b X : ℝ} (hb : iteratedDeriv 2 (fun Y ↦ g (Y, w)) b ≤ 0)
    (hX : X ≤ b) : deriv (fun Y ↦ g (Y, w)) b ≤ deriv (fun Y ↦ g (Y, w)) X := by
  refine antitoneOn_of_deriv_nonpos (convex_Iic b)
    (fun Y _ ↦ (h.hasDerivAt_deriv w Y).continuousAt.continuousWithinAt)
    (fun Y _ ↦ (h.hasDerivAt_deriv w Y).differentiableAt.differentiableWithinAt)
    (fun Y hY ↦ ?_) hX self_mem_Iic hX
  rw [interior_Iic] at hY
  rw [(h.hasDerivAt_deriv w Y).deriv]
  exact ((h.strictMono_second w).monotone hY.le).trans hb

/-- A zero of the second derivative is the inflection. -/
theorem spanInflection_eq {w : E} {X : ℝ} (hX : iteratedDeriv 2 (fun Y ↦ g (Y, w)) X = 0) :
    spanInflection g w = X := by
  unfold spanInflection
  rw [← hX]
  exact Function.leftInverse_invFun (h.strictMono_second w).injective X

/-- With a change of sign of the second derivative in the span the inflection is in it. -/
theorem spanInflection_spec {w : E}
    (hw : iteratedDeriv 2 (fun X ↦ g (X, w)) (P w) < 0 ∧
      0 < iteratedDeriv 2 (fun X ↦ g (X, w)) (Q w)) :
    spanInflection g w ∈ Ioo (P w) (Q w) ∧
      iteratedDeriv 2 (fun X ↦ g (X, w)) (spanInflection g w) = 0 := by
  obtain ⟨c, hc, e⟩ := intermediate_value_Ioo (h.lt w).le
    (((h.contDiff_iteratedDeriv 2).comp
      (contDiff_id.prodMk contDiff_const)).continuous (n := ∞)).continuousOn
    (show (0 : ℝ) ∈ Ioo _ _ from hw)
  rw [h.spanInflection_eq e]
  exact ⟨hc, e⟩

/-- At the inflection the slope is least. -/
theorem deriv_spanInflection_le {w : E}
    (hw : iteratedDeriv 2 (fun X ↦ g (X, w)) (P w) < 0 ∧
      0 < iteratedDeriv 2 (fun X ↦ g (X, w)) (Q w)) (X : ℝ) :
    deriv (fun Y ↦ g (Y, w)) (spanInflection g w) ≤ deriv (fun Y ↦ g (Y, w)) X := by
  rcases le_total (spanInflection g w) X with hX | hX
  · exact h.deriv_le_of_ge (h.spanInflection_spec hw).2.ge hX
  · exact h.deriv_le_of_le (h.spanInflection_spec hw).2.le hX

/-- Without such a change the slope is least at an end, so above the harmonic sum. -/
theorem lt_deriv_of_not {w : E}
    (hw : ¬(iteratedDeriv 2 (fun X ↦ g (X, w)) (P w) < 0 ∧
      0 < iteratedDeriv 2 (fun X ↦ g (X, w)) (Q w))) {X : ℝ} (hX : X ∈ Icc (P w) (Q w)) :
    deriv (fun Y ↦ g (Y, w)) (P w) * deriv (fun Y ↦ g (Y, w)) (Q w) /
        (deriv (fun Y ↦ g (Y, w)) (P w) + deriv (fun Y ↦ g (Y, w)) (Q w)) <
      deriv (fun Y ↦ g (Y, w)) X := by
  have hA := h.rise_left w
  have hB := h.rise_right w
  rw [div_lt_iff₀ (add_pos hA hB)]
  rcases not_and_or.1 hw with hP | hQ
  · nlinarith [h.deriv_le_of_ge (not_lt.1 hP) hX.1]
  · nlinarith [h.deriv_le_of_le (not_lt.1 hQ) hX.2]

variable [FiniteDimensional ℝ E]

/-- The inflection is smooth where it is in the span. -/
theorem contDiffAt_spanInflection {w : E}
    (hw : iteratedDeriv 2 (fun X ↦ g (X, w)) (P w) < 0 ∧
      0 < iteratedDeriv 2 (fun X ↦ g (X, w)) (Q w)) :
    ContDiffAt ℝ ∞ (spanInflection g) w := by
  let F : (Fin 1 → ℝ) × E → ℝ := fun q ↦ g (q.1 0, q.2)
  have hF : ContDiff ℝ ∞ F :=
    h.smooth.comp (((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_fst).prodMk contDiff_snd)
  have e : ∀ t, CobordismGeneral.axisRestriction (fun y ↦ F (y, t)) (0 : Fin 1) =
      fun X ↦ g (X, t) := fun t ↦ funext fun X ↦ by simp [F, CobordismGeneral.axisRestriction]
  obtain ⟨θ, η, c, -, hη, hc, -, hball, hzero⟩ := exists_inflectionSection (p := (0 : Fin 1))
    isOpen_univ hF.contDiffOn (X := spanInflection g w) (s := w) (mem_univ _)
    (by rw [e]; exact (h.spanInflection_spec hw).2) (by rw [e]; exact (h.third _ _).ne')
  refine (hc.contDiffAt (Metric.ball_mem_nhds w hη)).congr_of_eventuallyEq
    (eventually_of_mem (Metric.ball_mem_nhds w hη) fun t ht ↦ h.spanInflection_eq ?_)
  have := (hzero t ht _ (hball t ht)).2.2.2 rfl
  rwa [e] at this

omit [FiniteDimensional ℝ E] in
/-- Near a parameter without inflection in the span nothing is added. -/
theorem eventually_spanTiltRate_eq_zero {w : E}
    (hw : ¬(iteratedDeriv 2 (fun X ↦ g (X, w)) (P w) < 0 ∧
      0 < iteratedDeriv 2 (fun X ↦ g (X, w)) (Q w))) :
    ∀ᶠ v in 𝓝 w, spanTiltRate g P Q v = 0 := by
  have hd := h.contDiff_deriv.continuous
  have hA : Continuous fun v ↦ deriv (fun Y ↦ g (Y, v)) (P v) :=
    hd.comp (h.contDiff_left.continuous.prodMk continuous_id)
  have hB : Continuous fun v ↦ deriv (fun Y ↦ g (Y, v)) (Q v) :=
    hd.comp (h.contDiff_right.continuous.prodMk continuous_id)
  let pt : E × ℝ → ℝ := fun z ↦ P z.1 + z.2 * (Q z.1 - P z.1)
  have hpt : Continuous pt := by
    have := h.contDiff_left.continuous
    have := h.contDiff_right.continuous
    fun_prop
  have key : ∀ᶠ v in 𝓝 w, ∀ t ∈ Icc (0 : ℝ) 1,
      deriv (fun Y ↦ g (Y, v)) (P v) * deriv (fun Y ↦ g (Y, v)) (Q v) /
          (deriv (fun Y ↦ g (Y, v)) (P v) + deriv (fun Y ↦ g (Y, v)) (Q v)) <
        deriv (fun Y ↦ g (Y, v)) (pt (v, t)) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht ↦ ?_
    refine ContinuousAt.eventually_lt (ContinuousAt.div ?_ ?_ ?_) ?_ (h.lt_deriv_of_not hw ?_)
    · exact ((hA.comp continuous_fst).mul (hB.comp continuous_fst)).continuousAt
    · exact ((hA.comp continuous_fst).add (hB.comp continuous_fst)).continuousAt
    · exact (add_pos (h.rise_left _) (h.rise_right _)).ne'
    · exact (hd.comp (hpt.prodMk continuous_fst)).continuousAt
    · constructor <;> simp only [pt] <;> nlinarith [h.lt w, ht.1, ht.2]
  filter_upwards [key] with v hv
  unfold spanTiltRate
  split_ifs with hU
  · obtain ⟨⟨hc₁, hc₂⟩, -⟩ := h.spanInflection_spec hU
    have hlen := sub_pos.2 (h.lt v)
    have ht := hv ((spanInflection g v - P v) / (Q v - P v))
      ⟨div_nonneg (by linarith) hlen.le, (div_le_one hlen).2 (by linarith)⟩
    simp only [pt, div_mul_cancel₀ _ hlen.ne', add_sub_cancel] at ht
    have hA' := h.rise_left v
    have hB' := h.rise_right v
    rw [div_lt_iff₀ (add_pos hA' hB')] at ht
    rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
    rw [sub_nonpos, mul_div, one_le_div (mul_pos hA' hB')]
    exact ht.le
  · rfl

/-- The added slope, times a smooth function of parameter and inflection, is smooth. -/
theorem contDiff_spanTiltRate_mul {F : E × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ fun w ↦ spanTiltRate g P Q w * F (w, spanInflection g w) := by
  refine contDiff_iff_contDiffAt.2 fun w ↦ ?_
  by_cases hw : iteratedDeriv 2 (fun X ↦ g (X, w)) (P w) < 0 ∧
      0 < iteratedDeriv 2 (fun X ↦ g (X, w)) (Q w)
  · have hc := h.contDiffAt_spanInflection hw
    have hd2 := h.contDiff_iteratedDeriv 2
    have hopen : ∀ᶠ v in 𝓝 w, iteratedDeriv 2 (fun X ↦ g (X, v)) (P v) < 0 ∧
        0 < iteratedDeriv 2 (fun X ↦ g (X, v)) (Q v) :=
      (((hd2.continuous.comp (h.contDiff_left.continuous.prodMk continuous_id)).continuousAt
        ).eventually_lt continuousAt_const hw.1).and
      (continuousAt_const.eventually_lt ((hd2.continuous.comp
        (h.contDiff_right.continuous.prodMk continuous_id)).continuousAt) hw.2)
    have hA : ContDiff ℝ ∞ fun v ↦ deriv (fun Y ↦ g (Y, v)) (P v) :=
      h.contDiff_deriv.comp (h.contDiff_left.prodMk contDiff_id)
    have hB : ContDiff ℝ ∞ fun v ↦ deriv (fun Y ↦ g (Y, v)) (Q v) :=
      h.contDiff_deriv.comp (h.contDiff_right.prodMk contDiff_id)
    have hD : ContDiffAt ℝ ∞ (fun v ↦ deriv (fun Y ↦ g (Y, v)) (spanInflection g v)) w :=
      h.contDiff_deriv.contDiffAt.comp w (hc.prodMk contDiffAt_id)
    refine (((((contDiffAt_const (c := (1 : ℝ))).add (hD.pow 2)).sqrt
      (by positivity : (0 : ℝ) < 1 + _ ^ 2).ne').mul
      (Real.smoothTransition.contDiff.contDiffAt.comp w ((contDiffAt_const (c := (1 : ℝ))).sub
        (hD.mul
        ((hA.contDiffAt.add hB.contDiffAt).div (hA.contDiffAt.mul hB.contDiffAt)
          (mul_pos (h.rise_left w) (h.rise_right w)).ne'))))).mul
      (hF.contDiffAt.comp w (contDiffAt_id.prodMk hc))).congr_of_eventuallyEq ?_
    filter_upwards [hopen] with v hv
    simp only [spanTiltRate, if_pos hv]
    rfl
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h.eventually_spanTiltRate_eq_zero hw] with v hv
    rw [hv, zero_mul]

/-- The added slope is smooth. -/
theorem contDiff_spanTiltRate : ContDiff ℝ ∞ (spanTiltRate g P Q) := by
  simpa using h.contDiff_spanTiltRate_mul (F := fun _ ↦ 1) contDiff_const

/-- **The tilt is smooth.** -/
theorem contDiff_spanTilted : ContDiff ℝ ∞ (spanTilted g P Q) := by
  have hr : ContDiff ℝ ∞ fun z : ℝ × E × ℝ ↦
      z.2.2 * (spanTiltRate g P Q z.2.1 * z.1 -
        spanTiltRate g P Q z.2.1 * spanInflection g z.2.1) :=
    (contDiff_snd.comp contDiff_snd).mul
      (((h.contDiff_spanTiltRate.comp (contDiff_fst.comp contDiff_snd)).mul contDiff_fst).sub
        ((h.contDiff_spanTiltRate_mul (F := Prod.snd) contDiff_snd).comp
          (contDiff_fst.comp contDiff_snd)))
  convert (h.smooth.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).add hr using 1
  funext z
  simp only [spanTilted, Function.comp_apply]
  ring

omit [FiniteDimensional ℝ E]

/-- The slope of the tilt. -/
theorem deriv_spanTilted (X τ : ℝ) (w : E) :
    deriv (fun Y ↦ spanTilted g P Q (Y, w, τ)) X =
      deriv (fun Y ↦ g (Y, w)) X + τ * spanTiltRate g P Q w := by
  refine ((((h.contDiff_slice w).differentiable (by simp) X).hasDerivAt).fun_add
    (((hasDerivAt_id X).sub_const (spanInflection g w)).const_mul
      (τ * spanTiltRate g P Q w))).deriv.trans ?_
  ring

/-- The second and higher derivatives stay. -/
theorem iteratedDeriv_spanTilted (j : ℕ) (X τ : ℝ) (w : E) :
    iteratedDeriv (j + 2) (fun Y ↦ spanTilted g P Q (Y, w, τ)) X =
      iteratedDeriv (j + 2) (fun Y ↦ g (Y, w)) X := by
  rw [iteratedDeriv_succ', funext fun Y ↦ h.deriv_spanTilted Y τ w, iteratedDeriv_succ',
    deriv_add_const', ← iteratedDeriv_succ', ← iteratedDeriv_succ']

/-- Outside the span the tilt moves away from it. -/
theorem spanTilted_le_of_le {X τ : ℝ} {w : E} (hτ : 0 ≤ τ) (hX : X ≤ P w) :
    spanTilted g P Q (X, w, τ) ≤ g (X, w) := by
  rw [spanTilted, add_le_iff_nonpos_right]
  refine mul_nonpos_iff.2 ?_
  by_cases hw : iteratedDeriv 2 (fun X ↦ g (X, w)) (P w) < 0 ∧
      0 < iteratedDeriv 2 (fun X ↦ g (X, w)) (Q w)
  · have := (h.spanInflection_spec hw).1.1
    exact Or.inl ⟨mul_nonneg hτ (spanTiltRate_nonneg g P Q w), by linarith⟩
  · simp [spanTiltRate, if_neg hw, le_total]

/-- Outside the span the tilt moves away from it. -/
theorem le_spanTilted_of_ge {X τ : ℝ} {w : E} (hτ : 0 ≤ τ) (hX : Q w ≤ X) :
    g (X, w) ≤ spanTilted g P Q (X, w, τ) := by
  rw [spanTilted, le_add_iff_nonneg_right]
  by_cases hw : iteratedDeriv 2 (fun X ↦ g (X, w)) (P w) < 0 ∧
      0 < iteratedDeriv 2 (fun X ↦ g (X, w)) (Q w)
  · have := (h.spanInflection_spec hw).1.2
    exact mul_nonneg (mul_nonneg hτ (spanTiltRate_nonneg g P Q w)) (by linarith)
  · simp [spanTiltRate, if_neg hw]

/-- **At the end there is no critical point in the span.** -/
theorem deriv_spanTilted_pos {X : ℝ} {w : E} (hX : X ∈ Icc (P w) (Q w)) :
    0 < deriv (fun Y ↦ spanTilted g P Q (Y, w, 1)) X := by
  rw [h.deriv_spanTilted, one_mul]
  have hA := h.rise_left w
  have hB := h.rise_right w
  by_cases hw : iteratedDeriv 2 (fun X ↦ g (X, w)) (P w) < 0 ∧
      0 < iteratedDeriv 2 (fun X ↦ g (X, w)) (Q w)
  · have hc := h.deriv_spanInflection_le hw X
    rcases lt_or_ge 0 (deriv (fun Y ↦ g (Y, w)) (spanInflection g w)) with hd | hd
    · linarith [spanTiltRate_nonneg g P Q w]
    · have hb : spanTiltRate g P Q w =
          √(1 + deriv (fun Y ↦ g (Y, w)) (spanInflection g w) ^ 2) := by
        simp only [spanTiltRate, if_pos hw]
        rw [Real.smoothTransition.one_of_one_le, mul_one]
        rw [le_sub_self_iff]
        exact mul_nonpos_of_nonpos_of_nonneg hd (by positivity)
      have hlt : -deriv (fun Y ↦ g (Y, w)) (spanInflection g w) <
          √(1 + deriv (fun Y ↦ g (Y, w)) (spanInflection g w) ^ 2) :=
        (Real.lt_sqrt (by linarith)).2 (by nlinarith)
      linarith
  · have h₁ := h.lt_deriv_of_not hw hX
    have h₂ : 0 < deriv (fun Y ↦ g (Y, w)) (P w) * deriv (fun Y ↦ g (Y, w)) (Q w) /
        (deriv (fun Y ↦ g (Y, w)) (P w) + deriv (fun Y ↦ g (Y, w)) (Q w)) := by positivity
    linarith [spanTiltRate_nonneg g P Q w]

/-- **The critical values during the tilt** lie between critical values of the start. -/
theorem exists_criticalValues {X τ : ℝ} {w : E} (hτ : 0 ≤ τ) (hX : X ∈ Icc (P w) (Q w))
    (hd : deriv (fun Y ↦ spanTilted g P Q (Y, w, τ)) X ≤ 0) :
    X ∈ Ioo (P w) (Q w) ∧ ∃ c₁ c₂, P w < c₁ ∧ c₁ ≤ c₂ ∧ c₂ < Q w ∧
      deriv (fun Y ↦ g (Y, w)) c₁ = 0 ∧ deriv (fun Y ↦ g (Y, w)) c₂ = 0 ∧
        spanTilted g P Q (X, w, τ) ∈ Icc (g (c₂, w)) (g (c₁, w)) := by
  rw [h.deriv_spanTilted] at hd
  have hs : 0 ≤ τ * spanTiltRate g P Q w := mul_nonneg hτ (spanTiltRate_nonneg g P Q w)
  by_cases hw : iteratedDeriv 2 (fun X ↦ g (X, w)) (P w) < 0 ∧
      0 < iteratedDeriv 2 (fun X ↦ g (X, w)) (Q w)
  · exact CobordismLow.Sites.exists_criticalValues_tilt
      ((h.contDiff_slice w).of_le (WithTop.coe_le_coe.2 le_top)) (fun Y ↦ h.third Y w)
      (Ioo_subset_Icc_self (h.spanInflection_spec hw).1)
      (fun Y _ ↦ h.deriv_spanInflection_le hw Y) (h.rise_left w) (h.rise_right w) hs hX hd
  · have hA := h.rise_left w
    have hB := h.rise_right w
    have h₁ := h.lt_deriv_of_not hw hX
    have h₂ : 0 < deriv (fun Y ↦ g (Y, w)) (P w) * deriv (fun Y ↦ g (Y, w)) (Q w) /
        (deriv (fun Y ↦ g (Y, w)) (P w) + deriv (fun Y ↦ g (Y, w)) (Q w)) := by positivity
    linarith

/-- Where the start only rises, so does every stage. -/
theorem deriv_spanTilted_pos_of_pos {X τ : ℝ} {w : E} (hτ : 0 ≤ τ)
    (hX : 0 < deriv (fun Y ↦ g (Y, w)) X) :
    0 < deriv (fun Y ↦ spanTilted g P Q (Y, w, τ)) X := by
  rw [h.deriv_spanTilted]
  exact add_pos_of_pos_of_nonneg hX (mul_nonneg hτ (spanTiltRate_nonneg g P Q w))

end IsRisingSpan

end TangleGeneral
