/-
A loop at a marked point is moved to one which leaves the point along two straight segments.
-/
import Canon.Lemmas.Skein.EdgeClass.Germ
import Canon.Lemmas.Skein.EdgeClass.LoopCurve
import Canon.Lemmas.Skein.MullerExchange.LoopExchange
import Canon.Lemmas.Surface.IdealTriangulation.SmoothInverse
import Canon.Lemmas.Manifold.Orientation.Descent
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Straightening a loop at a marked point

Let a loop leave a marked point `p` by two germs, the first at smaller slopes than the second.
Turning the two germs about `p` at each small distance, the first to the slope `-(√2 - 1)` and
the second to `√2 - 1`, moves the loop through loops, and a change of the parameter makes the two
ends straight segments `x₁ = ∓ x₀` in a scaled chart.

## Main results

* `Skein.EdgeClass.bendCurve`: the loop with its two germs turned;
* `Skein.EdgeClass.exists_isStandardLoop`: the straight loop, with the same classes.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.EdgeClass

open HalfPlaneBand Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The amount of the turn at the distance `r`: `1` up to `5 δ`, `0` from `7 δ` on. -/
def turnAmount (δ r : ℝ) : ℝ := smoothTransition ((7 * δ - r) / (2 * δ))

/-- The slope of the turned germ. -/
def turnedSlope (q : ℝ → EuclideanSpace ℝ (Fin 2)) (σ δ l t : ℝ) : ℝ :=
  (1 - smoothTransition l * turnAmount δ (radius q t)) * HalfPolar.slope (q t) +
    smoothTransition l * turnAmount δ (radius q t) * σ

/-- The turned germ in the chart. -/
def turnedPoint (q : ℝ → EuclideanSpace ℝ (Fin 2)) (σ δ l t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  HalfPolar.point (radius q t) (turnedSlope q σ δ l t)

/-- The end of the turned loop. -/
def endCurve (ψ : EuclideanHalfSpace 2 → S) (q : ℝ → EuclideanSpace ℝ (Fin 2)) (σ δ l t : ℝ) : S :=
  ψ (pt (turnedPoint q σ δ l t 0) (turnedPoint q σ δ l t 1))

/-- The slope of the final segments: the tangent of an eighth of a right angle's double. -/
def straightSlope : ℝ := √2 - 1

/-- The loop `γ` with its germs on `[0, w₀]` and `[1 - w₁, 1]` turned by `l`. -/
def bendCurve (ψ : EuclideanHalfSpace 2 → S) (γ : ℝ → S)
    (q₀ q₁ : ℝ → EuclideanSpace ℝ (Fin 2)) (w₀ w₁ δ l t : ℝ) : S :=
  if t ≤ w₀ then endCurve ψ q₀ (-straightSlope) δ l t
  else if t < 1 - w₁ then γ t else endCurve ψ q₁ straightSlope δ l (1 - t)

/-- The final slope lies in `(0, 1)`. -/
theorem straightSlope_mem : 0 < straightSlope ∧ straightSlope < 1 := by
  have h1 : 1 < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h2 : √2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  exact ⟨by rw [straightSlope]; linarith, by rw [straightSlope]; linarith⟩

/-- The points at the final slopes. -/
theorem point_straightSlope (r : ℝ) :
    HalfPolar.point r straightSlope = !₂[r / √2, r / √2] ∧
      HalfPolar.point r (-straightSlope) = !₂[r / √2, -(r / √2)] := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : (√2 : ℝ) ≠ 0 := by positivity
  have hd : 1 + straightSlope ^ 2 ≠ 0 := by positivity
  have e1 : r * (1 - straightSlope ^ 2) / (1 + straightSlope ^ 2) = r / √2 := by
    rw [div_eq_div_iff hd h0]
    simp only [straightSlope]
    linear_combination (r * (1 - √2)) * hs
  have e2 : r * (2 * straightSlope) / (1 + straightSlope ^ 2) = r / √2 := by
    rw [div_eq_div_iff hd h0]
    simp only [straightSlope]
    linear_combination r * hs
  refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [HalfPolar.point]
  · exact e1
  · exact e2
  · exact e1
  · rw [← e2]; ring

/-- The amount lies in `[0, 1]`. -/
theorem turnAmount_mem (δ r : ℝ) : turnAmount δ r ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The amount is `1` near the marked point. -/
theorem turnAmount_of_le {δ r : ℝ} (hδ : 0 < δ) (hr : r ≤ 5 * δ) : turnAmount δ r = 1 :=
  smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)

/-- The amount is `0` away from the marked point. -/
theorem turnAmount_of_ge {δ r : ℝ} (hδ : 0 < δ) (hr : 7 * δ ≤ r) : turnAmount δ r = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

variable {o : Manifold.Orientation (𝓡∂ 2) S} {ψ : EuclideanHalfSpace 2 → S}
  {z : S → EuclideanSpace ℝ (Fin 2)} {γ : ℝ → S} {q : ℝ → EuclideanSpace ℝ (Fin 2)}
  {G : ℝ → ℝ} {w σ δ l t : ℝ}

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A turned germ point: nonnegative radius, slope in `(-1, 1)` off the origin, right half. -/
theorem turnedPoint_props (h : IsGerm ψ z γ q G w) (hσ : |σ| < 1) (ht : t ∈ Icc 0 w) :
    ‖turnedPoint q σ δ l t‖ = radius q t ∧ 0 ≤ turnedPoint q σ δ l t 0 ∧
      (0 < t → 0 < radius q t ∧ 0 < turnedPoint q σ δ l t 0 ∧
        HalfPolar.slope (turnedPoint q σ δ l t) = turnedSlope q σ δ l t) := by
  have hr : 0 ≤ radius q t := mul_nonneg ht.1 (norm_nonneg _)
  refine ⟨HalfPolar.norm_point hr _, ?_, fun h0 => ?_⟩
  · rcases ht.1.eq_or_lt with rfl | h0
    · simp [turnedPoint, radius, HalfPolar.point]
    · obtain ⟨-, hs⟩ := h.slope_eq t ⟨h0, ht.2⟩
      refine HalfPolar.point_apply_zero_nonneg hr (le_of_lt ?_)
      have ha := turnAmount_mem δ (radius q t)
      have hb : smoothTransition l * turnAmount δ (radius q t) ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg (smoothTransition.nonneg _) ha.1,
          mul_le_one₀ (smoothTransition.le_one _) ha.1 ha.2⟩
      exact abs_lt.2 ((convex_Ioo (-1 : ℝ) 1) (abs_lt.1 hs) (abs_lt.1 hσ)
        (by linarith [hb.2]) hb.1 (by ring))
  · have hr' : 0 < radius q t :=
      mul_pos h0 (norm_pos_iff.2 (HalfPolar.ne_zero (h.eq t ht).2))
    obtain ⟨-, hs⟩ := h.slope_eq t ⟨h0, ht.2⟩
    have ha := turnAmount_mem δ (radius q t)
    have hb : smoothTransition l * turnAmount δ (radius q t) ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (smoothTransition.nonneg _) ha.1,
        mul_le_one₀ (smoothTransition.le_one _) ha.1 ha.2⟩
    exact ⟨hr', HalfPolar.point_apply_zero_pos hr' (abs_lt.2 ((convex_Ioo (-1 : ℝ) 1)
      (abs_lt.1 hs) (abs_lt.1 hσ) (by linarith [hb.2]) hb.1 (by ring))),
      HalfPolar.slope_point hr' _⟩

/-- Without a turn the point is the germ. -/
theorem turnedPoint_eq (h : IsGerm ψ z γ q G w) (ht : t ∈ Icc 0 w)
    (h0 : smoothTransition l * turnAmount δ (radius q t) = 0) :
    turnedPoint q σ δ l t = z (γ t) := by
  rw [(h.eq t ht).1, turnedPoint, turnedSlope, h0, zero_mul, sub_zero, one_mul, add_zero,
    ← HalfPolar.point_norm_slope (h.eq t ht).2, HalfPolar.smul_point,
    HalfPolar.point_norm_slope (h.eq t ht).2]
  rfl

/-- Without a turn the end is the curve. -/
theorem endCurve_eq (h : IsGerm ψ z γ q G w)
    (hzW : ∀ y ∈ ψ '' {x | ∀ k, |x.val k| < 2}, 0 ≤ z y 0 ∧ ψ (pt (z y 0) (z y 1)) = y ∧
      (y ∈ (𝓡∂ 2).boundary S ↔ z y 0 = 0))
    (ht : t ∈ Icc 0 w) (h0 : smoothTransition l * turnAmount δ (radius q t) = 0) :
    endCurve ψ q σ δ l t = γ t := by
  rw [endCurve, turnedPoint_eq h ht h0]
  exact (hzW _ (h.mem t ht)).2.1

/-- The turned germ is smooth in the turn and the parameter. -/
theorem contMDiffOn_endCurve (h : IsGerm ψ z γ q G w) (hψ : IsOrientedHalfDisc o ψ)
    (hσ : |σ| < 1) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {L T : E → ℝ} (hL : ContDiff ℝ ∞ L) (hT : ContDiff ℝ ∞ T) (hs : MapsTo T s (Icc 0 w)) :
    ContMDiffOn 𝓘(ℝ, E) (𝓡∂ 2) ∞ (fun x => endCurve ψ q σ δ (L x) (T x)) s := by
  have hq : ContDiffOn ℝ ∞ (fun x => q (T x)) s := h.smooth.comp hT.contDiffOn hs
  have hn : ContDiffOn ℝ ∞ (fun x => ‖q (T x)‖) s := fun x hx =>
    (contDiffAt_norm ℝ (HalfPolar.ne_zero (h.eq _ (hs hx)).2)).comp_contDiffWithinAt x (hq x hx)
  have hr : ContDiffOn ℝ ∞ (fun x => radius q (T x)) s := hT.contDiffOn.mul hn
  have hsl : ContDiffOn ℝ ∞ (fun x => HalfPolar.slope (q (T x))) s :=
    HalfPolar.contDiffOn_slope.comp hq fun x hx => (h.eq _ (hs hx)).2
  have ha : ContDiffOn ℝ ∞ (fun x => smoothTransition (L x) * turnAmount δ (radius q (T x))) s :=
    (smoothTransition.contDiff.comp hL).contDiffOn.mul
      (smoothTransition.contDiff.comp_contDiffOn ((contDiffOn_const.sub hr).div_const _))
  have hp : ContDiffOn ℝ ∞ (fun x => turnedPoint q σ δ (L x) (T x)) s :=
    HalfPolar.contDiff_point.comp_contDiffOn
      (hr.prodMk (((contDiffOn_const.sub ha).mul hsl).add (ha.mul contDiffOn_const)))
  exact hψ.1.comp_contMDiffOn (contMDiffOn_pt ((contDiff_piLp_apply 2).comp_contDiffOn hp)
    ((contDiff_piLp_apply 2).comp_contDiffOn hp) fun x hx =>
      (turnedPoint_props h hσ (hs hx)).2.1)

/-- The turned germ has nowhere the velocity zero. -/
theorem mfderivWithin_endCurve_ne_zero (h : IsGerm ψ z γ q G w) (hψ : IsOrientedHalfDisc o ψ)
    (hσ : |σ| < 1) (ht : t ∈ Icc 0 w) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (endCurve ψ q σ δ l) (Icc 0 w) t ≠ 0 := by
  intro h0
  have hud : UniqueDiffWithinAt ℝ (Icc 0 w) t := uniqueDiffOn_Icc h.pos t ht
  set Z := turnedPoint q σ δ l
  have hn : ContDiffOn ℝ ∞ (fun s => ‖q s‖) (Icc 0 w) := fun s hs =>
    (contDiffAt_norm ℝ (HalfPolar.ne_zero (h.eq _ hs).2)).comp_contDiffWithinAt s (h.smooth s hs)
  have hr : ContDiffOn ℝ ∞ (radius q) (Icc 0 w) := contDiffOn_id.mul hn
  have ha : ContDiffOn ℝ ∞ (fun s => smoothTransition l * turnAmount δ (radius q s)) (Icc 0 w) :=
    contDiffOn_const.mul
      (smoothTransition.contDiff.comp_contDiffOn ((contDiffOn_const.sub hr).div_const _))
  have hZ : ContDiffOn ℝ ∞ Z (Icc 0 w) :=
    HalfPolar.contDiff_point.comp_contDiffOn (hr.prodMk (((contDiffOn_const.sub ha).mul
      (HalfPolar.contDiffOn_slope.comp h.smooth fun s hs => (h.eq _ hs).2)).add
        (ha.mul contDiffOn_const)))
  have hd := (hZ.differentiableOn (by simp) t ht).hasFDerivWithinAt
  have hpt := hasMFDerivWithinAt_pt (E' := ℝ) (T := Icc (0 : ℝ) w) ht
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasFDerivWithinAt t hd)
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasFDerivWithinAt t hd)
    fun s hs => (turnedPoint_props h hσ hs).2.1
  have hcomp := (hψ.1 (pt (Z t 0) (Z t 1))).mdifferentiableAt (by simp)
    |>.hasMFDerivAt.comp_hasMFDerivWithinAt t hpt
  have e : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (endCurve ψ q σ δ l) (Icc 0 w) t (1 : ℝ) = 0 := by
    rw [h0]; rfl
  have hm : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (endCurve ψ q σ δ l) (Icc 0 w) t = _ :=
    hcomp.mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hud)
  rw [hm] at e
  obtain ⟨A, hA, -⟩ := hψ.2.1 (pt (Z t 0) (Z t 1))
  have e' := A.map_eq_zero_iff.1 ((hA _).trans e)
  have hz : HasDerivWithinAt Z 0 (Icc 0 w) t := by
    have h1 := hd.hasDerivWithinAt
    refine h1.congr_deriv (PiLp.ext fun i => ?_)
    fin_cases i
    · exact (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e' :)
    · exact (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e' :)
  have hnz : HasDerivWithinAt (radius q) 0 (Icc 0 w) t := by
    rw [hasDerivWithinAt_iff_isLittleO] at hz ⊢
    simp only [smul_zero, sub_zero] at hz ⊢
    refine (Asymptotics.isBigO_of_le _ fun s => ?_ :
      (fun s => ‖Z s‖ - ‖Z t‖) =O[𝓝[Icc 0 w] t] fun s => Z s - Z t).trans_isLittleO hz |>.congr'
        ?_ EventuallyEq.rfl
    · rw [Real.norm_eq_abs]
      exact abs_norm_sub_norm_le _ _
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [(turnedPoint_props h hσ hs).1, (turnedPoint_props h hσ ht).1]
  linarith [h.deriv_pos t ht, hnz.derivWithin hud]

end Skein.EdgeClass
