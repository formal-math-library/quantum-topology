/-
Quotients of complex functions with the same simple zeros.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.ExtendFrom

/-!
# Quotients of complex functions

Let `F` and `G` be smooth complex functions on a manifold with the same zeros, where their
derivatives are complex linear for an almost complex structure and not zero. Then the quotient
extends to a continuous function without zeros. Near a zero `x` of `G` every point has distance at
most `C |G|` from the zeros, and `F - c G` has derivative zero at `x` for a number `c`.

## Main definition

* `SeibergWitten.VortexSurface.HasComplexDeriv`: complex linear derivatives that are not zero.

## Main result

* `SeibergWitten.VortexSurface.exists_eventually_eq_mul`: the quotient.
-/

open Complex Filter Set Topology Asymptotics Metric
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F G : E → ℂ}
  {M : E →L[ℝ] ℂ} {x : E}

/-- Near a zero where the derivative is onto, the distance to the zeros is bounded by the value. -/
theorem exists_tendsto_isBigO (hG : HasStrictFDerivAt G M x) (hM : Function.Surjective M)
    (h0 : G x = 0) : ∃ b : E → E, Tendsto b (𝓝 x) (𝓝 x) ∧ (∀ᶠ a in 𝓝 x, G (b a) = 0) ∧
      (fun a => a - b a) =O[𝓝 x] G := by
  have hr : M.range = ⊤ := LinearMap.range_eq_top.2 hM
  set N := M.nonlinearRightInverseOfSurjective hr
  have hN : 0 < N.nnnorm := M.nonlinearRightInverseOfSurjective_nnnorm_pos hr
  obtain ⟨s, hs, hs'⟩ := hG.approximates_deriv_on_nhds (c := N.nnnorm⁻¹ / 2)
    (Or.inr (by positivity))
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1 hs
  have h1 : Tendsto (fun a => ‖a - x‖ + 2 * N.nnnorm * ‖G a‖) (𝓝 x) (𝓝 0) := by
    have h2 : ContinuousAt (fun a => ‖a - x‖ + 2 * N.nnnorm * ‖G a‖) x :=
      (continuousAt_id.sub continuousAt_const).norm.add
        (continuousAt_const.mul hG.continuousAt.norm)
    simpa [ContinuousAt, h0] using h2
  have h2 : ∀ᶠ a in 𝓝 x, ∃ b, G b = 0 ∧ ‖a - b‖ ≤ 2 * N.nnnorm * ‖G a‖ := by
    filter_upwards [h1.eventually_lt_const hδ] with a ha
    have h3 : closedBall a (2 * N.nnnorm * ‖G a‖) ⊆ s := fun y hy => hδs <| by
      rw [mem_closedBall, dist_eq_norm] at hy
      rw [mem_ball, dist_eq_norm]
      linarith [norm_sub_le_norm_sub_add_norm_sub y a x]
    obtain ⟨b, hb, hb0⟩ := hs'.surjOn_closedBall_of_nonlinearRightInverse N (by positivity) h3
      (show (0 : ℂ) ∈ closedBall (G a) _ by
        rw [mem_closedBall, dist_eq_norm, zero_sub, norm_neg]
        push_cast
        have h3 : (0 : ℝ) < N.nnnorm := hN
        exact le_of_eq (by field_simp; ring))
    exact ⟨b, hb0, by rwa [mem_closedBall, dist_comm, dist_eq_norm] at hb⟩
  obtain ⟨b, hb⟩ := h2.choice
  refine ⟨b, tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (hb.mono fun a ha => ?_) h1), hb.mono fun a ha => ha.1,
    .of_bound _ (hb.mono fun a ha => ha.2)⟩
  linarith [norm_sub_le_norm_sub_add_norm_sub (b a) a x, norm_sub_rev (b a) a, ha.2]

section Flat

variable (hG : HasStrictFDerivAt G M x) (hM : Function.Surjective M) (h0 : G x = 0)
  (h : ∀ᶠ a in 𝓝 x, G a = 0 → F a = 0)
include hG hM h0 h

/-- A function with derivative zero that vanishes at the zeros of `G` is small compared to `G`. -/
theorem isLittleO_of_forall_eq_zero (hF : HasStrictFDerivAt F (0 : E →L[ℝ] ℂ) x) :
    F =o[𝓝 x] G := by
  obtain ⟨b, hb, hb0, hbG⟩ := exists_tendsto_isBigO hG hM h0
  have h1 := (hF.isLittleO.comp_tendsto (tendsto_id.prodMk_nhds hb)).trans_isBigO hbG
  refine h1.congr' ?_ .rfl
  filter_upwards [hb0, hb.eventually h] with a ha ha'
  simp [ha' ha]

/-- The quotient of two functions with the same zeros. -/
theorem tendsto_div_of_hasStrictFDerivAt {c : ℂ} (hF : HasStrictFDerivAt F (c • M) x) :
    Tendsto (fun a => F a / G a) (𝓝[{a | G a ≠ 0}] x) (𝓝 c) := by
  have h1 : HasStrictFDerivAt (fun a => F a - c * G a) (0 : E →L[ℝ] ℂ) x := by
    simpa using hF.fun_sub (hG.fun_const_smul c)
  have h2 := (isLittleO_of_forall_eq_zero hG hM h0 (h.mono fun a ha ha' => by simp [ha', ha ha'])
    h1).tendsto_div_nhds_zero
  have h3 := (h2.mono_left (nhdsWithin_le_nhds (s := {a | G a ≠ 0}))).add_const c
  rw [zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : G a ≠ 0)
  field_simp
  ring

/-- The derivative of a function that vanishes at the zeros of `G` vanishes on their tangent
space. -/
theorem apply_eq_zero_of_forall_eq_zero {L : E →L[ℝ] ℂ} (hF : HasStrictFDerivAt F L x) {w : E}
    (hw : M w = 0) : L w = 0 := by
  obtain ⟨b, hb, hb0, hbG⟩ := exists_tendsto_isBigO hG hM h0
  have h1 : F =O[𝓝 x] G := by
    have h1 := (hF.isBigO_sub.comp_tendsto (tendsto_id.prodMk_nhds hb)).trans hbG
    refine h1.congr' ?_ .rfl
    filter_upwards [hb0, hb.eventually h] with a ha ha'
    simp [ha' ha]
  have h2 (F : E → ℂ) (L : E →L[ℝ] ℂ) (hF : HasStrictFDerivAt F L x) :
      HasDerivAt (fun t : ℝ => F (x + t • w)) (L w) 0 := by
    have h3 : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
    exact hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 h3 (by simp)
  have h3 : Tendsto (fun t : ℝ => x + t • w) (𝓝 0) (𝓝 x) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have h4 : (fun t : ℝ => G (x + t • w)) =o[𝓝 0] fun t : ℝ => t := by
    simpa [hw, h0] using (h2 G M hG).isLittleO
  have h5 : (fun t : ℝ => F (x + t • w)) =o[𝓝 0] fun t : ℝ => t :=
    (h1.comp_tendsto h3).trans_isLittleO h4
  refine (h2 F L hF).unique (.of_isLittleO ?_)
  simpa [h.self_of_nhds h0] using h5

omit hM in
/-- **Quotients of complex functions.** If `F` vanishes at the zeros of `G` and the derivatives are
complex linear, then the quotient is continuous. -/
theorem tendsto_div_of_complex_linear {L : E →L[ℝ] ℂ} (hF : HasStrictFDerivAt F L x) {J : E → E}
    (hL : ∀ w, L (J w) = I * L w) (hM : ∀ w, M (J w) = I * M w) {w₀ : E} (hw : M w₀ ≠ 0) :
    Tendsto (fun a => F a / G a) (𝓝[{a | G a ≠ 0}] x) (𝓝 (L w₀ / M w₀)) := by
  have h1 (N : E →L[ℝ] ℂ) (hN : ∀ w, N (J w) = I * N w) (c : ℂ) :
      N (c.re • w₀ + c.im • J w₀) = c * N w₀ := by
    rw [map_add, map_smul, map_smul, hN, real_smul, real_smul, ← mul_assoc, ← add_mul, re_add_im]
  have h2 : Function.Surjective M := fun z =>
    ⟨(z / M w₀).re • w₀ + (z / M w₀).im • J w₀, by rw [h1 M hM, div_mul_cancel₀ _ hw]⟩
  refine tendsto_div_of_hasStrictFDerivAt hG h2 h0 h ?_
  convert hF using 1
  ext w
  have h3 := apply_eq_zero_of_forall_eq_zero hG h2 h0 h hF
    (w := w - ((M w / M w₀).re • w₀ + (M w / M w₀).im • J w₀))
    (by rw [map_sub, h1 M hM, div_mul_cancel₀ _ hw, sub_self])
  rw [map_sub, h1 L hL, sub_eq_zero] at h3
  rw [h3]
  simp
  ring

end Flat

section Manifold

variable {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] {F G : M → ℂ} {x : M} {L N : E →L[ℝ] ℂ}

omit [CompleteSpace E] in
/-- A smooth function in a chart. -/
theorem hasStrictFDerivAt_of_contMDiffAt (hF : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ F x)
    (hL : HasMFDerivAt I 𝓘(ℝ, ℂ) F x L) :
    HasStrictFDerivAt (F ∘ (extChartAt I x).symm) L (extChartAt I x x) := by
  have h1 : ContDiffWithinAt ℝ ∞ (F ∘ (extChartAt I x).symm) (range I) (extChartAt I x x) :=
    (contMDiffAt_iff.1 hF).2
  have h2 : HasFDerivWithinAt (F ∘ (extChartAt I x).symm) L (range I) (extChartAt I x x) := hL.2
  rw [I.range_eq_univ] at h1 h2
  exact h1.contDiffAt univ_mem |>.hasStrictFDerivAt' h2.hasFDerivAt_of_univ (by simp)

/-- **Quotients of complex functions on manifolds** with the same zeros and complex linear
derivatives. -/
theorem tendsto_div_of_contMDiffAt (hF : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ F x)
    (hG : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ G x) (h0 : G x = 0) (h : ∀ᶠ y in 𝓝 x, G y = 0 → F y = 0)
    (hL : HasMFDerivAt I 𝓘(ℝ, ℂ) F x L) (hN : HasMFDerivAt I 𝓘(ℝ, ℂ) G x N) {J : E → E}
    (hJL : ∀ w, L (J w) = Complex.I * L w) (hJN : ∀ w, N (J w) = Complex.I * N w)
    {w₀ : E} (hw : N w₀ ≠ 0) :
    Tendsto (fun y => F y / G y) (𝓝[{y | G y ≠ 0}] x) (𝓝 (L w₀ / N w₀)) := by
  have h1 : ∀ᶠ y in 𝓝 x, (extChartAt I x).symm (extChartAt I x y) = y := by
    filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
      using (extChartAt I x).left_inv hy
  have h2 := tendsto_div_of_complex_linear (hasStrictFDerivAt_of_contMDiffAt hG hN)
    (by simpa using h0) (F := F ∘ (extChartAt I x).symm)
    ((continuousAt_extChartAt_symm x).eventually (by simpa using h))
    (hasStrictFDerivAt_of_contMDiffAt hF hL) hJL hJN hw
  refine (h2.comp (tendsto_nhdsWithin_iff.2 ⟨(continuousAt_extChartAt x).tendsto.mono_left
    nhdsWithin_le_nhds, ?_⟩)).congr' ?_
  · filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with y hy hy'
    rwa [Function.comp_apply, hy]
  · filter_upwards [nhdsWithin_le_nhds h1] with y hy
    simp only [Function.comp_apply, hy]

/-- The function `F` has a complex linear derivative at `x` that is not zero, where `J` is the
complex structure on the tangent space. -/
def HasComplexDeriv (I : ModelWithCorners ℝ E H) (F : M → ℂ) (x : M) (J : E → E) : Prop :=
  ∃ L : E →L[ℝ] ℂ, HasMFDerivAt I 𝓘(ℝ, ℂ) F x L ∧ (∀ w, L (J w) = Complex.I * L w) ∧ L ≠ 0

omit [CompleteSpace E] [I.Boundaryless] in
/-- A zero at which the derivative is not zero is a limit of other points. -/
theorem HasComplexDeriv.mem_closure {J : E → E} (hF : HasComplexDeriv I F x J) :
    x ∈ closure {y | F y ≠ 0} := by
  obtain ⟨L, hL, -, h0⟩ := hF
  by_contra h
  have h1 : F =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
    by_contra hy'
    exact hy (subset_closure hy')
  exact h0 (hasMFDerivAt_unique hL ((hasMFDerivAt_const (0 : ℂ) x).congr_of_eventuallyEq h1))

/-- The quotient has a limit that is not zero. -/
theorem HasComplexDeriv.exists_tendsto (hF : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ F x)
    (hG : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ G x) (h0 : G x = 0) (h : ∀ᶠ y in 𝓝 x, F y = 0 ↔ G y = 0)
    {J : E → E} (hF' : HasComplexDeriv I F x J) (hG' : HasComplexDeriv I G x J) :
    ∃ c ≠ 0, Tendsto (fun y => F y / G y) (𝓝[{y | G y ≠ 0}] x) (𝓝 c) := by
  have : NeBot (𝓝[{y | G y ≠ 0}] x) := mem_closure_iff_nhdsWithin_neBot.1 hG'.mem_closure
  obtain ⟨L, hL, hJL, hL0⟩ := hF'
  obtain ⟨N, hN, hJN, hN0⟩ := hG'
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 hL0
  obtain ⟨w', hw'⟩ := DFunLike.ne_iff.1 hN0
  have h1 := tendsto_div_of_contMDiffAt hF hG h0 (h.mono fun y => Iff.mpr) hL hN hJL hJN hw'
  have h2 := tendsto_div_of_contMDiffAt hG hF (h.self_of_nhds.2 h0) (h.mono fun y => Iff.mp) hN hL
    hJN hJL hw
  refine ⟨_, fun hc => ?_, h1⟩
  have h3 : 𝓝[{y | F y ≠ 0}] x = 𝓝[{y | G y ≠ 0}] x :=
    nhdsWithin_eq_iff_eventuallyEq.2 (h.mono fun y hy => propext hy.not)
  rw [h3] at h2
  have h4 := h1.mul h2
  rw [hc, zero_mul] at h4
  refine one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h4)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h] with y (hy : G y ≠ 0) hy'
  have h5 : F y ≠ 0 := fun h => hy (hy'.1 h)
  field_simp

/-- **Quotients of complex functions with the same simple zeros** are continuous. -/
theorem exists_eventually_eq_mul (hF : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ F y)
    (hG : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ G y) (h : ∀ᶠ y in 𝓝 x, F y = 0 ↔ G y = 0)
    (h' : ∀ᶠ y in 𝓝 x, G y = 0 → ∃ J, HasComplexDeriv I F y J ∧ HasComplexDeriv I G y J) :
    ∃ g : M → ℂ, ∀ᶠ y in 𝓝 x, ContinuousAt g y ∧ g y ≠ 0 ∧ F y = g y * G y := by
  set A := {y | G y ≠ 0}
  have h1 : ∀ᶠ y in 𝓝 x, y ∈ closure A ∧ (∃ c ≠ 0, Tendsto (fun y => F y / G y) (𝓝[A] y) (𝓝 c)) ∧
      (F y = 0 ↔ G y = 0) := by
    filter_upwards [hF, hG, eventually_eventually_nhds.2 h, h'] with y hF hG h h'
    by_cases h0 : G y = 0
    · obtain ⟨J, h1, h2⟩ := h' h0
      exact ⟨h2.mem_closure, h1.exists_tendsto hF hG h0 h h2, h.self_of_nhds⟩
    · exact ⟨subset_closure h0, ⟨F y / G y, div_ne_zero (fun h1 => h0 (h.self_of_nhds.1 h1)) h0,
        (hF.continuousAt.div hG.continuousAt h0).mono_left nhdsWithin_le_nhds⟩, h.self_of_nhds⟩
  obtain ⟨B, hB, hBo, hxB⟩ := eventually_nhds_iff.1 h1
  refine ⟨extendFrom A fun y => F y / G y, ?_⟩
  have h2 := continuousOn_extendFrom (fun y hy => (hB y hy).1) fun y hy =>
    (hB y hy).2.1.imp fun c hc => hc.2
  filter_upwards [hBo.mem_nhds hxB] with y hy
  obtain ⟨h3, ⟨c, hc, h4⟩, h5⟩ := hB y hy
  have h6 := extendFrom_eq h3 h4
  refine ⟨h2.continuousAt (hBo.mem_nhds hy), h6 ▸ hc, ?_⟩
  by_cases h0 : G y = 0
  · rw [h0, mul_zero, h5.2 h0]
  · rw [h6, tendsto_nhds_unique (h4.mono_left (pure_le_nhdsWithin h0)) (tendsto_pure_nhds _ y),
      div_mul_cancel₀ _ h0]

end Manifold

end SeibergWitten.VortexSurface
