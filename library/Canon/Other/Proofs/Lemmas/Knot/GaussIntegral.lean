import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The Gauss double integral of two disjoint loops is an integer multiple of `4π`

For a unit vector `a`, the function `polePotential a` integrated along the first loop is a
primitive in the parameter of the second loop, wherever no chord points against `a`.
Two such primitives differ by a multiple of `4π`, which gives integrality.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology Interval

namespace Canon.GaussIntegral

/-- Euclidean three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The mixed product of three vectors of space. -/
def triple (a b c : V) : ℝ := (Matrix.of ![a.ofLp, b.ofLp, c.ofLp]).det

lemma triple_def (a b c : V) : triple a b c =
    a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0)
      + a 2 * (b 0 * c 1 - b 1 * c 0) := by
  simp [triple, Matrix.det_fin_three]
  ring

lemma inner_fin_three (a b : V) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

lemma triple_relation (a b r q e : V) :
    ⟪a, e⟫ * triple b r q - ⟪b, e⟫ * triple a r q + ⟪r, e⟫ * triple a b q
      - ⟪q, e⟫ * triple a b r = 0 := by
  simp only [triple_def, inner_fin_three]
  ring

lemma triple_gram (a b r : V) : triple a b r ^ 2 =
    ⟪a, a⟫ * ⟪b, b⟫ * ⟪r, r⟫ + 2 * ⟪a, b⟫ * ⟪a, r⟫ * ⟪b, r⟫ - ⟪a, a⟫ * ⟪b, r⟫ ^ 2
      - ⟪b, b⟫ * ⟪a, r⟫ ^ 2 - ⟪r, r⟫ * ⟪a, b⟫ ^ 2 := by
  simp only [triple_def, inner_fin_three]
  ring

/-- The potential seen from the pole `-a`: its integral along a loop is the signed area that
the radial projection of the loop bounds on the unit sphere. -/
def polePotential (a r q : V) : ℝ := triple a r q / (‖r‖ * (‖r‖ + ⟪a, r⟫))

/-- The derivative of `polePotential a` in the chord `r` along `p`. -/
def polePotentialDeriv (a r p q : V) : ℝ :=
  (triple a p q * (‖r‖ * (‖r‖ + ⟪a, r⟫)) - triple a r q *
      (⟪r, p⟫ / ‖r‖ * (‖r‖ + ⟪a, r⟫) + ‖r‖ * (⟪r, p⟫ / ‖r‖ + ⟪a, p⟫))) /
    (‖r‖ * (‖r‖ + ⟪a, r⟫)) ^ 2

lemma hasDerivAt_polePotential {a q R' : V} {R : ℝ → V} {t : ℝ} (hR : HasDerivAt R R' t)
    (h0 : R t ≠ 0) (hm : ‖R t‖ + ⟪a, R t⟫ ≠ 0) :
    HasDerivAt (fun u => polePotential a (R u) q) (polePotentialDeriv a (R t) R' q) t := by
  have hn : HasDerivAt (fun u => ‖R u‖) (⟪R t, R'⟫ / ‖R t‖) t := by
    have h1 := hR.norm_sq.sqrt (by positivity : (fun u => ‖R u‖ ^ 2) t ≠ 0)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h1
    refine h1.congr_deriv ?_
    rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hi : HasDerivAt (fun u => ⟪a, R u⟫) ⟪a, R'⟫ t := by
    simpa using (hasDerivAt_const t a).inner ℝ hR
  have hcoord : ∀ i, HasDerivAt (fun u => R u i) (R' i) t := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hR)
  have hT : HasDerivAt (fun u => triple a (R u) q) (triple a R' q) t := by
    simp only [triple_def]
    exact ((((hcoord 1).mul_const _).sub ((hcoord 2).mul_const _)).const_mul _ |>.sub
      ((((hcoord 0).mul_const _).sub ((hcoord 2).mul_const _)).const_mul _)).add
      ((((hcoord 0).mul_const _).sub ((hcoord 1).mul_const _)).const_mul _)
  exact hT.div (hn.mul (hn.add hi)) (mul_ne_zero (norm_ne_zero_iff.2 h0) hm)

lemma polePotentialDeriv_add {a r p q : V} (ha : ‖a‖ = 1) (h0 : r ≠ 0)
    (hm : ‖r‖ + ⟪a, r⟫ ≠ 0) :
    polePotentialDeriv a r p q + polePotentialDeriv a r (-q) p = triple r p q / ‖r‖ ^ 3 := by
  have hn : ‖r‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have e1 := triple_relation a r p q r
  have e2 := triple_relation a r p q a
  rw [real_inner_self_eq_norm_sq r] at e1
  rw [real_inner_self_eq_norm_sq a, ha, real_inner_comm a r] at e2
  have s1 : triple a r (-q) = -triple a r q := by simp [triple_def]; ring
  have s2 : triple a (-q) p = triple a p q := by simp [triple_def]; ring
  rw [polePotentialDeriv, polePotentialDeriv, s2, inner_neg_right, inner_neg_right]
  rw [real_inner_comm r p, real_inner_comm r q] at e1
  rw [real_inner_comm a p, real_inner_comm a q] at e2
  field_simp
  linear_combination -(2 * ‖r‖ + ⟪a, r⟫) * e1 - ‖r‖ ^ 2 * e2

lemma polePotential_sub {a b r q : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h0 : r ≠ 0) (hma : ‖r‖ + ⟪a, r⟫ ≠ 0) (hmb : ‖r‖ + ⟪b, r⟫ ≠ 0) (hk : 1 + ⟪a, b⟫ ≠ 0) :
    let X := ‖r‖ * (1 + ⟪a, b⟫) + ⟪a, r⟫ + ⟪b, r⟫
    let X' := -(⟪r, q⟫ / ‖r‖ * (1 + ⟪a, b⟫)) - ⟪a, q⟫ - ⟪b, q⟫
    0 < X ^ 2 + triple a b r ^ 2 ∧
      polePotential a r q - polePotential b r q =
        -2 * ((X * -triple a b q - triple a b r * X') / (X ^ 2 + triple a b r ^ 2)) := by
  intro X X'
  have hn : ‖r‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hG := triple_gram a b r
  rw [real_inner_self_eq_norm_sq a, real_inner_self_eq_norm_sq b,
    real_inner_self_eq_norm_sq r, ha, hb] at hG
  have hsq : X ^ 2 + triple a b r ^ 2 =
      2 * (1 + ⟪a, b⟫) * (‖r‖ + ⟪a, r⟫) * (‖r‖ + ⟪b, r⟫) := by
    simp only [X]
    linear_combination hG
  have e1 := triple_relation a b r q r
  have ea := triple_relation a b r q a
  have eb := triple_relation a b r q b
  rw [real_inner_self_eq_norm_sq r, real_inner_comm r q] at e1
  rw [real_inner_self_eq_norm_sq a, ha, real_inner_comm a b, real_inner_comm a r,
    real_inner_comm a q] at ea
  rw [real_inner_self_eq_norm_sq b, hb, real_inner_comm b r, real_inner_comm b q] at eb
  refine ⟨lt_of_le_of_ne (by positivity) (fun h => ?_), ?_⟩
  · rw [hsq] at h
    simp [hk, hma, hmb] at h
  · rw [hsq, polePotential, polePotential]
    simp only [X, X']
    field_simp
    linear_combination -(1 + ⟪a, b⟫) * e1 - ‖r‖ * (ea + eb)

/-- Integrating a logarithmic derivative round a loop in `ℂ` that avoids zero gives a multiple
of `2πi`. -/
lemma exists_int_integral_logDeriv {w w' : ℝ → ℂ} (hw : ∀ s, HasDerivAt w (w' s) s)
    (hw' : Continuous w') (h0 : ∀ s, w s ≠ 0) (hper : w 1 = w 0) :
    ∃ k : ℤ, ∫ s in (0 : ℝ)..1, w' s / w s = k * (2 * Real.pi * Complex.I) := by
  have hc : Continuous fun s => w' s / w s :=
    hw'.div (continuous_iff_continuousAt.2 fun s => (hw s).continuousAt) h0
  set v : ℝ → ℂ := fun u => ∫ s in (0 : ℝ)..u, w' s / w s with hv
  have hd : ∀ u, HasDerivAt (fun u => w u * Complex.exp (-v u)) 0 u := fun u => by
    have h2 := (hw u).mul
      ((hc.integral_hasStrictDerivAt 0 u).hasDerivAt.neg.cexp)
    refine h2.congr_deriv ?_
    have := h0 u
    field_simp
    ring
  have h01 := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv)
    1 0
  simp only [hv, intervalIntegral.integral_same, neg_zero, Complex.exp_zero, mul_one, hper] at h01
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1
    (mul_left_cancel₀ (h0 0) (h01.trans (mul_one _).symm))
  exact ⟨-k, by push_cast; linear_combination -hk⟩

section Loops

variable {γ δ : ℝ → V}

/-- A pole is usable at `t` when no chord ending at `δ t` points in the direction `-a`. -/
def IsPole (γ δ : ℝ → V) (a : V) (t : ℝ) : Prop :=
  ∀ s, ‖δ t - γ s‖ + ⟪a, δ t - γ s⟫ ≠ 0

/-- The primitive seen from the pole `-a`. -/
def primitive (γ δ : ℝ → V) (a : V) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, polePotential a (δ t - γ s) (deriv γ s)

/-- The inner integrand of the Gauss double integral. -/
def density (γ δ : ℝ → V) (s t : ℝ) : ℝ :=
  (Matrix.of ![(deriv γ s).ofLp, (deriv δ t).ofLp, (γ s - δ t).ofLp]).det / ‖γ s - δ t‖ ^ 3

lemma density_eq (s t : ℝ) : density γ δ s t =
    triple (δ t - γ s) (deriv δ t) (deriv γ s) / ‖δ t - γ s‖ ^ 3 := by
  rw [density, ← triple, norm_sub_rev]
  congr 1
  simp [triple_def]
  ring

lemma periodic_deriv (hγ : Function.Periodic γ 1) :
    Function.Periodic (deriv γ) 1 := fun s => by
  have h := deriv_comp_add_const (f := γ) (a := 1) (x := s)
  rw [← h]
  exact congrArg (fun f => deriv f s) (funext hγ)

variable (hγ : ContDiff ℝ 1 γ) (hδ : ContDiff ℝ 1 δ) (hγp : Function.Periodic γ 1)
  (hδp : Function.Periodic δ 1) (hne : ∀ s t, γ s ≠ δ t)

include hne in
lemma sub_ne (s t : ℝ) : δ t - γ s ≠ 0 := sub_ne_zero.2 (hne s t).symm

include hγ hδ hne in
lemma continuous_density : Continuous fun z : ℝ × ℝ => density γ δ z.2 z.1 := by
  have hγc := hγ.continuous
  have hδc := hδ.continuous
  have hγ' := hγ.continuous_deriv le_rfl
  have hδ' := hδ.continuous_deriv le_rfl
  simp only [density_eq, triple_def]
  refine Continuous.div (by fun_prop) (by fun_prop) fun z => pow_ne_zero _ ?_
  exact norm_ne_zero_iff.2 (sub_ne hne _ _)

include hγ hδ hne in
lemma continuous_inner_integral : Continuous fun t => ∫ s in (0 : ℝ)..1, density γ δ s t :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t s => density γ δ s t) (continuous_density hγ hδ hne) 0 1

include hγ hδ hγp in
lemma eventually_isPole {a : V} {t : ℝ} (h : IsPole γ δ a t) :
    ∀ᶠ t' in 𝓝 t, IsPole γ δ a t' := by
  have hγc := hγ.continuous
  have hδc := hδ.continuous
  have : ∀ᶠ t' in 𝓝 t, ∀ s ∈ Icc (0 : ℝ) 1, ‖δ t' - γ s‖ + ⟪a, δ t' - γ s⟫ ≠ 0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have hc : Continuous fun z : ℝ × ℝ => ‖δ z.1 - γ z.2‖ + ⟪a, δ z.1 - γ z.2⟫ := by fun_prop
    exact (hc.continuousAt (x := (t, s))).eventually_ne (h s)
  filter_upwards [this] with t' ht' s
  obtain ⟨s', hs', he⟩ := hγp.exists_mem_Ico₀ one_pos s
  rw [he]
  exact ht' s' (Ico_subset_Icc_self hs')

include hγ hδ hγp hne in
lemma hasDerivAt_primitive {a : V} (ha : ‖a‖ = 1) {t : ℝ} (h : IsPole γ δ a t) :
    HasDerivAt (primitive γ δ a) (∫ s in (0 : ℝ)..1, density γ δ s t) t := by
  have hγc := hγ.continuous
  have hδc := hδ.continuous
  have hγ' := hγ.continuous_deriv le_rfl
  have hδ' := hδ.continuous_deriv le_rfl
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_isPole hγ hδ hγp h)
  have hK : ∀ z ∈ Metric.closedBall t (ε / 2) ×ˢ Icc (0 : ℝ) 1,
      ‖δ z.1 - γ z.2‖ * (‖δ z.1 - γ z.2‖ + ⟪a, δ z.1 - γ z.2⟫) ≠ 0 := fun z hz =>
    mul_ne_zero (norm_ne_zero_iff.2 (sub_ne hne _ _))
      (hball z.1 (Metric.closedBall_subset_ball (by linarith) hz.1) z.2)
  have hD : ContinuousOn
      (fun z : ℝ × ℝ => polePotentialDeriv a (δ z.1 - γ z.2) (deriv δ z.1) (deriv γ z.2))
      (Metric.closedBall t (ε / 2) ×ˢ Icc (0 : ℝ) 1) := by
    simp only [polePotentialDeriv, triple_def]
    fun_prop (disch := (first
      | exact fun z hz => pow_ne_zero _ (hK z hz)
      | exact fun z _ => norm_ne_zero_iff.2 (sub_ne hne _ _)))
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall t (ε / 2)).prod isCompact_Icc).exists_bound_of_continuousOn hD
  have hfun : ∀ x ∈ Metric.ball t (ε / 2),
      ContinuousOn (fun s => polePotential a (δ x - γ s) (deriv γ s)) (Icc 0 1) := fun x hx => by
    simp only [polePotential, triple_def]
    fun_prop (disch := intro s hs; exact hK (x, s) ⟨Metric.ball_subset_closedBall hx, hs⟩)
  have hI : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have ht : t ∈ Metric.ball t (ε / 2) := Metric.mem_ball_self (half_pos hε)
  obtain ⟨-, hd⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x s => polePotential a (δ x - γ s) (deriv γ s))
    (F' := fun x s => polePotentialDeriv a (δ x - γ s) (deriv δ x) (deriv γ s))
    (bound := fun _ => C) (μ := volume) (a := 0) (b := 1) (Metric.ball_mem_nhds t (half_pos hε))
    (Filter.eventually_of_mem (Metric.ball_mem_nhds t (half_pos hε)) fun x hx =>
      ((hfun x hx).mono hI).aestronglyMeasurable measurableSet_uIoc)
    ((hfun t ht).intervalIntegrable_of_Icc zero_le_one)
    (((hD.comp (continuousOn_const.prodMk continuousOn_id)
      (fun s hs => ⟨Metric.ball_subset_closedBall ht, hs⟩)).mono hI).aestronglyMeasurable
        measurableSet_uIoc)
    (ae_of_all _ fun s hs x hx => hC (x, s) ⟨Metric.ball_subset_closedBall hx, hI hs⟩)
    intervalIntegrable_const
    (ae_of_all _ fun s _ x hx => hasDerivAt_polePotential
      (((hδ.differentiable one_ne_zero x).hasDerivAt).sub_const _) (sub_ne hne _ _)
      (hball x (Metric.ball_subset_ball (by linarith) hx) s))
  refine hd.congr_deriv ?_
  set G : ℝ → ℝ := fun s => polePotential a (δ t - γ s) (deriv δ t) with hG
  set G' : ℝ → ℝ := fun s => polePotentialDeriv a (δ t - γ s) (-deriv γ s) (deriv δ t) with hG'
  have hGd : ∀ s, HasDerivAt G (G' s) s := fun s =>
    hasDerivAt_polePotential (((hγ.differentiable one_ne_zero s).hasDerivAt).const_sub _)
      (sub_ne hne _ _) (h s)
  have hG'c : Continuous G' := by
    simp only [hG', polePotentialDeriv, triple_def]
    fun_prop (disch := (first
      | exact fun s => pow_ne_zero _ (mul_ne_zero (norm_ne_zero_iff.2 (sub_ne hne _ _)) (h s))
      | exact fun s => norm_ne_zero_iff.2 (sub_ne hne _ _)))
  have hint : ∫ s in (0 : ℝ)..1, G' s = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hGd s)
      (hG'c.intervalIntegrable 0 1)]
    simp [hG, hγp.eq]
  calc _ = ∫ s in (0 : ℝ)..1, (density γ δ s t - G' s) :=
        intervalIntegral.integral_congr fun s _ => by
          have := polePotentialDeriv_add (p := deriv δ t) (q := deriv γ s) ha (sub_ne hne s t) (h s)
          simp only [density_eq, hG']
          linarith
    _ = _ := by
      rw [intervalIntegral.integral_sub _ (hG'c.intervalIntegrable 0 1), hint, sub_zero]
      exact ((continuous_density hγ hδ hne).comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1

include hγ hγp hne in
lemma primitive_sub_of_inner_ne {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hk : 1 + ⟪a, b⟫ ≠ 0) {t : ℝ} (hta : IsPole γ δ a t) (htb : IsPole γ δ b t) :
    ∃ k : ℤ, primitive γ δ a t - primitive γ δ b t = 4 * Real.pi * k := by
  have hγc := hγ.continuous
  have hγ' := hγ.continuous_deriv le_rfl
  let X : ℝ → ℝ := fun s => ‖δ t - γ s‖ * (1 + ⟪a, b⟫) + ⟪a, δ t - γ s⟫ + ⟪b, δ t - γ s⟫
  let X' : ℝ → ℝ := fun s => -(⟪δ t - γ s, deriv γ s⟫ / ‖δ t - γ s‖ * (1 + ⟪a, b⟫))
    - ⟪a, deriv γ s⟫ - ⟪b, deriv γ s⟫
  let Y : ℝ → ℝ := fun s => triple a b (δ t - γ s)
  let Y' : ℝ → ℝ := fun s => -triple a b (deriv γ s)
  have key := fun s => polePotential_sub (q := deriv γ s) ha hb (sub_ne hne s t) (hta s) (htb s) hk
  have hr : ∀ s, HasDerivAt (fun u => δ t - γ u) (-deriv γ s) s := fun s =>
    ((hγ.differentiable one_ne_zero s).hasDerivAt).const_sub _
  have hX : ∀ s, HasDerivAt X (X' s) s := fun s => by
    have hn : HasDerivAt (fun u => ‖δ t - γ u‖)
        (⟪δ t - γ s, -deriv γ s⟫ / ‖δ t - γ s‖) s := by
      have h0 : (fun u => ‖δ t - γ u‖ ^ 2) s ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne hne _ _))
      have h1 := (hr s).norm_sq.sqrt h0
      simp only [Real.sqrt_sq (norm_nonneg _)] at h1
      refine h1.congr_deriv ?_
      rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    have hin : ∀ e : V, HasDerivAt (fun u => ⟪e, δ t - γ u⟫) ⟪e, -deriv γ s⟫ s := fun e => by
      simpa using (hasDerivAt_const s e).inner ℝ (hr s)
    refine (((hn.mul_const _).add (hin a)).add (hin b)).congr_deriv ?_
    simp only [X', inner_neg_right]
    ring
  have hY : ∀ s, HasDerivAt Y (Y' s) s := fun s => by
    have hcoord : ∀ i, HasDerivAt (fun u => (δ t - γ u) i) ((-deriv γ s) i) s := fun i =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s (hr s))
    have h1 := ((((hcoord 2).const_mul (b 1)).sub ((hcoord 1).const_mul (b 2))).const_mul (a 0)
      |>.sub ((((hcoord 2).const_mul (b 0)).sub ((hcoord 0).const_mul (b 2))).const_mul (a 1))).add
      ((((hcoord 1).const_mul (b 0)).sub ((hcoord 0).const_mul (b 1))).const_mul (a 2))
    simp only [Y, Y', triple_def]
    refine h1.congr_deriv ?_
    simp only [PiLp.neg_apply]
    ring
  let w : ℝ → ℂ := fun s => (X s : ℂ) + Y s * Complex.I
  let w' : ℝ → ℂ := fun s => (X' s : ℂ) + Y' s * Complex.I
  have hw : ∀ s, HasDerivAt w (w' s) s := fun s =>
    ((hX s).ofReal_comp).add ((hY s).ofReal_comp.mul_const _)
  have hX'c : Continuous X' := by
    refine Continuous.sub (Continuous.sub (Continuous.neg (Continuous.mul
      (Continuous.div (by fun_prop) (by fun_prop)
        fun s => norm_ne_zero_iff.2 (sub_ne hne _ _)) continuous_const)) (by fun_prop)) (by fun_prop)
  have hY'c : Continuous Y' := by simp only [Y', triple_def]; fun_prop
  have hw'c : Continuous w' := by fun_prop
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun s => (hw s).continuousAt
  have hw0 : ∀ s, w s ≠ 0 := fun s h => by
    have hre : X s = 0 := by simpa [w] using congrArg Complex.re h
    have him : Y s = 0 := by simpa [w] using congrArg Complex.im h
    have := (key s).1
    simp only [X, Y] at hre him
    rw [hre, him] at this
    simp at this
  have hper : w 1 = w 0 := by simp [w, X, Y, hγp.eq]
  obtain ⟨k, hk'⟩ := exists_int_integral_logDeriv hw hw'c hw0 hper
  have hlog : IntervalIntegrable (fun s => w' s / w s) volume 0 1 :=
    (hw'c.div hwc hw0).intervalIntegrable 0 1
  refine ⟨-k, ?_⟩
  have hca : ∀ e : V, IsPole γ δ e t →
      IntervalIntegrable (fun s => polePotential e (δ t - γ s) (deriv γ s)) volume 0 1 :=
    fun e he => by
      refine Continuous.intervalIntegrable ?_ 0 1
      simp only [polePotential, triple_def]
      fun_prop (disch := intro s; exact mul_ne_zero (norm_ne_zero_iff.2 (sub_ne hne _ _)) (he s))
  rw [primitive, primitive, ← intervalIntegral.integral_sub (hca a hta) (hca b htb)]
  have hpt : ∀ s, polePotential a (δ t - γ s) (deriv γ s) - polePotential b (δ t - γ s) (deriv γ s)
      = -2 * (w' s / w s).im := fun s => by
    rw [(key s).2]
    simp [Complex.div_im, Complex.normSq_apply, w, w', X, X', Y, Y']
    ring
  rw [intervalIntegral.integral_congr fun s _ => hpt s, intervalIntegral.integral_const_mul]
  have him := Complex.imCLM.intervalIntegral_comp_comm hlog
  simp only [Complex.imCLM_apply, hk'] at him
  rw [him]
  simp
  ring

include hγ hne in
lemma exists_isPole (a b : V) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (t : ℝ) :
    ∃ c : V, ‖c‖ = 1 ∧ IsPole γ δ c t ∧ 1 + ⟪a, c⟫ ≠ 0 ∧ 1 + ⟪b, c⟫ ≠ 0 := by
  have hC : Dense (range fun z : ℝ × ℝ => z.2 • (γ z.1 - δ t))ᶜ :=
    ContDiff.dense_compl_range_of_finrank_lt_finrank
      (contDiff_snd.smul ((hγ.comp contDiff_fst).sub contDiff_const)) (by simp)
  let U : Set V := {p | 0 < ‖p‖ ∧ ⟪a, p⟫ + ‖p‖ ≠ 0 ∧ ⟪b, p⟫ + ‖p‖ ≠ 0}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_ne_fun (by fun_prop) continuous_const).inter
      (isOpen_ne_fun (by fun_prop) continuous_const))
  have hUne : U.Nonempty := by
    have h : ∀ e : V, ‖e‖ = 1 → ∀ i j : Fin 3, i ≠ j → ¬(e i = -1 ∧ e j = -1) := by
      rintro e he i j hij ⟨hi, hj⟩
      have h2 := real_inner_self_eq_norm_sq e
      rw [he, inner_fin_three] at h2
      fin_cases i <;> fin_cases j <;> simp at hij hi hj <;> rw [hi, hj] at h2 <;>
        nlinarith [sq_nonneg (e 0), sq_nonneg (e 1), sq_nonneg (e 2)]
    by_contra hn
    have : ∀ i : Fin 3, a i = -1 ∨ b i = -1 := fun i => by
      by_contra hi
      push Not at hi
      refine hn ⟨EuclideanSpace.single i 1, by simp, ?_, ?_⟩ <;>
        simp [EuclideanSpace.inner_single_right, add_eq_zero_iff_eq_neg, hi]
    rcases this 0 with h0 | h0 <;> rcases this 1 with h1 | h1 <;> rcases this 2 with h2 | h2
    all_goals first
      | exact h a ha 0 1 (by decide) ⟨h0, h1⟩
      | exact h a ha 0 2 (by decide) ⟨h0, h2⟩
      | exact h a ha 1 2 (by decide) ⟨h1, h2⟩
      | exact h b hb 0 1 (by decide) ⟨h0, h1⟩
      | exact h b hb 0 2 (by decide) ⟨h0, h2⟩
      | exact h b hb 1 2 (by decide) ⟨h1, h2⟩
  obtain ⟨p, hpU, hp⟩ := hC.exists_mem_open hU hUne
  obtain ⟨hp0, hpa, hpb⟩ := hp
  have hinn : ∀ e : V, ⟪e, p⟫ + ‖p‖ ≠ 0 → 1 + ⟪e, ‖p‖⁻¹ • p⟫ ≠ 0 := fun e he h => by
    rw [inner_smul_right] at h
    field_simp at h
    exact he (by linarith)
  refine ⟨‖p‖⁻¹ • p, norm_smul_inv_norm (norm_pos_iff.1 hp0), fun s h => ?_, hinn a hpa, hinn b hpb⟩
  have hc1 : ‖‖p‖⁻¹ • p‖ = 1 := norm_smul_inv_norm (norm_pos_iff.1 hp0)
  set r := δ t - γ s with hr
  have hn : ‖r‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne hne s t)
  have hz : r + ‖r‖ • (‖p‖⁻¹ • p) = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_add_sq_real, norm_smul, hc1, inner_smul_right,
      real_inner_comm]
    simp only [norm_norm]
    linear_combination (2 * ‖r‖) * h
  refine hpU ⟨(s, ‖p‖ * ‖r‖⁻¹), ?_⟩
  have hr' : γ s - δ t = ‖r‖ • (‖p‖⁻¹ • p) := by
    rw [eq_neg_of_add_eq_zero_right hz, hr, neg_sub]
  simp only [hr', smul_smul]
  rw [show ‖p‖ * ‖r‖⁻¹ * (‖r‖ * ‖p‖⁻¹) = 1 by field_simp, one_smul]

include hγ hγp hne in
lemma primitive_sub {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {t : ℝ}
    (hta : IsPole γ δ a t) (htb : IsPole γ δ b t) :
    ∃ k : ℤ, primitive γ δ a t - primitive γ δ b t = 4 * Real.pi * k := by
  obtain ⟨c, hc, htc, hac, hbc⟩ := exists_isPole hγ hne a b ha hb t
  obtain ⟨i, hi⟩ := primitive_sub_of_inner_ne hγ hγp hne ha hc hac hta htc
  obtain ⟨j, hj⟩ := primitive_sub_of_inner_ne hγ hγp hne hb hc hbc htb htc
  exact ⟨i - j, by push_cast; linear_combination hi - hj⟩

include hγ hδ hγp hne in
/-- On an interval of poles for one direction the Gauss integral is the change of the primitive. -/
lemma integral_density_eq_primitive_sub {a : V} (ha : ‖a‖ = 1) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (h : ∀ t ∈ Icc t₀ t₁, IsPole γ δ a t) :
    ∫ t in t₀..t₁, ∫ s in (0 : ℝ)..1, density γ δ s t =
      primitive γ δ a t₁ - primitive γ δ a t₀ :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t htI => hasDerivAt_primitive hγ hδ hγp hne ha (h t (by rwa [uIcc_of_le ht] at htI)))
    ((continuous_inner_integral hγ hδ hne).intervalIntegrable _ _)

include hγ hδ hγp hδp hne in
/-- Integrality of the Gauss double integral. -/
theorem exists_int_integral_density :
    ∃ k : ℤ, ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, density γ δ s t = 4 * Real.pi * k := by
  let e : V := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  choose c hc hpole _ _ using fun t => exists_isPole hγ hne e e he he t
  have hJ := continuous_inner_integral hγ hδ hne
  set S : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, ∫ s in (0 : ℝ)..1, density γ δ s t with hS
  let Φ : ℝ → ℂ := fun t => Complex.exp (((primitive γ δ (c t) t - S t) / 2 : ℝ) * Complex.I)
  have hΦ : IsLocallyConstant Φ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    obtain ⟨ε, hε, hball⟩ :=
      Metric.eventually_nhds_iff_ball.1 (eventually_isPole hγ hδ hγp (hpole t))
    filter_upwards [Metric.ball_mem_nhds t hε] with u hu
    obtain ⟨k, hk⟩ := primitive_sub hγ hγp hne (hc u) (hc t) (hpole u) (hball u hu)
    have hd : ∀ x ∈ Metric.ball t ε,
        HasDerivAt (fun x => primitive γ δ (c t) x - S x) 0 x := fun x hx => by
      have h2 := (hasDerivAt_primitive hγ hδ hγp hne (hc t) (hball x hx)).sub
        (hJ.integral_hasStrictDerivAt 0 x).hasDerivAt
      exact h2.congr_deriv (sub_self _)
    have hconst : primitive γ δ (c t) u - S u = primitive γ δ (c t) t - S t :=
      Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t ε).isPreconnected
        (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => (hd x hx).deriv) hu (Metric.mem_ball_self hε)
    simp only [Φ]
    rw [show (primitive γ δ (c u) u - S u) / 2 =
      (primitive γ δ (c t) t - S t) / 2 + k * (2 * Real.pi) by linarith]
    push_cast
    rw [add_mul, Complex.exp_add, show (k : ℂ) * (2 * Real.pi) * Complex.I =
      k * (2 * Real.pi * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h01 : Φ 1 = Φ 0 := hΦ.apply_eq_of_isPreconnected isPreconnected_univ trivial trivial
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h01
  have him := congrArg Complex.im hk
  simp at him
  have hp1 : IsPole γ δ (c 1) 0 := fun s => by simpa [hδp.eq] using hpole 1 s
  obtain ⟨j, hj⟩ := primitive_sub hγ hγp hne (hc 1) (hc 0) hp1 (hpole 0)
  have hprim : primitive γ δ (c 1) 1 = primitive γ δ (c 1) 0 := by simp [primitive, hδp.eq]
  have hS0 : S 0 = 0 := by simp [hS]
  refine ⟨j - k, ?_⟩
  show S 1 = _
  push_cast
  linarith

end Loops

end Canon.GaussIntegral
