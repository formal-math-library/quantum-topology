/-
Solutions in the slices of each other agree.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SliceVariation
import Canon.Lemmas.SeibergWitten.VortexSurface.SlicePhase
import Canon.Lemmas.SeibergWitten.VortexSurface.ClosePairs

/-!
# Solutions in slices

On a closed framed three-manifold let two solutions of the Seiberg-Witten equations on the line be
close, the second one in a moving gauge, and let their difference lie in the slices of the gauge
transformations.  If the linearised equations have an estimate for clocks that do not see the
difference, then the solutions agree.

## Main definition

* `SeibergWitten.VortexSurface.orbitVariation`: infinitesimal gauge transformations of a path.

## Main result

* `SeibergWitten.VortexSurface.exists_eq_of_slices`
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

omit [T2Space Y] [CompactSpace Y] in
/-- Triples in mean square. -/
private theorem integral_extendedSection (v : MonopoleFloer.Field Y) :
    ∫ y, ‖extendedSection (0, v) y‖ ^ 2 ∂frameVolume e = fieldInner e v v := by
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [← real_inner_self_eq_norm_sq, inner_extendedSection, Pi.zero_apply, mul_zero, zero_add]

omit [T2Space Y] in
include he in
/-- The scalar product of a pair with itself is at most the square of its norm. -/
private theorem fieldInner_self_le {v : MonopoleFloer.Field Y} (hv : IsSmoothField v) :
    fieldInner e v v ≤ fieldNorm e 0 v ^ 2 := by
  rw [fieldNorm_zero_sq]
  refine integral_mono (integrable_frameVolume he (continuous_fieldInner hv hv))
    (integrable_frameVolume he ((hv.2.continuous.norm.fun_pow 2).add
      (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hv.1.continuous).pow 2)))
        fun y => ?_
  have h1 : 0 ≤ ∑ i, v.1 y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  simp only [real_inner_self_eq_norm_sq, ← sq]
  linarith

variable (he u) in
/-- The infinitesimal gauge transformation by `f` of the path `x`. -/
def orbitVariation (x : ℝ → MonopoleFloer.Field Y) (f : ℝ → Y → ℝ) (t : ℝ) (y : Y) : SpinorPair :=
  WithLp.toLp 2 (star (pathGradient e f t y),
    f t y • spinorSMul (direction he u y) Complex.I ((x t).2 y))

omit [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y] in
/-- Gauge directions as sections. -/
private theorem extendedSection_orbitDirection (x : ℝ → MonopoleFloer.Field Y) (f : ℝ → Y → ℝ)
    (t : ℝ) (y : Y) : extendedSection (fun y => -deriv (fun s => f s y) t,
      orbitDirection he u (x t) (f t)) y = orbitVariation he u x f t y := by
  rw [extendedSection_apply]
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ rfl)
  rw [pathGradient_eq]
  ext <;> simp [orbitDirection, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

omit [T2Space Y] in
include he in
/-- Triples in mean square, with their first component. -/
private theorem integral_extendedSection_eq_add {c : Y → ℝ} (hc : Continuous c)
    {v : MonopoleFloer.Field Y} (hv : IsSmoothField v) :
    ∫ y, ‖extendedSection (c, v) y‖ ^ 2 ∂frameVolume e =
      ∫ y, c y ^ 2 ∂frameVolume e + fieldInner e v v := by
  rw [fieldInner, ← integral_add (integrable_frameVolume he (hc.fun_pow 2))
    (integrable_frameVolume he (continuous_fieldInner hv hv))]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [← real_inner_self_eq_norm_sq, inner_extendedSection, sq]

/-- The remainder in the equation for the difference of two solutions. -/
private theorem fieldInner_remainder_le [ConnectedSpace Y]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu0 : ∀ x, u x ≠ 0) {δ : ℝ}
    (hδ : 0 ≤ δ) {v h : MonopoleFloer.Field Y} (hv : IsSmoothField v) (hh : IsSmoothField h)
    {c : Y → ℝ} (hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ c)
    (hvh : fieldNorm e 0 v ≤ δ * fieldNorm e 0 h) (hδh : ∀ y, ‖h.2 y‖ ≤ δ) :
    (let R := v + quadraticPart he u h +
      (0, fun y => c y • spinorSMul (direction he u y) Complex.I (h.2 y));
      fieldInner e R R) ≤ (7 * δ) ^ 2 * (∫ y, c y ^ 2 ∂frameVolume e + fieldInner e h h) := by
  have hm1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  set H := fieldNorm e 0 h
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  set k : MonopoleFloer.Field Y :=
    (0, fun y => c y • spinorSMul (direction he u y) Complex.I (h.2 y))
  have hk : IsSmoothField k := ⟨contMDiff_const, hc.smul (contMDiff_spinorSMul hn contMDiff_const
    hh.2)⟩
  have hi {v : MonopoleFloer.Field Y} (hv : IsSmoothField v) :
      Integrable (fun y => ‖v.2 y‖ ^ 2 + ∑ i, v.1 y i ^ 2) (frameVolume e) :=
    integrable_frameVolume he ((hv.2.continuous.norm.fun_pow 2).add
      (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hv.1.continuous).pow 2))
  have hQ : IsSmoothField (quadraticPart he u h) := by
    obtain ⟨C, hC, hQ⟩ := exists_fieldNorm_quadraticPart_le (he := he) hn le_rfl
    exact (hQ h hh).1
  have h1 : fieldNorm e 0 (quadraticPart he u h) ≤ 2 * δ * H := by
    have h3 (y : Y) (i : Fin 3) : ‖imQ (Pi.single i 1) * (h.2 y * imQ (direction he u y))‖ =
        ‖h.2 y‖ := by
      rw [norm_mul, norm_mul, LargeField.norm_imQ (hm1 y), LargeField.norm_imQ (by simp), one_mul,
        mul_one]
    refine le_of_sq_le_sq ?_ (by positivity)
    have h4 : fieldNorm e 0 (quadraticPart he u h) ^ 2 ≤ 3 * δ ^ 2 * H ^ 2 := by
      rw [fieldNorm_zero_sq, fieldNorm_zero_sq, ← integral_const_mul]
      refine integral_mono (hi hQ) ((hi hh).const_mul _) fun y => ?_
      set b := ‖h.2 y‖
      have hb : 0 ≤ b := norm_nonneg _
      have h5 (k : Fin 3) : |(quadraticPart he u h).1 y k| ≤ b * b :=
        (abs_real_inner_le_norm _ _).trans_eq (congrArg (b * ·) (h3 y k))
      have h6 : ‖(quadraticPart he u h).2 y‖ ≤ ∑ i, |h.1 y i| / 2 * b := by
        have h6 : (quadraticPart he u h).2 y = ∑ i, (h.1 y i / 2) •
            (imQ (Pi.single i 1) * (h.2 y * imQ (direction he u y))) := rfl
        rw [h6]
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
        rw [norm_smul, h3, Real.norm_eq_abs, abs_div, abs_two]
      have h7 (k : Fin 3) : (quadraticPart he u h).1 y k ^ 2 ≤ δ ^ 2 * b ^ 2 := by
        have h7 := (h5 k).trans (mul_le_mul_of_nonneg_right (hδh y) hb)
        rw [← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h7 2
      have h8 : ‖(quadraticPart he u h).2 y‖ ^ 2 ≤ δ ^ 2 * ∑ i, h.1 y i ^ 2 := by
        have h9 : (∑ i, |h.1 y i|) ^ 2 ≤ 3 * ∑ i, h.1 y i ^ 2 := by
          simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => 1) fun i => |h.1 y i|
        have h10 : ∑ i, |h.1 y i| / 2 * b = (b / 2) * ∑ i, |h.1 y i| := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        have h11 : 0 ≤ ∑ i, h.1 y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        refine (pow_le_pow_left₀ (norm_nonneg _) (h6.trans_eq h10) 2).trans ?_
        rw [mul_pow]
        have h12 : (b / 2) ^ 2 ≤ δ ^ 2 / 4 := by nlinarith [hδh y]
        refine (mul_le_mul h12 h9 (sq_nonneg _) (by positivity)).trans ?_
        nlinarith [mul_nonneg (sq_nonneg δ) h11]
      simp only [Fin.sum_univ_three] at h8 ⊢
      linarith [h7 0, h7 1, h7 2, mul_nonneg (sq_nonneg δ) (sq_nonneg (h.1 y 0)),
        mul_nonneg (sq_nonneg δ) (sq_nonneg (h.1 y 1)),
        mul_nonneg (sq_nonneg δ) (sq_nonneg (h.1 y 2))]
    nlinarith [mul_nonneg (sq_nonneg δ) (sq_nonneg H)]
  have h2 : fieldNorm e 0 k ^ 2 ≤ δ ^ 2 * ∫ y, c y ^ 2 ∂frameVolume e := by
    rw [fieldNorm_zero_sq, ← integral_const_mul]
    refine integral_mono (hi hk) ((integrable_frameVolume he
      (hc.continuous.fun_pow 2)).const_mul _) fun y => ?_
    have h3 : ‖k.2 y‖ = |c y| * ‖h.2 y‖ := by
      rw [norm_smul, norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) Complex.norm_I,
        Real.norm_eq_abs]
    have h4 : ∑ i, k.1 y i ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by simp [k]
    simp only [h3, h4, mul_pow, sq_abs, add_zero]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hδh y) 2) (sq_nonneg _)
  have hvQ : IsSmoothField (v + quadraticPart he u h) := ⟨hv.1.add hQ.1, hv.2.add hQ.2⟩
  have h3 := (fieldNorm_add_le he 0 hvQ hk).trans
    (add_le_add_left ((fieldNorm_add_le he 0 hv hQ).trans (add_le_add hvh h1)) _)
  have h4 := fieldNorm_zero_sq_le_fieldInner he hh
  set I := fieldInner e h h
  set J := ∫ y, c y ^ 2 ∂frameVolume e
  have hJ : 0 ≤ J := integral_nonneg fun y => sq_nonneg _
  have hI : 0 ≤ I := by nlinarith [sq_nonneg H]
  have hk0 : 0 ≤ fieldNorm e 0 k := Real.sqrt_nonneg _
  have hR : IsSmoothField (v + quadraticPart he u h + k) := ⟨hvQ.1.add hk.1, hvQ.2.add hk.2⟩
  refine (fieldInner_self_le (he := he) hR).trans
    ((pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2).trans ?_)
  have h5 : (δ * H + 2 * δ * H + fieldNorm e 0 k) ^ 2 ≤
      12 * (δ * H) ^ 2 + 4 * fieldNorm e 0 k ^ 2 := by
    nlinarith [sq_nonneg (δ * H - fieldNorm e 0 k)]
  nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg δ), mul_nonneg (sq_nonneg δ) hJ,
    mul_nonneg (sq_nonneg δ) hI]

section Slices

variable [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

omit [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] in
/-- Gauge directions of test functions are test fields. -/
private theorem isTestField_orbitVariation {x : ℝ → MonopoleFloer.Field Y} (hx : IsSmoothFamily x)
    {f : ℝ → Y → ℝ} (hf : IsTestField univ f) : IsTestField univ (orbitVariation he u x f) := by
  obtain ⟨o, e', he'⟩ := FrameHodge.exists_orientedFrame he
  subst he'
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => extendedSection
      (fun y => -deriv (fun s => f s y) p.1, orbitDirection he u (x p.1) (f p.1)) p.2 :=
    (isSmoothFamily_extendedSection_iff (w := fun t => (fun y => -deriv (fun s => f s y) t,
      orbitDirection he u (x t) (f t)))).2 ⟨(FarTopology.InstantonClosed.contMDiff_timeDeriv
        hf.1).neg, isSmoothFamily_orbitDirection hn hx hf.1⟩
  simp only [extendedSection_orbitDirection] at h1
  refine ⟨h1, hf.2.1.mono' fun p hp => ?_, subset_univ _⟩
  by_contra h2
  have h3 := notMem_tsupport_iff_eventuallyEq.1 h2
  have h4 : pathGradient e'.toFun f p.1 p.2 = 0 := by
    rw [pathGradient]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [pathDeriv_congr (g := fun _ _ => 0) h3]
    simp [pathDeriv, frameDeriv_fun_const]
  refine hp ?_
  have h5 : f p.1 p.2 = 0 := h3.self_of_nhds
  simp [orbitVariation, h4, h5]

/-- The difference of two solutions nearly solves the linearised equations. -/
private theorem integral_offGauge_sub_le {N δ : ℝ} (hδ : 0 ≤ δ)
    {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hq : IsTame he u q) {a : Y → Fin 3 → ℝ}
    {x x' : ℝ → MonopoleFloer.Field Y} (hx : IsSmoothFamily x) (hx' : IsSmoothFamily x')
    {c : ℝ → Y → ℝ} (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2)
    {t : ℝ} (hxt : timeDeriv 1 x t = -(MonopoleFloer.gradient he u q (x t) + (a, 0)))
    (hxt' : timeDeriv 1 x' t = -(MonopoleFloer.gradient he u q (x' t) + (a, 0)) -
      orbitDirection he u (x' t) (c t)) (hcl : AreClose he u q N δ (x t) (x' t)) :
    ∫ y, ‖offGauge (pathHessian he u 1 (fun t y => imQ ((x t).1 y)) (fun t => (x t).2)
      (fun t => extendedSection (c t, x' t - x t)) t y)‖ ^ 2 ∂frameVolume e ≤
        (7 * δ) ^ 2 * ∫ y, ‖extendedSection (c t, x' t - x t) y‖ ^ 2 ∂frameVolume e := by
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  have hct : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (c t) := hc.comp (contMDiff_const.prodMk contMDiff_id)
  have hh : IsSmoothField (x' t - x t) :=
    isSmoothField_sub (isSmoothField_slice hx' t) (isSmoothField_slice hx t)
  simp only [offGauge_pathHessian_sub hu hu0 hx hx' hc hxt hxt', norm_neg]
  rw [integral_extendedSection, integral_extendedSection_eq_add (he := he) hct.continuous hh]
  exact fieldInner_remainder_le hn hu0 hδ (isSmoothField_sub
    (isSmoothField_apply hq.smooth (isSmoothField_slice hx' t))
      (isSmoothField_apply hq.smooth (isSmoothField_slice hx t))) hh hct hcl.apply_sub_le
        fun y => (hcl.norm_le y).2.2

omit [ConnectedSpace Y] in
/-- Gauge directions nearly solve the linearised equations. -/
private theorem integral_offGauge_orbitVariation_le {N δ : ℝ}
    {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hq : IsTame he u q) {a : Y → Fin 3 → ℝ}
    {x x' : ℝ → MonopoleFloer.Field Y} (hx : IsSmoothFamily x) {f : ℝ → Y → ℝ}
    (hf : IsTestField univ f) {t : ℝ}
    (hxt : timeDeriv 1 x t = -(MonopoleFloer.gradient he u q (x t) + (a, 0)))
    (hcl : AreClose he u q N δ (x t) (x' t)) :
    ∫ y, ‖offGauge (pathHessian he u 1 (fun t y => imQ ((x t).1 y)) (fun t => (x t).2)
      (orbitVariation he u x f) t y)‖ ^ 2 ∂frameVolume e ≤
        (7 * δ) ^ 2 * ∫ y, ‖offGauge (orbitVariation he u x f t y)‖ ^ 2 ∂frameVolume e := by
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  have hxs := isSmoothField_slice hx t
  have h1 : orbitVariation he u x f = fun t => extendedSection (fun y => -deriv (fun s => f s y) t,
      orbitDirection he u (x t) (f t)) :=
    funext₂ fun t y => (extendedSection_orbitDirection x f t y).symm
  have h2 : IsSmoothField (orbitDirection he u (x t) (f t)) :=
    isSmoothField_orbitDirection (hf.1.comp (contMDiff_const.prodMk contMDiff_id)) hn hxs
  simp only [h1, offGauge_pathHessian_orbitDirection hu hu0 hq hx hf.1 hxt, norm_neg,
    offGauge_extendedSection, integral_extendedSection]
  refine (fieldInner_self_le (he := he) (isSmoothField_fieldDerivative hq.smooth hxs h2)).trans
    ((pow_le_pow_left₀ (Real.sqrt_nonneg _) (hcl.fieldDerivative_le _ h2) 2).trans ?_)
  have h3 := fieldNorm_zero_sq_le_fieldInner he h2
  have h4 : 0 ≤ fieldNorm e 0 (orbitDirection he u (x t) (f t)) ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg δ), mul_nonneg (sq_nonneg δ) h4]

/-- **Solutions with the same clocks in the slices of each other agree.** -/
theorem exists_eq_of_slices {N K : ℝ} (hN : 0 < N) (hK : 0 ≤ K) : ∃ δ > 0,
    ∀ (q : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y) (a : ℝ → Y → Fin 3 → ℝ)
      (x x' : ℝ → MonopoleFloer.Field Y) (c : ℝ → Y → ℝ) {m : ℕ} (W : Fin m → ℝ → Y → SpinorPair),
      (∀ t, IsTame he u (q t)) → (∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (a t)) →
      IsSmoothFamily x → IsSmoothFamily x' →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => c p.1 p.2) →
      (∀ t, timeDeriv 1 x t = -(MonopoleFloer.gradient he u (q t) (x t) + (a t, 0))) →
      (∀ t, timeDeriv 1 x' t = -(MonopoleFloer.gradient he u (q t) (x' t) + (a t, 0)) -
        orbitDirection he u (x' t) (c t)) →
      (∀ t, AreClose he u (q t) N δ (x t) (x' t)) →
      (∀ t f, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
        fieldInner e (x' t - x t) (orbitDirection he u 0 f) = 0) →
      (∀ t, fieldInner e (x' t) (orbitDirection he u (x t) fun _ => 1) = 0) →
      (∀ i, Continuous fun p : ℝ × Y => W i p.1 p.2) →
      (∀ i, HasCompactSupport fun p : ℝ × Y => W i p.1 p.2) →
      (∀ U : ℝ → Y → SpinorPair, IsTestField univ U → pathMean e U ≤
        K * (pathMean e (pathHessian he u 1 (fun t y => imQ ((x t).1 y)) (fun t => (x t).2) U) +
          ‖fun i => ∫ p : ℝ × Y, ⟪W i p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e))‖)) →
      (∀ i, ∫ p : ℝ × Y, ⟪W i p.1 p.2, extendedSection (c p.1, x' p.1 - x p.1) p.2⟫
        ∂(volume.prod (frameVolume e)) = 0) →
      (∀ f, IsTestField univ f → ∀ i, ∫ p : ℝ × Y, ⟪W i p.1 p.2,
        orbitVariation he u x f p.1 p.2⟫ ∂(volume.prod (frameVolume e)) = 0) →
      (∀ h : ℝ → Y → ℝ, IsTestField univ h → ∀ τ > 0, ∃ f, IsTestField univ f ∧
        pathMean e (fun t y => h t y - (pathHessian he u 1 (fun t y => imQ ((x t).1 y))
          (fun t => (x t).2) (orbitVariation he u x f) t y).fst.re) ≤ τ) →
      x' = x ∧ c = 0 := by
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  obtain ⟨C₁, hC₁, h1⟩ := exists_fieldNorm_le_sub_orbitDirection (he := he) hu hu0 N
  obtain ⟨C₂, hC₂, h2⟩ := exists_integral_sq_le_of_slice (he := he) hu hu0 (κ := 1 / N)
    (by positivity) N (N + 1)
  set C := 2 * C₁ + 4 * C₂ + 1
  have hC : 0 < C ^ 2 + C + 1 := by positivity
  refine ⟨min 1 (1 / (14 * (K + 1) * (C ^ 2 + C + 1))), by positivity, ?_⟩
  set δ := min 1 (1 / (14 * (K + 1) * (C ^ 2 + C + 1)))
  intro q a x x' c m W hq ha hx hx' hc hxt hxt' hcl hs hs1 hW hWc hKU hWV hG hG1
  have hδ : 0 < δ := by positivity
  have hh : IsSmoothFamily fun t => x' t - x t := ⟨hx'.1.sub hx.1, hx'.2.sub hx.2⟩
  have hht (t : ℝ) := isSmoothField_slice hh t
  have hct (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (c t) :=
    hc.comp (contMDiff_const.prodMk contMDiff_id)
  -- the phase is bounded by the variation
  have h3 (t : ℝ) : ∫ y, c t y ^ 2 ∂frameVolume e ≤ C₂ * fieldNorm e 0 (x' t - x t) ^ 2 := by
    obtain ⟨-, h4, -, h5, h6, h7, h8⟩ := hcl t
    refine h2 (q t) (a t) x x' (c t) t (hq t) (ha t) hx hx' (hct t) (hxt t) (hxt' t)
      (fun y => ⟨(h5 y).1, (h5 y).2.1⟩) (fun s => hs s _ (hct t)) hs1 h6
      (h4.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)))
      ⟨h7.trans (by linarith), h8.trans (by linarith)⟩
    exact (min_le_left _ _).trans (by linarith)
  have h4 (t : ℝ) := integral_extendedSection_eq_add (he := he) (hct t).continuous (hht t)
  have h5 (t : ℝ) := fieldNorm_zero_sq_le_fieldInner he (hht t)
  have h6 (t : ℝ) : 0 ≤ fieldInner e (x' t - x t) (x' t - x t) := by
    nlinarith [h5 t, sq_nonneg (fieldNorm e 0 (x' t - x t))]
  have key : (fun t => extendedSection (c t, x' t - x t)) = 0 := by
    have hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
        fun p : ℝ × Y => extendedSection (c p.1, x' p.1 - x p.1) p.2 :=
      (isSmoothFamily_extendedSection_iff (w := fun t => (c t, x' t - x t))).2 ⟨hc, hh⟩
    refine eq_zero_of_slices (A := fun t y => imQ ((x t).1 y)) (φ := fun t => (x t).2)
      (V := fun t => extendedSection (c t, x' t - x t)) (W := W) (G := orbitVariation he u x)
      (K := K) (C := C) (η := 7 * δ) (M := (C₂ + 1) * δ ^ 2) he hu hu0
      (imQCLM.contMDiff.comp hx.1) hx.2 hV hW hK (by positivity) (by positivity) ?_ hKU
      (fun f hf => ⟨isTestField_orbitVariation hu hu0 hx hf, hG f hf⟩) hG1 (fun t =>
        integral_offGauge_sub_le hu hu0 hδ.le (hq t) hx hx' hc (hxt t) (hxt' t) (hcl t))
      (fun f hf t => integral_offGauge_orbitVariation_le hu hu0 (hq t) hx hf (hxt t) (hcl t))
      (fun f hf r t => ?_) (fun t => ?_) hWc hWV fun t => ?_
    · have h7 : δ * (14 * (K + 1) * (C ^ 2 + C + 1)) ≤ 1 :=
        (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      nlinarith [mul_pos hδ hC]
    · have hft : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f t) := hf.1.comp (contMDiff_const.prodMk contMDiff_id)
      have hxs := isSmoothField_slice hx t
      have hr := isSmoothField_smul (hht t) r
      have ho := isSmoothField_orbitDirection hft hn hxs
      have ho1 : IsSmoothField (orbitDirection he u (x t) fun _ => 1) :=
        isSmoothField_orbitDirection contMDiff_const hn hxs
      have h7 : fieldInner e (x t) (orbitDirection he u (x t) fun _ => 1) = 0 := by
        rw [fieldInner_orbitDirection_one]
        simp only [FurtherProofs.MonopoleKnot.inner_spinorSMul_I, integral_zero]
      have h8 := h1 (x t) (r • (x' t - x t)) (f t) hxs hr hft (fun y => ((hcl t).norm_le y).1)
        (by rw [fieldInner_smul_left, hs t _ hft, mul_zero]) (by
          rw [fieldInner_smul_left, fieldInner_sub_left he (isSmoothField_slice hx' t) hxs ho1, hs1,
            h7, sub_zero, mul_zero])
      have h9 (y : Y) : offGauge (r • extendedSection (c t, x' t - x t) y) =
          extendedSection (0, r • (x' t - x t)) y := by
        have h9 := congrFun (map_smul extendedSection r ((0 : Y → ℝ), x' t - x t)) y
        rw [Prod.smul_mk, smul_zero] at h9
        rw [map_smul, offGauge_extendedSection, h9]
        rfl
      have h10 (y : Y) : offGauge (r • extendedSection (c t, x' t - x t) y -
          orbitVariation he u x f t y) =
            extendedSection (0, r • (x' t - x t) - orbitDirection he u (x t) (f t)) y := by
        have h10 := congrFun (map_sub extendedSection ((0 : Y → ℝ), r • (x' t - x t))
          (0, orbitDirection he u (x t) (f t))) y
        rw [Prod.mk_sub_mk, sub_zero] at h10
        rw [map_sub, h9, ← extendedSection_orbitDirection, offGauge_extendedSection, h10]
        rfl
      simp only [h9, h10, integral_extendedSection]
      have hw := isSmoothField_sub hr ho
      set w := r • (x' t - x t) - orbitDirection he u (x t) (f t)
      have h11 := fieldNorm_zero_sq_le_fieldInner he hw
      have h12 : fieldNorm e 0 (r • (x' t - x t)) ^ 2 ≤ (C₁ * fieldNorm e 0 w) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h8 2
      have h13 : 0 ≤ fieldInner e w w := by nlinarith [sq_nonneg (fieldNorm e 0 w)]
      have h14 : 4 * C₁ ^ 2 ≤ C ^ 2 := by nlinarith [mul_nonneg hC₁ hC₂]
      rw [mul_pow] at h12
      linarith [fieldInner_self_le (he := he) hr, mul_le_mul_of_nonneg_left h11 (sq_nonneg C₁),
        mul_le_mul_of_nonneg_right h14 h13]
    · simp only [offGauge_extendedSection]
      rw [h4, integral_extendedSection]
      have h7 : 4 * C₂ + 1 ≤ C ^ 2 := by nlinarith
      linarith [h3 t, mul_le_mul_of_nonneg_left (h5 t) hC₂, mul_le_mul_of_nonneg_right h7 (h6 t)]
    · have h7 : fieldNorm e 0 (x' t - x t) ^ 2 ≤ δ ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (hcl t).sub_le 2
      have h8 := fieldInner_self_le (he := he) (hht t)
      rw [h4]
      linarith [h3 t, mul_le_mul_of_nonneg_left h7 hC₂]
  have h7 (t : ℝ) : (c t, x' t - x t) = 0 :=
    extendedSection.injective ((congrFun key t).trans (map_zero extendedSection).symm)
  exact ⟨funext fun t => sub_eq_zero.1 (congrArg Prod.snd (h7 t)),
    funext fun t => congrArg Prod.fst (h7 t)⟩

end Slices

end SeibergWitten.VortexSurface
