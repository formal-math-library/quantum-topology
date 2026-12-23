/-
Maps to the sphere which agree outside a compact set: the difference of their pairings is a
multiple of the area of the sphere.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.CircleSphere
import Canon.Lemmas.Manifold.FrameJacobianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Canon.Lemmas.Manifold.FrameJacobianIntegral.Sheets

/-!
# Integrality of the difference of two pairings

The difference of the pairings of two maps to the sphere is that of two bumps near a point of the
circle times the sphere.  At a regular point of both maps each bump integrates to the signed
count of the preimages times the area of the sphere, so the difference of the pairings is an
integral multiple of `4π`.

## Main results

* `SeibergWitten.Cylinder.frameCurl_angularForm_eq_zero`: the form of a map to the circle is
  closed, without compactness.
* `SeibergWitten.Cylinder.exists_regular_point`: every open set holds regular points.
* `SeibergWitten.Cylinder.exists_int_integral_bump`: the count of the preimages of one.
* `SeibergWitten.Cylinder.exists_int_integral_pairing_sub`: the difference of two pairings.
-/

open scoped Manifold ContDiff Topology Matrix Real
open Set Filter Manifold Matrix MeasureTheory Module

noncomputable section

namespace SeibergWitten.Cylinder

/-! ### The bump of mass `4π` -/

/-- The derivative of a step from `0` to `1` integrates to one. -/
theorem integral_deriv_step {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S) {δ : ℝ}
    (hS0 : ∀ t ≤ -δ, S t = 0) (hS1 : ∀ t, δ ≤ t → S t = 1) : ∫ t, deriv S t = 1 := by
  have hsupp : HasCompactSupport (deriv S) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -δ) (b := δ)) fun t ht => ?_
    rcases not_and_or.1 ht with h | h
    · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)), deriv_const]
      filter_upwards [gt_mem_nhds (not_le.1 h)] with z hz using hS0 z hz.le
    · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)), deriv_const]
      filter_upwards [lt_mem_nhds (not_le.1 h)] with z hz using hS1 z hz.le
  rw [integral_of_hasDerivAt_of_tendsto
    (fun t => (hS.differentiable (by simp) t).hasDerivAt)
    ((hS.continuous_deriv (by simp)).integrable_of_hasCompactSupport hsupp)
    (tendsto_const_nhds.congr' (EventuallyEq.symm
      ((eventually_le_atBot (-δ)).mono fun t ht => hS0 t ht)))
    (tendsto_const_nhds.congr' (EventuallyEq.symm
      ((eventually_ge_atTop δ).mono fun t ht => hS1 t ht))), sub_zero]

/-- The bump of the sphere in the coordinates of the plane is smooth and vanishes away from the
origin. -/
theorem contDiff_radial {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {z₀ : ℝ} (hz₀ : 0 < z₀)
    (hχ0 : ∀ z ≤ z₀, χ z = 0) :
    ContDiff ℝ ∞ (fun w => (χ √(1 - w) + deriv χ √(1 - w) * (1 + √(1 - w))) / √(1 - w)) ∧
      ∀ w, 1 - z₀ ^ 2 < w →
        (χ √(1 - w) + deriv χ √(1 - w) * (1 + √(1 - w))) / √(1 - w) = 0 := by
  have hzero : ∀ w, 1 - z₀ ^ 2 < w →
      (χ √(1 - w) + deriv χ √(1 - w) * (1 + √(1 - w))) / √(1 - w) = 0 := by
    intro w hw
    have hlt : √(1 - w) < z₀ := (Real.sqrt_lt' hz₀).2 (by linarith)
    rw [hχ0 _ hlt.le, Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)), deriv_const]
    · simp
    · filter_upwards [gt_mem_nhds hlt] with z hz using hχ0 z hz.le
  refine ⟨contDiff_iff_contDiffAt.2 fun w => ?_, hzero⟩
  rcases lt_or_ge w 1 with hw | hw
  · have hs : ContDiffAt ℝ ∞ (fun w => √(1 - w)) w :=
      (Real.contDiffAt_sqrt (by linarith)).comp w (contDiffAt_const.sub contDiffAt_id)
    exact ((hχ.contDiffAt.comp w hs).add ((((contDiff_infty_iff_deriv.1 hχ).2).contDiffAt.comp
      w hs).mul (contDiffAt_const.add hs))).div hs (Real.sqrt_pos.2 (by linarith)).ne'
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (show 1 - z₀ ^ 2 < w by
      have := pow_pos hz₀ 2
      linarith)] with v hv using hzero v hv

/-- The bump of the sphere integrates to the area `4π` over the plane. -/
theorem integral_radial {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {z₀ : ℝ} (hz₀ : 0 < z₀) (hz₁ : z₀ < 1)
    (hχ0 : ∀ z ≤ z₀, χ z = 0) (hχ1 : χ 1 = 1) :
    ∫ v : ℝ × ℝ, (χ √(1 - (v.1 ^ 2 + v.2 ^ 2)) + deriv χ √(1 - (v.1 ^ 2 + v.2 ^ 2)) *
        (1 + √(1 - (v.1 ^ 2 + v.2 ^ 2)))) / √(1 - (v.1 ^ 2 + v.2 ^ 2)) = 4 * π := by
  obtain ⟨hqs, hq0⟩ := contDiff_radial hχ hz₀ hχ0
  set q : ℝ → ℝ := fun w => (χ √(1 - w) + deriv χ √(1 - w) * (1 + √(1 - w))) / √(1 - w)
  set G : ℝ → ℝ := fun r => -(χ √(1 - r ^ 2) * (1 + √(1 - r ^ 2))) with hG
  have hGc : Continuous G := by
    have := hχ.continuous
    fun_prop
  have hbig : ∀ r, 1 ≤ r → ∀ᶠ s in 𝓝 r, G s = 0 := fun r hr => by
    have h1 : 1 - z₀ ^ 2 < r ^ 2 := by nlinarith
    filter_upwards [(continuous_pow 2).continuousAt.eventually (lt_mem_nhds h1)] with s hs
    simp only [hG]
    rw [hχ0 _ ((Real.sqrt_lt' hz₀).2 (by linarith)).le]
    ring
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt G (r * q (r ^ 2)) r := by
    intro r hr
    rw [mem_Ioi] at hr
    rcases lt_or_ge r 1 with h1 | h1
    · have hpos : (0 : ℝ) < 1 - r ^ 2 := by nlinarith
      have hs : HasDerivAt (fun s => √(1 - s ^ 2)) (-r / √(1 - r ^ 2)) r := by
        have h := ((hasDerivAt_pow 2 r).const_sub 1).sqrt hpos.ne'
        refine h.congr_deriv ?_
        rw [Nat.cast_ofNat, pow_one]
        field_simp
      have hc := (hχ.differentiable (by simp) (√(1 - r ^ 2))).hasDerivAt.comp r hs
      refine (hc.mul (hs.const_add 1)).neg.congr_deriv ?_
      simp only [q, Function.comp_apply]
      field_simp
      ring
    · have h2 : 1 - z₀ ^ 2 < r ^ 2 := by nlinarith
      rw [show q (r ^ 2) = 0 from hq0 _ h2, mul_zero]
      exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq (hbig r h1)
  have hint : IntegrableOn (fun r => r * q (r ^ 2)) (Ioi 0) := by
    refine ((Continuous.mul continuous_id (hqs.continuous.comp (continuous_pow 2))
      ).integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ))
        (b := 1)) fun r hr => ?_)).integrableOn
    have h2 : 1 - z₀ ^ 2 < r ^ 2 := by
      rcases not_and_or.1 hr with h | h <;> nlinarith [not_le.1 h]
    simp [show q (r ^ 2) = 0 from hq0 _ h2]
  have htend : Tendsto G atTop (𝓝 0) := tendsto_const_nhds.congr' (EventuallyEq.symm
    ((eventually_ge_atTop (1 : ℝ)).mono fun r hr => (hbig r hr).self_of_nhds))
  have hline := integral_Ioi_of_hasDerivAt_of_tendsto hGc.continuousWithinAt hderiv hint htend
  have hG0 : G 0 = -2 := by simp [hG, hχ1]; norm_num
  rw [← integral_comp_polarCoord_symm fun v : ℝ × ℝ => q (v.1 ^ 2 + v.2 ^ 2)]
  have hpt : ∀ p : ℝ × ℝ, p.1 • (fun v : ℝ × ℝ => q (v.1 ^ 2 + v.2 ^ 2)) (polarCoord.symm p) =
      (p.1 * q (p.1 ^ 2)) * (fun _ : ℝ => (1 : ℝ)) p.2 := fun p => by
    simp only [polarCoord_symm_apply, smul_eq_mul, mul_one]
    congr 2
    linear_combination (p.1 ^ 2) * Real.cos_sq_add_sin_sq p.2
  simp only [hpt, polarCoord_target]
  rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun r => r * q (r ^ 2)) (fun _ => (1 : ℝ)),
    hline, hG0, setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]),
    smul_eq_mul]
  ring

/-- The bump of the circle times the sphere integrates to `4π` over space. -/
theorem integral_box_bump {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S) {δ : ℝ}
    (hS0 : ∀ t ≤ -δ, S t = 0) (hS1 : ∀ t, δ ≤ t → S t = 1) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {z₀ : ℝ} (hz₀ : 0 < z₀) (hz₁ : z₀ < 1) (hχ0 : ∀ z ≤ z₀, χ z = 0) (hχ1 : χ 1 = 1) :
    ∫ u : EuclideanSpace ℝ (Fin 3), deriv S (u 0) *
        ((χ √(1 - (u 1 ^ 2 + u 2 ^ 2)) + deriv χ √(1 - (u 1 ^ 2 + u 2 ^ 2)) *
          (1 + √(1 - (u 1 ^ 2 + u 2 ^ 2)))) / √(1 - (u 1 ^ 2 + u 2 ^ 2))) = 4 * π := by
  set P : ℝ × ℝ → ℝ := fun v => (χ √(1 - (v.1 ^ 2 + v.2 ^ 2)) +
    deriv χ √(1 - (v.1 ^ 2 + v.2 ^ 2)) * (1 + √(1 - (v.1 ^ 2 + v.2 ^ 2)))) /
      √(1 - (v.1 ^ 2 + v.2 ^ 2))
  have h1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp'
    (fun v : Fin 3 → ℝ => deriv S (v 0) * P (v 1, v 2))
  have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).integral_comp'
    (fun z : ℝ × (Fin 2 → ℝ) => deriv S z.1 * P (z.2 0, z.2 1))
  have h3 := (volume_preserving_finTwoArrow ℝ).integral_comp' (fun v : ℝ × ℝ => P v)
  simp only [MeasurableEquiv.finTwoArrow_apply] at h3
  refine h1.trans (h2.trans ?_)
  rw [Measure.volume_eq_prod, integral_prod_mul (deriv S) fun w : Fin 2 → ℝ => P (w 0, w 1),
    integral_deriv_step hS hS0 hS1, h3, integral_radial hχ hz₀ hz₁ hχ0 hχ1, one_mul]

/-! ### The chart of the circle times the sphere -/

/-- In the basis `a`, `p × a` of the plane orthogonal to `p`, the oriented area of two vectors
tangent to the sphere at `n`. -/
theorem mul_sub_mul_eq_dotProduct {n p a X Y : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (ha : a ⬝ᵥ a = 1)
    (hpa : p ⬝ᵥ a = 0) (hX : n ⬝ᵥ X = 0) (hY : n ⬝ᵥ Y = 0) :
    (X ⬝ᵥ a) * (Y ⬝ᵥ (p ⨯₃ a)) - (Y ⬝ᵥ a) * (X ⬝ᵥ (p ⨯₃ a)) =
      (n ⬝ᵥ p) * (n ⬝ᵥ (X ⨯₃ Y)) := by
  rw [← dotProduct_cross_eq_mul hn hX hY]
  linear_combination (norm := (simp only [dotProduct, Fin.sum_univ_three, cross_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring))
    (p ⬝ᵥ (X ⨯₃ Y)) * ha - (a ⬝ᵥ (X ⨯₃ Y)) * hpa

/-- The coordinates of a point of the sphere in the basis `a`, `p × a`, `p`. -/
theorem sq_add_sq_add_sq_eq_one {n p a : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hp : p ⬝ᵥ p = 1)
    (ha : a ⬝ᵥ a = 1) (hpa : p ⬝ᵥ a = 0) :
    (n ⬝ᵥ a) ^ 2 + (n ⬝ᵥ (p ⨯₃ a)) ^ 2 + (n ⬝ᵥ p) ^ 2 = 1 := by
  linear_combination (norm := (simp only [dotProduct, Fin.sum_univ_three, cross_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring))
    hn + ((n ⬝ᵥ n) * (a ⬝ᵥ a) - (n ⬝ᵥ a) ^ 2) * hp + ((n ⬝ᵥ n) - (n ⬝ᵥ p) ^ 2) * ha +
      (2 * (n ⬝ᵥ p) * (n ⬝ᵥ a) - (n ⬝ᵥ n) * (p ⬝ᵥ a)) * hpa

/-- Over a direction near the vertical a horizontal point of the sphere has small height. -/
theorem dotProduct_sq_le_of_horizontal {n p : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hn2 : n 2 = 0) :
    (n ⬝ᵥ p) ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 := by
  simp only [dotProduct, Fin.sum_univ_three, hn2, zero_mul, add_zero] at hn ⊢
  nlinarith [sq_nonneg (n 0 * p 1 - n 1 * p 0)]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {θ : M → ℂ} {n : M → Fin 3 → ℝ}

/-- The angle and two heights form a chart map, smooth off the cut, whose Jacobian along the
frame is the height over `p` times the pairing. -/
theorem det_frameDeriv_chartMap (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1) {c : ℂ}
    (hc : ‖c‖ = 1) (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1)
    {p a : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) (hpa : p ⬝ᵥ a = 0) {x : M}
    (hx : θ x * c ∈ Complex.slitPlane) :
    ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun y => (EuclideanSpace.equiv (Fin 3) ℝ).symm
        ![(θ y * c).arg / (2 * π), n y ⬝ᵥ a, n y ⬝ᵥ (p ⨯₃ a)]) x ∧
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (fun i => frameDeriv e i
          (fun y => (EuclideanSpace.equiv (Fin 3) ℝ).symm
            ![(θ y * c).arg / (2 * π), n y ⬝ᵥ a, n y ⬝ᵥ (p ⨯₃ a)]) x) =
        (n x ⬝ᵥ p) *
          ∑ k, angularForm I θ x (fun _ => e k x) * areaComponent e n (k + 1) (k + 2) x := by
  set F : M → EuclideanSpace ℝ (Fin 3) := fun y => (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![(θ y * c).arg / (2 * π), n y ⬝ᵥ a, n y ⬝ᵥ (p ⨯₃ a)] with hF
  obtain ⟨hs, hd⟩ := frameDeriv_arg (e := e) hθ hθ1 hc hx
  have hFs : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ F x := by
    refine ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contDiffAt).comp_contMDiffAt
      (contMDiffAt_pi_space.2 fun j => ?_)
    fin_cases j
    · simpa using hs
    · simpa using (contMDiff_dotProduct hn contMDiff_const) x
    · simpa using (contMDiff_dotProduct hn contMDiff_const) x
  refine ⟨hFs, ?_⟩
  have hnd : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) n x := (hn x).mdifferentiableAt (by simp)
  have hdot : ∀ (v : Fin 3 → ℝ) i,
      frameDeriv e i (fun y => n y ⬝ᵥ v) x = frameDeriv e i n x ⬝ᵥ v := fun v i => by
    rw [frameDeriv_fun_dotProduct e i hnd (contMDiff_const.mdifferentiableAt (n := ∞) (by simp)),
      frameDeriv_fun_const, dotProduct_zero, zero_add]
  have hcomp : ∀ i j, (frameDeriv e i F x) j = frameDeriv e i (fun y => F y j) x := fun i j =>
    (frameDeriv_clm_apply e i (EuclideanSpace.proj (𝕜 := ℝ) j)
      (hFs.mdifferentiableAt (by simp))).symm
  have htan : ∀ l, n x ⬝ᵥ frameDeriv e l n x = 0 := fun l => by
    have h := frameDeriv_fun_dotProduct e l hnd hnd
    rw [show (fun y => n y ⬝ᵥ n y) = fun _ => (1 : ℝ) from funext hn1, frameDeriv_fun_const,
      dotProduct_comm (frameDeriv e l n x)] at h
    linarith
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]
  have hr0 : ∀ i, (frameDeriv e i F x) 0 = angularForm I θ x (fun _ => e i x) := fun i =>
    (hcomp i 0).trans (by simpa [hF] using hd i)
  have hr1 : ∀ i, (frameDeriv e i F x) 1 = frameDeriv e i n x ⬝ᵥ a := fun i =>
    (hcomp i 1).trans (by simpa [hF] using hdot a i)
  have hr2 : ∀ i, (frameDeriv e i F x) 2 = frameDeriv e i n x ⬝ᵥ (p ⨯₃ a) := fun i =>
    (hcomp i 2).trans (by simpa [hF] using hdot (p ⨯₃ a) i)
  simp only [hr0, hr1, hr2]
  simp only [Fin.sum_univ_three, areaComponent]
  have h0 := mul_sub_mul_eq_dotProduct (hn1 x) ha hpa (htan 1) (htan 2)
  have h1 := mul_sub_mul_eq_dotProduct (hn1 x) ha hpa (htan 2) (htan 0)
  have h2 := mul_sub_mul_eq_dotProduct (hn1 x) ha hpa (htan 0) (htan 1)
  change _ = _ * (_ * (n x ⬝ᵥ (frameDeriv e 1 n x ⨯₃ frameDeriv e 2 n x)) +
    _ * (n x ⬝ᵥ (frameDeriv e 2 n x ⨯₃ frameDeriv e 0 n x)) +
    _ * (n x ⬝ᵥ (frameDeriv e 0 n x ⨯₃ frameDeriv e 1 n x)))
  linear_combination angularForm I θ x (fun _ => e 0 x) * h0 +
    angularForm I θ x (fun _ => e 1 x) * h1 + angularForm I θ x (fun _ => e 2 x) * h2

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]

/-- The form of a map to the circle is closed, also without compactness. -/
theorem frameCurl_angularForm_eq_zero
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1) (k : Fin 3) (x : M) :
    frameCurl he (fun l y => angularForm I θ y (fun _ => e l y)) k x = 0 := by
  obtain ⟨g, V, hV, hxV, hgV, hηg⟩ :=
    exists_isOpen_angularForm_eq_frameDeriv (e := e) hθ hθ1 x
  obtain ⟨χ, -, hχV⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    (hV.mem_nhds hxV)
  have hg' : ContMDiff I 𝓘(ℝ) ∞ fun y => χ y * g y := fun y => by
    by_cases hy : y ∈ tsupport χ
    · exact χ.contMDiff.contMDiffAt.mul (hgV y (hχV hy))
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      simp [hz]
  have hev : ∀ l, (fun y => angularForm I θ y (fun _ => e l y)) =ᶠ[𝓝 x]
      frameDeriv e l fun y => χ y * g y := fun l => by
    filter_upwards [hV.mem_nhds hxV, χ.eventuallyEq_one.eventuallyEq_nhds] with y hy hy'
    rw [hηg y hy l]
    have hy'' : (fun z => χ z * g z) =ᶠ[𝓝 y] g := hy'.mono fun z hz => by simp [hz]
    exact (congrArg (fun L : TangentSpace I y →L[ℝ] ℝ => L (e l y)) hy''.mfderiv_eq).symm
  rw [frameCurl_congr he hev k]
  exact frameCurl_frameDeriv he hg' k x

variable [SigmaCompactSpace M]

omit [T2Space M] in
/-- **Regular points.**  Every open set of the coordinates near the origin holds a point of the
circle times the sphere at all of whose preimages the pairing is non-zero. -/
theorem exists_regular_point (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1)
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1)
    {V : Set (EuclideanSpace ℝ (Fin 3))} (hV : IsOpen V) (hne : V.Nonempty)
    (hsub : ∀ y ∈ V, |y 0| < 1 / 8 ∧ y 1 ^ 2 + y 2 ^ 2 < 1 / 32) :
    ∃ y ∈ V, ∀ x, θ x = Complex.exp ((2 * π * y 0 : ℝ) * Complex.I) →
      n x = ![y 1, y 2, √(1 - (y 1 ^ 2 + y 2 ^ 2))] →
      ∑ k, angularForm I θ x (fun _ => e k x) * areaComponent e n (k + 1) (k + 2) x ≠ 0 := by
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have ha : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by simp [dotProduct, Fin.sum_univ_three]
  have hpa : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 0 := by
    simp [dotProduct, Fin.sum_univ_three]
  set F : M → EuclideanSpace ℝ (Fin 3) := fun y => (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![(θ y * 1).arg / (2 * π), n y ⬝ᵥ ![1, 0, 0], n y ⬝ᵥ (![0, 0, 1] ⨯₃ ![1, 0, 0])]
  set W : Set M := {x | θ x * 1 ∈ Complex.slitPlane}
  have hW : IsOpen W := Complex.isOpen_slitPlane.preimage (hθ.continuous.mul continuous_const)
  obtain ⟨y, hy, hreg⟩ := exists_regular_value_frameDeriv b he hW (F := F)
    (fun x hx => (det_frameDeriv_chartMap (e := e) hθ hθ1 norm_one hn hn1 ha hpa hx).1) hV hne
  refine ⟨y, hy, fun x hθx hnx hJ => ?_⟩
  obtain ⟨hy0, hy12⟩ := hsub y hy
  have hπ := Real.pi_pos
  obtain ⟨hlo, hhi⟩ := abs_lt.1 hy0
  have harg : (θ x * 1).arg = 2 * π * y 0 := by
    rw [mul_one, hθx, ← Complex.log_im, Complex.log_exp (by simp; nlinarith) (by simp; nlinarith)]
    simp
  have hxW : x ∈ W := by
    refine Complex.mem_slitPlane_iff_arg.2 ⟨?_, ?_⟩
    · rw [harg]
      nlinarith
    · rw [mul_one]
      exact norm_ne_zero_iff.1 (by rw [hθ1]; exact one_ne_zero)
  refine hreg x hxW ?_ ?_
  · refine (EuclideanSpace.equiv (Fin 3) ℝ).injective ?_
    simp only [F, ContinuousLinearEquiv.apply_symm_apply]
    ext j
    fin_cases j
    · show (θ x * 1).arg / (2 * π) = y 0
      rw [harg]
      field_simp
    · show n x ⬝ᵥ ![1, 0, 0] = y 1
      simp [hnx, dotProduct, Fin.sum_univ_three]
    · show n x ⬝ᵥ (![0, 0, 1] ⨯₃ ![1, 0, 0]) = y 2
      simp [hnx, dotProduct, Fin.sum_univ_three, cross_apply]
  · rw [(det_frameDeriv_chartMap (e := e) hθ hθ1 norm_one hn hn1 ha hpa hxW).2, hJ, mul_zero]

variable [LocallyCompactSpace M] [MeasurableSpace M] [BorelSpace M]

omit [LocallyCompactSpace M] in
/-- **The count of the preimages.**  Over a regular point of the circle times the sphere near
the vertical the bump integrates to `4π` times an integer, the same for all small bumps. -/
theorem exists_int_integral_bump (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1)
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1) {K : Set M}
    (hK : IsCompact K) (h2 : ∀ x ∉ K, n x 2 = 0) {c : ℂ} (hc : ‖c‖ = 1) {p a : Fin 3 → ℝ}
    (hp : p ⬝ᵥ p = 1) (ha : a ⬝ᵥ a = 1) (hpa : p ⬝ᵥ a = 0) (hp01 : p 0 ^ 2 + p 1 ^ 2 ≤ 1 / 16)
    (hreg : ∀ x, θ x * c = 1 → n x = p →
      ∑ k, angularForm I θ x (fun _ => e k x) * areaComponent e n (k + 1) (k + 2) x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r < 1 / 4 ∧ ∃ k : ℤ, ∀ S χ : ℝ → ℝ, ContDiff ℝ ∞ S → ContDiff ℝ ∞ χ →
      ∀ δ z₀ : ℝ, 0 < δ → δ ≤ r → 1 - r ≤ z₀ → z₀ < 1 → (∀ t ≤ -δ, S t = 0) →
      (∀ t, δ ≤ t → S t = 1) → (∀ z ≤ z₀, χ z = 0) → χ 1 = 1 →
      ∫ x, deriv S ((θ x * c).arg / (2 * π)) *
        ((χ (n x ⬝ᵥ p) + deriv χ (n x ⬝ᵥ p) * (1 + n x ⬝ᵥ p)) *
          ∑ k, angularForm I θ x (fun _ => e k x) * areaComponent e n (k + 1) (k + 2) x)
        ∂frameVolume e = k * (4 * π) := by
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis with hb
  have hbv : b.addHaar = volume :=
    OrthonormalBasis.addHaar_eq_volume (EuclideanSpace.basisFun (Fin 3) ℝ)
  set F : M → EuclideanSpace ℝ (Fin 3) := fun y => (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![(θ y * c).arg / (2 * π), n y ⬝ᵥ a, n y ⬝ᵥ (p ⨯₃ a)] with hF
  have hF0 : ∀ x, F x 0 = (θ x * c).arg / (2 * π) := fun x => by simp [hF]
  have hF12 : ∀ x, F x 1 ^ 2 + F x 2 ^ 2 = 1 - (n x ⬝ᵥ p) ^ 2 := fun x => by
    have := sq_add_sq_add_sq_eq_one (hn1 x) hp ha hpa
    simp [hF]
    linarith
  have hG : Continuous fun x => θ x * c := hθ.continuous.mul continuous_const
  have hz : Continuous fun x => n x ⬝ᵥ p := (contMDiff_dotProduct hn contMDiff_const).continuous
  set W : Set M := {x | θ x * c ∈ Complex.slitPlane ∧ 0 < n x ⬝ᵥ p}
  have hW : IsOpen W := (Complex.isOpen_slitPlane.preimage hG).inter (isOpen_Ioi.preimage hz)
  have hdet := fun x (hx : x ∈ W) =>
    det_frameDeriv_chartMap (e := e) hθ hθ1 hc hn hn1 ha hpa hx.1
  have hpr : ∀ j : Fin 3, Continuous fun u : EuclideanSpace ℝ (Fin 3) => u j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  set C : Set (EuclideanSpace ℝ (Fin 3)) := {u | |u 0| ≤ 1 / 8 ∧ u 1 ^ 2 + u 2 ^ 2 ≤ 1 / 2}
  have hC : C ∈ 𝓝 0 := by
    refine mem_of_superset ((show IsOpen {u : EuclideanSpace ℝ (Fin 3) |
      |u 0| < 1 / 8 ∧ u 1 ^ 2 + u 2 ^ 2 < 1 / 2} from
      (isOpen_lt (hpr 0).abs continuous_const).inter
        (isOpen_lt (((hpr 1).pow 2).add ((hpr 2).pow 2)) continuous_const)).mem_nhds (by simp)) fun u hu =>
      ⟨hu.1.le, hu.2.le⟩
  set Kc : Set M := K ∩ {x | 1 / 2 ≤ (θ x * c).re ∧ 1 / 2 ≤ n x ⬝ᵥ p}
  have hKc : IsCompact Kc := hK.inter_right
    ((isClosed_le continuous_const (Complex.continuous_re.comp hG)).inter
      (isClosed_le continuous_const hz))
  have hKW : Kc ⊆ W := fun x hx =>
    ⟨Complex.mem_slitPlane_iff.2 (Or.inl (by linarith [hx.2.1])), by linarith [hx.2.2]⟩
  have hKC : ∀ x ∈ W, F x ∈ C → x ∈ Kc := by
    intro x hx ⟨h0, h12⟩
    rw [hF0] at h0
    rw [hF12] at h12
    have hge : 1 / 2 ≤ n x ⬝ᵥ p := by nlinarith [hx.2]
    refine ⟨?_, ?_, hge⟩
    · by_contra hxK
      nlinarith [dotProduct_sq_le_of_horizontal (p := p) (hn1 x) (h2 x hxK)]
    · have hπ := Real.pi_pos
      have hz1 : ‖θ x * c‖ = 1 := by rw [norm_mul, hθ1, hc, one_mul]
      have hre : (θ x * c).re = Real.cos (θ x * c).arg := by
        rw [Complex.cos_arg (norm_ne_zero_iff.1 (by rw [hz1]; exact one_ne_zero)), hz1, div_one]
      rw [hre, ← Real.cos_pi_div_three, ← Real.cos_abs (θ x * c).arg]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * π), div_le_iff₀ (by linarith)] at h0
      nlinarith
  have hreg' : ∀ x ∈ W, F x = 0 → b.det (fun i => frameDeriv e i F x) ≠ 0 := by
    intro x hx hx0
    have h1 : n x ⬝ᵥ p = 1 := by
      have h := hF12 x
      rw [hx0] at h
      simp at h
      nlinarith [hx.2]
    have hnp : n x = p := by
      refine sub_eq_zero.1 (dotProduct_self_eq_zero.1 ?_)
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hn1, hp, dotProduct_comm p, h1]
      norm_num
    have harg : (θ x * c).arg = 0 := by
      have h := hF0 x
      rw [hx0] at h
      simpa [Real.pi_ne_zero] using h.symm
    have hθc : θ x * c = 1 := by
      have h := Complex.norm_mul_exp_arg_mul_I (θ x * c)
      rw [harg, norm_mul, hθ1, hc] at h
      simpa using h.symm
    rw [(hdet x hx).2, h1, one_mul]
    exact hreg x hθc hnp
  obtain ⟨V, hV, k, hk⟩ := exists_int_setIntegral_comp_mul_det b he hW
    (fun x hx => (hdet x hx).1) hKc hKW hKC hC hreg'
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨min (min (r₀ / 4) (r₀ ^ 2 / 16)) (1 / 8),
    lt_min (lt_min (by linarith) (by positivity)) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), k, ?_⟩
  intro S χ hS hχ δ z₀ hδ hδr hzr hz₁ hS0 hS1 hχ0 hχ1
  have hr1 : δ ≤ r₀ / 4 := hδr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr2 : 1 - r₀ ^ 2 / 16 ≤ z₀ := by
    have h := (min_le_left (min (r₀ / 4) (r₀ ^ 2 / 16)) ((1 : ℝ) / 8)).trans (min_le_right _ _)
    linarith
  have hr3 : 1 / 2 ≤ z₀ := by
    linarith [min_le_right (min (r₀ / 4) (r₀ ^ 2 / 16)) ((1 : ℝ) / 8)]
  have hδ8 : δ < 1 / 4 := hδr.trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  obtain ⟨hqs, hq0⟩ := contDiff_radial hχ (by linarith) hχ0
  set g : EuclideanSpace ℝ (Fin 3) → ℝ := fun u => deriv S (u 0) *
    ((χ √(1 - (u 1 ^ 2 + u 2 ^ 2)) + deriv χ √(1 - (u 1 ^ 2 + u 2 ^ 2)) *
      (1 + √(1 - (u 1 ^ 2 + u 2 ^ 2)))) / √(1 - (u 1 ^ 2 + u 2 ^ 2))) with hg
  have hpc : ∀ j : Fin 3, ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin 3) => u j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hgs : ContDiff ℝ ∞ g :=
    (((contDiff_infty_iff_deriv.1 hS).2).comp (hpc 0)).mul
      (hqs.comp (((hpc 1).pow 2).add ((hpc 2).pow 2)))
  have hS' : ∀ t, δ < |t| → deriv S t = 0 := by
    intro t ht
    rcases lt_abs.1 ht with h1 | h1
    · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)), deriv_const]
      filter_upwards [lt_mem_nhds h1] with z hz using hS1 z hz.le
    · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)), deriv_const]
      filter_upwards [gt_mem_nhds (show t < -δ by linarith)] with z hz using hS0 z hz.le
  have hts : tsupport g ⊆ V := by
    refine Subset.trans (closure_minimal (t := {u : EuclideanSpace ℝ (Fin 3) |
      |u 0| ≤ δ ∧ u 1 ^ 2 + u 2 ^ 2 ≤ 1 - z₀ ^ 2}) (fun u hu => ?_)
      ((isClosed_le (hpr 0).abs continuous_const).inter
        (isClosed_le (((hpr 1).pow 2).add ((hpr 2).pow 2)) continuous_const))) (Subset.trans (fun u hu => ?_) hball)
    · exact ⟨not_lt.1 fun h => hu (by simp [hg, hS' _ h]),
        not_lt.1 fun h => hu (by simp [hg, hq0 _ h])⟩
    · rw [mem_ball_zero_iff]
      refine lt_of_pow_lt_pow_left₀ 2 hr₀.le ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      have hu0 : u 0 ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; gcongr; exact hu.1
      nlinarith [hu.2]
  have hmain := hk g hgs hts
  rw [hbv, integral_box_bump hS hS0 hS1 hχ (by linarith) hz₁ hχ0 hχ1] at hmain
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := W) fun x hx => ?_).symm.trans
    ((setIntegral_congr_fun hW.measurableSet fun x hx => ?_).trans hmain)
  · rcases not_and_or.1 hx with h | h
    · have h1 : ‖θ x * c‖ = 1 := by rw [norm_mul, hθ1, hc, one_mul]
      rw [hS', zero_mul]
      rw [Complex.mem_slitPlane_iff_arg, not_and_or, not_not, not_not] at h
      rcases h with h | h
      · rw [h, show π / (2 * π) = 1 / 2 by field_simp]
        norm_num
        linarith
      · rw [h, norm_zero] at h1
        exact absurd h1 zero_ne_one
    · have hlt : n x ⬝ᵥ p < z₀ := by linarith [not_lt.1 h]
      have hd0 : deriv χ (n x ⬝ᵥ p) = 0 := by
        rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ))
          ((gt_mem_nhds hlt).mono fun z hz => hχ0 z (le_of_lt hz)), deriv_const]
      rw [hχ0 _ hlt.le, hd0]
      simp
  · have hne := hx.2.ne'
    simp only [hg]
    rw [(hdet x hx).2, hF0, hF12, sub_sub_cancel, Real.sqrt_sq hx.2.le]
    field_simp

/-- **Integrality.**  Two maps to the sphere which agree and are horizontal outside a compact
set pair with the form of a map to the circle equally up to an integral multiple of `4π`. -/
theorem exists_int_integral_pairing_sub (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1) {n' : M → Fin 3 → ℝ}
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n')
    (hn1 : ∀ x, n x ⬝ᵥ n x = 1) (hn'1 : ∀ x, n' x ⬝ᵥ n' x = 1) {K : Set M} (hK : IsCompact K)
    (heq : ∀ x ∉ K, n x = n' x) (h2 : ∀ x ∉ K, n x 2 = 0) :
    ∃ k : ℤ,
      ∫ x, ∑ k, angularForm I θ x (fun _ => e k x) * areaComponent e n (k + 1) (k + 2) x
          ∂frameVolume e
        - ∫ x, ∑ k, angularForm I θ x (fun _ => e k x) * areaComponent e n' (k + 1) (k + 2) x
          ∂frameVolume e = k * (4 * π) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have h2' : ∀ x ∉ K, n' x 2 = 0 := fun x hx => by rw [← heq x hx]; exact h2 x hx
  set J : (M → Fin 3 → ℝ) → M → ℝ := fun m x =>
    ∑ k, angularForm I θ x (fun _ => e k x) * areaComponent e m (k + 1) (k + 2) x with hJ
  have hJc : ∀ {m : M → Fin 3 → ℝ}, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ m → Continuous (J m) :=
    fun hm => continuous_finsetSum _ fun k _ =>
      (contMDiff_angularForm_frame he hθ k).continuous.mul
        (contMDiff_areaComponent he hm _ _).continuous
  -- a point which is regular for both maps
  set ψ : EuclideanSpace ℝ (Fin 3) → ℂ × (Fin 3 → ℝ) := fun y =>
    (Complex.exp ((2 * π * y 0 : ℝ) * Complex.I), ![y 1, y 2, √(1 - (y 1 ^ 2 + y 2 ^ 2))])
  have hψ : Continuous ψ := by
    refine Continuous.prodMk (by fun_prop) (continuous_pi fun j => ?_)
    fin_cases j <;> simp <;> fun_prop
  have hpr : ∀ j : Fin 3, Continuous fun u : EuclideanSpace ℝ (Fin 3) => u j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  set V₀ : Set (EuclideanSpace ℝ (Fin 3)) := {y | |y 0| < 1 / 8 ∧ y 1 ^ 2 + y 2 ^ 2 < 1 / 32}
  have hV₀ : IsOpen V₀ := (isOpen_lt (hpr 0).abs continuous_const).inter
    (isOpen_lt (((hpr 1).pow 2).add ((hpr 2).pow 2)) continuous_const)
  obtain ⟨y₁, hy₁, hr₁⟩ := exists_regular_point he hθ hθ1 hn hn1 hV₀ ⟨0, by simp [V₀]⟩
    fun y hy => hy
  set B : Set (ℂ × (Fin 3 → ℝ)) := (fun x => (θ x, n x)) '' (K ∩ J n ⁻¹' {0})
  have hB : IsClosed B := ((hK.inter_right (isClosed_singleton.preimage (hJc hn))).image
    (hθ.continuous.prodMk hn.continuous)).isClosed
  have hy₁B : y₁ ∈ V₀ ∩ ψ ⁻¹' Bᶜ := ⟨hy₁, by
    rintro ⟨x, ⟨-, hx⟩, hxy⟩
    exact hr₁ x (Prod.ext_iff.1 hxy).1 (Prod.ext_iff.1 hxy).2 hx⟩
  obtain ⟨y, hy, hr'⟩ := exists_regular_point he hθ hθ1 hn' hn'1
    (hV₀.inter (hB.isOpen_compl.preimage hψ)) ⟨y₁, hy₁B⟩ fun y hy => hy.1
  obtain ⟨⟨hy0, hy12⟩, hyB⟩ := hy
  set p : Fin 3 → ℝ := ![y 1, y 2, √(1 - (y 1 ^ 2 + y 2 ^ 2))] with hp_def
  have hpos : 0 < 1 - (y 1 ^ 2 + y 2 ^ 2) := by linarith
  have hsq := Real.sq_sqrt hpos.le
  have hsp := Real.sqrt_pos.2 hpos
  have hp : p ⬝ᵥ p = 1 := by
    simp [hp_def, dotProduct, Fin.sum_univ_three]
    nlinarith
  have hp01 : p 0 ^ 2 + p 1 ^ 2 ≤ 1 / 16 := by
    simp [hp_def]
    linarith
  have hr : ∀ x, θ x = (ψ y).1 → n x = p → J n x ≠ 0 := fun x hθx hnx hx => by
    by_cases hxK : x ∈ K
    · exact hyB ⟨x, ⟨hxK, hx⟩, Prod.ext hθx hnx⟩
    · have := h2 x hxK
      rw [hnx, hp_def] at this
      simp at this
      linarith
  set d := √(p 0 ^ 2 + p 2 ^ 2) with hd_def
  have hp2 : 0 < p 2 := by simpa [hp_def] using hsp
  have hd : 0 < d := Real.sqrt_pos.2 (by positivity)
  have hd2 : d ^ 2 = p 0 ^ 2 + p 2 ^ 2 := Real.sq_sqrt (by positivity)
  set a : Fin 3 → ℝ := ![p 2 / d, 0, -(p 0 / d)] with ha_def
  have ha : a ⬝ᵥ a = 1 := by
    simp [ha_def, dotProduct, Fin.sum_univ_three]
    field_simp
    linarith
  have hpa : p ⬝ᵥ a = 0 := by
    simp [ha_def, dotProduct, Fin.sum_univ_three]
    ring
  set c : ℂ := Complex.exp (-((2 * π * y 0 : ℝ) * Complex.I)) with hc_def
  have hc : ‖c‖ = 1 := by simp [hc_def, Complex.norm_exp]
  have hθc : ∀ x, θ x * c = 1 → θ x = (ψ y).1 := fun x hx => by
    show θ x = Complex.exp _
    rw [hc_def, Complex.exp_neg] at hx
    exact (mul_inv_eq_one₀ (Complex.exp_ne_zero _)).1 hx
  obtain ⟨r, hr0, hr4, k, hk⟩ := exists_int_integral_bump he hθ hθ1 hn hn1 hK h2 hc hp ha hpa hp01
    fun x hx => hr x (hθc x hx)
  obtain ⟨r', hr'0, -, k', hk'⟩ := exists_int_integral_bump he hθ hθ1 hn' hn'1 hK h2' hc hp ha hpa
    hp01 fun x hx => hr' x (hθc x hx)
  set δ := min r r'
  have hδ : 0 < δ := lt_min hr0 hr'0
  set S : ℝ → ℝ := fun t => Real.smoothTransition ((t + δ) / (2 * δ)) with hSdef
  set χ : ℝ → ℝ := fun z => Real.smoothTransition ((z - (1 - δ)) / (δ / 2)) with hχdef
  have hS : ContDiff ℝ ∞ S :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hS0 : ∀ t ≤ -δ, S t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by positivity))
  have hS1 : ∀ t, δ ≤ t → S t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 (by linarith))
  have hχ0 : ∀ z ≤ 1 - δ, χ z = 0 := fun z hz =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by positivity))
  have hχ1' : ∀ z, 1 - δ / 2 ≤ z → χ z = 1 := fun z hz =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 (by linarith))
  have hχ1 : ∀ᶠ t in 𝓝 1, χ t = 1 :=
    (lt_mem_nhds (show 1 - δ / 2 < 1 by linarith)).mono fun z hz => hχ1' z hz.le
  have hzero : ∀ {m : M → Fin 3 → ℝ}, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ m → (∀ x ∉ K, m x 2 = 0) →
      Integrable (fun x => deriv S ((θ x * c).arg / (2 * π)) *
        ((χ (m x ⬝ᵥ p) + deriv χ (m x ⬝ᵥ p) * (1 + m x ⬝ᵥ p)) * J m x)) (frameVolume e) := by
    intro m hm hm2
    have hz : ContMDiff I 𝓘(ℝ) ∞ fun x => m x ⬝ᵥ p := contMDiff_dotProduct hm contMDiff_const
    have hh := (frameDeriv_arg_sub_step (e := e) hθ hθ1 hc hS hδ
      ((min_le_left r r').trans_lt hr4) hS0 hS1).2
    have hcont : Continuous fun x => deriv S ((θ x * c).arg / (2 * π)) * J m x := by
      have : (fun x => deriv S ((θ x * c).arg / (2 * π)) * J m x) = fun x => J m x -
          ∑ k, frameDeriv e k (fun y => (θ y * c).arg / (2 * π) - S ((θ y * c).arg / (2 * π))) x *
            areaComponent e m (k + 1) (k + 2) x := by
        funext x
        simp only [hJ, hh, mul_assoc, ← Finset.mul_sum]
        ring
      rw [this]
      exact (hJc hm).sub (continuous_finsetSum _ fun k _ =>
        (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k)
          (frameDeriv_arg_sub_step (e := e) hθ hθ1 hc hS hδ ((min_le_left r r').trans_lt hr4)
            hS0 hS1).1).continuous.mul (contMDiff_areaComponent he hm _ _).continuous)
    have hφ : Continuous fun x => χ (m x ⬝ᵥ p) + deriv χ (m x ⬝ᵥ p) * (1 + m x ⬝ᵥ p) := by
      have := hχ.continuous
      have := hχ.continuous_deriv (by simp)
      have := hz.continuous
      fun_prop
    refine ((hcont.mul hφ).congr fun x => by simp only [Pi.mul_apply]; ring).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun x hx => ?_)
    have h0 : J m x = 0 := Finset.sum_eq_zero fun k _ => by
      rw [areaComponent_eq_zero_of_horizontal ((hm x).mdifferentiableAt (by simp))
        (eventually_of_notMem_isCompact hK hm2 hx), mul_zero]
    simp [h0]
  have h := integral_pairing_sub_eq_bumps he hθ hθ1 (frameCurl_angularForm_eq_zero he hθ hθ1)
    hn hn' hn1 hn'1 hK heq h2 hc hS hδ ((min_le_left r r').trans_lt hr4) hS0 hS1 hp hχ hχ1
  simp only [mul_sub] at h
  rw [integral_sub (hzero hn h2) (hzero hn' h2'),
    hk S χ hS hχ δ (1 - δ) hδ (min_le_left _ _) (by linarith [min_le_left r r']) (by linarith)
      hS0 hS1 hχ0 hχ1.self_of_nhds,
    hk' S χ hS hχ δ (1 - δ) hδ (min_le_right _ _) (by linarith [min_le_right r r']) (by linarith)
      hS0 hS1 hχ0 hχ1.self_of_nhds, ← sub_mul] at h
  exact ⟨k - k', by rw [h, Int.cast_sub]⟩

end SeibergWitten.Cylinder

end
