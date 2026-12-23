/-
Trajectories over one connection between two eigenvectors of its Dirac operator.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Gauge
import Canon.Lemmas.MonopoleFloer.Reducible.SpinorPlane

/-!
# Trajectories in the plane of two eigenvectors

The gradient flow of the blow-up preserves the unit vectors in the plane of two eigenvectors. The
directions of `φ + z ψ` move along `z exp (δ t)`, where `δ` is the difference of the eigenvalues.

## Main results

* `MonopoleFloer.blownGradient_sumPoint`: the gradient at these points.
* `MonopoleFloer.isTrajectory_linePath`: the trajectories.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology ComplexConjugate
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

/-- The unit vector in the direction of `(1, z)`. -/
def unitPair (z : ℂ) : ℂ × ℂ := (√(1 + ‖z‖ ^ 2))⁻¹ • (1, z)

private theorem one_add_pos (z : ℂ) : 0 < 1 + ‖z‖ ^ 2 := by positivity

/-- These vectors depend smoothly on the direction. -/
theorem contDiff_unitPair : ContDiff ℝ ∞ unitPair :=
  (((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun z => (one_add_pos z).ne').inv fun z =>
    (Real.sqrt_pos.2 (one_add_pos z)).ne').smul (contDiff_const.prodMk contDiff_id)

private theorem norm_sq_unitPair (z : ℂ) : ‖(unitPair z).1‖ ^ 2 = (1 + ‖z‖ ^ 2)⁻¹ ∧
    ‖(unitPair z).2‖ ^ 2 = (1 + ‖z‖ ^ 2)⁻¹ * ‖z‖ ^ 2 := by
  simp [unitPair, mul_pow, Real.sq_sqrt (one_add_pos z).le]

/-- These are unit vectors. -/
theorem norm_unitPair (z : ℂ) : ‖(unitPair z).1‖ ^ 2 + ‖(unitPair z).2‖ ^ 2 = 1 := by
  have h := one_add_pos z
  rw [(norm_sq_unitPair z).1, (norm_sq_unitPair z).2]
  field_simp

/-- The derivative of the unit vectors along a curve. -/
theorem hasDerivAt_unitPair {g : ℝ → ℂ} {v : ℂ} {t : ℝ} (hg : HasDerivAt g v t) :
    HasDerivAt (fun t => unitPair (g t)) ((√(1 + ‖g t‖ ^ 2))⁻¹ • (0, v) -
      (⟪g t, v⟫ / (1 + ‖g t‖ ^ 2)) • unitPair (g t)) t := by
  have h := one_add_pos (g t)
  have h1 := (((hg.norm_sq.const_add 1).sqrt h.ne').fun_inv (Real.sqrt_pos.2 h).ne').smul
    ((hasDerivAt_const t (1 : ℂ)).prodMk hg)
  refine h1.congr_deriv ?_
  rw [Real.sq_sqrt h.le, unitPair, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp

/-- The unit vectors along a ray. -/
theorem tendsto_unitPair {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun r : ℝ => unitPair (r • z)) atTop (𝓝 (0, ‖z‖⁻¹ • z)) := by
  have h0 : √(0 ^ 2 + ‖z‖ ^ 2) = ‖z‖ := by
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg z)]
  have h1 : Tendsto (fun r : ℝ => (√(r ^ 2 + ‖z‖ ^ 2))⁻¹ • ((r : ℂ), z)) (𝓝 0)
      (𝓝 (0, ‖z‖⁻¹ • z)) := by
    have h2 : ContinuousAt (fun r : ℝ => (√(r ^ 2 + ‖z‖ ^ 2))⁻¹) 0 :=
      ContinuousAt.inv₀ (by fun_prop) (by rw [h0]; exact norm_ne_zero_iff.2 hz)
    have h3 : Tendsto (fun r : ℝ => ((r : ℂ), z)) (𝓝 0) (𝓝 (0, z)) :=
      (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).prodMk_nhds tendsto_const_nhds
    have h4 := h2.tendsto.smul h3
    rwa [h0, Prod.smul_mk, smul_zero] at h4
  refine (h1.comp tendsto_inv_atTop_zero).congr' ((eventually_gt_atTop 0).mono fun r hr => ?_)
  have h : √(1 + ‖r • z‖ ^ 2) = r * √(r⁻¹ ^ 2 + ‖z‖ ^ 2) := by
    rw [← Real.sqrt_sq hr.le, ← Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le, norm_smul,
      Real.norm_of_nonneg hr.le]
    congr 1
    field_simp
  have h5 : (((r⁻¹ : ℝ) : ℂ), z) = r⁻¹ • ((1 : ℂ), r • z) :=
    Prod.ext (by simp) (by simp [hr.ne'])
  rw [Function.comp_apply, h5, smul_smul, ← mul_inv, mul_comm, ← h]
  rfl

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (a : Y → Fin 3 → ℝ) (φ ψ : Y → ℍ[ℝ])

/-- The point of the blow-up over the connection `a` whose spinor is a positive multiple of
`φ + z ψ`. -/
def sumPoint (z : ℂ) : BlownUp Y := ⟨a, 0, spinorSum he u φ ψ (unitPair z)⟩

/-- The path of the points in the directions of `φ + exp (δ t) z ψ`. -/
def linePath (δ : ℝ) (z : ℂ) (t : ℝ) : BlownUp Y := sumPoint he u a φ ψ (Real.exp (δ * t) • z)

variable {he u a φ ψ} [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
  {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (hc : IsCriticalPoint he u q ⟨a, 0, φ⟩) (hc' : IsCriticalPoint he u q ⟨a, 0, ψ⟩)
  (hlt : rate he u q ⟨a, 0, ψ⟩ < rate he u q ⟨a, 0, φ⟩)

include hu hu0 hq hc hc' hlt

/-- These are points of the blow-up. -/
theorem isConfiguration_sumPoint (z : ℂ) : IsConfiguration e (sumPoint he u a φ ψ z) := by
  have hn := contMDiff_direction he u hu hu0
  refine ⟨⟨hc.1.1.1, contMDiff_spinorSum hn hc.1.1.2 hc'.1.1.2 _⟩, le_rfl, ?_⟩
  have h := integral_inner_spinorSum hu hu0 hq hc hc' hlt (unitPair z) (unitPair z)
  simp only [real_inner_self_eq_norm_sq] at h
  rw [sumPoint, h, ← norm_unitPair z, Complex.add_re, ← Complex.normSq_eq_conj_mul_self,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]

/-- The rate at these points. -/
theorem rate_sumPoint (z : ℂ) : rate he u q (sumPoint he u a φ ψ z) =
    (rate he u q ⟨a, 0, φ⟩ + ‖z‖ ^ 2 * rate he u q ⟨a, 0, ψ⟩) / (1 + ‖z‖ ^ 2) := by
  have h := one_add_pos z
  have h1 := integral_inner_spinorSum hu hu0 hq hc hc' hlt (unitPair z)
    (rate he u q ⟨a, 0, φ⟩ • (unitPair z).1, rate he u q ⟨a, 0, ψ⟩ • (unitPair z).2)
  have h2 (w : ℂ) (r : ℝ) : (conj w * r • w).re = r * ‖w‖ ^ 2 := by
    rw [mul_smul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      Complex.smul_re, Complex.ofReal_re, smul_eq_mul]
  rw [rate, sumPoint, spinorGradient_reducible, reducibleDirac_spinorSum hu hu0 hq hc hc', h1,
    Complex.add_re, h2, h2, (norm_sq_unitPair z).1, (norm_sq_unitPair z).2]
  field_simp

/-- The gradient at these points. -/
theorem blownGradient_sumPoint (z : ℂ) : blownGradient he u q (sumPoint he u a φ ψ z) =
    (0, 0, spinorSum he u φ ψ (((rate he u q ⟨a, 0, φ⟩ - rate he u q ⟨a, 0, ψ⟩) / (1 + ‖z‖ ^ 2)) •
      (‖z‖ ^ 2 • (unitPair z).1, -(unitPair z).2))) := by
  have h := one_add_pos z
  have h1 : (gradient he u q (sumPoint he u a φ ψ z).blowDown).1 = 0 := by
    have h2 := congrArg Prod.fst hc.2
    simpa [blownGradient, BlownUp.blowDown, sumPoint] using h2
  have h2 : spinorGradient he u q (sumPoint he u a φ ψ z) = spinorSum he u φ ψ
      (rate he u q ⟨a, 0, φ⟩ • (unitPair z).1, rate he u q ⟨a, 0, ψ⟩ • (unitPair z).2) :=
    spinorGradient_reducible.trans (reducibleDirac_spinorSum hu hu0 hq hc hc' _)
  refine Prod.ext h1 (Prod.ext (mul_zero _) ?_)
  show spinorGradient he u q (sumPoint he u a φ ψ z) -
    rate he u q (sumPoint he u a φ ψ z) • spinorSum he u φ ψ (unitPair z) = _
  rw [h2, rate_sumPoint hu hu0 hq hc hc' hlt, ← map_smul, ← map_sub]
  congr 1
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, Prod.smul_fst, smul_smul, ← sub_smul]
    congr 1
    field_simp
    ring
  · simp only [Prod.snd_sub, Prod.smul_snd, ← sub_smul, ← neg_smul, smul_neg]
    congr 1
    field_simp
    ring

variable {δ : ℝ} {z : ℂ}

omit [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] hq hc hc' hlt in
private theorem tendsToPoint_spinorSum (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) {l : Filter ℝ} {w : ℝ → ℂ × ℂ} {w₀ : ℂ × ℂ}
    (hw : Tendsto w l (𝓝 w₀)) : TendsToPoint e l (fun t => ⟨a, 0, spinorSum he u φ ψ (w t)⟩)
      ⟨a, 0, spinorSum he u φ ψ w₀⟩ :=
  ⟨fun w ε hε => .of_forall fun t y => by simpa using hε, tendsto_const_nhds,
    tendsSmoothly_spinorSum (contMDiff_direction he u hu hu0) hφ hψ hw⟩

omit [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] hq hc hc' hlt in
/-- The early limit of the paths. -/
theorem tendsToPoint_linePath_atBot (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) (hδ : 0 < δ) :
    TendsToPoint e atBot (linePath he u a φ ψ δ z) ⟨a, 0, φ⟩ := by
  have h2 : Tendsto (fun t : ℝ => Real.exp (δ * t) • z) atBot (𝓝 0) := by
    have h3 := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hδ)).smul_const z
    rwa [zero_smul] at h3
  have h4 := tendsToPoint_spinorSum (he := he) (a := a) hu hu0 hφ hψ
    ((contDiff_unitPair.continuous.tendsto 0).comp h2)
  have h5 : spinorSum he u φ ψ (unitPair 0) = φ := funext fun y => by
    simp [spinorSum_apply, spinorSMul, unitPair]
  rwa [h5] at h4

omit [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] hq hc hc' hlt in
/-- The late limit of the paths. -/
theorem tendsToPoint_linePath_atTop (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) (hδ : 0 < δ) (hz : z ≠ 0) :
    TendsToPoint e atTop (linePath he u a φ ψ δ z)
      (BlownUp.gauge (e := e) he u (fun _ => ‖z‖⁻¹ • z) ⟨a, 0, ψ⟩) := by
  have h4 := tendsToPoint_spinorSum (he := he) (a := a) hu hu0 hφ hψ ((tendsto_unitPair hz).comp
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hδ)))
  have h5 : (⟨a, 0, spinorSum he u φ ψ (0, ‖z‖⁻¹ • z)⟩ : BlownUp Y) =
      BlownUp.gauge (e := e) he u (fun _ => ‖z‖⁻¹ • z) ⟨a, 0, ψ⟩ := by
    refine BlownUp.ext (funext fun y => funext fun k => ?_) rfl (funext fun y => ?_)
    · simp [BlownUp.gauge, gaugeField, FrameHodge.frameDeriv_constant]
    · simp [BlownUp.gauge, gaugeField, spinorSum_apply, spinorSMul]
  rwa [h5] at h4

omit [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y] hu hu0 hq hc hc' hlt in
/-- The derivative of the spinors along the paths. -/
private theorem hasDerivAt_linePath (t : ℝ) (y : Y) :
    HasDerivAt (fun t => (linePath he u a φ ψ δ z t).spinor y) (-spinorSum he u φ ψ
      ((δ / (1 + ‖Real.exp (δ * t) • z‖ ^ 2)) • (‖Real.exp (δ * t) • z‖ ^ 2 •
        (unitPair (Real.exp (δ * t) • z)).1, -(unitPair (Real.exp (δ * t) • z)).2)) y) t := by
  have hg : HasDerivAt (fun t : ℝ => Real.exp (δ * t) • z) (δ • Real.exp (δ * t) • z) t := by
    have h := (((hasDerivAt_id t).const_mul δ).exp.smul_const z)
    rwa [mul_one, mul_comm, mul_smul] at h
  let L : ℂ × ℂ →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap
    (LinearMap.proj y ∘ₗ spinorSum he u φ ψ)
  refine (L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_unitPair hg)).congr_deriv ?_
  set w := Real.exp (δ * t) • z
  have h := one_add_pos w
  have h1 : (√(1 + ‖w‖ ^ 2))⁻¹ • (0, δ • w) - (⟪w, δ • w⟫ / (1 + ‖w‖ ^ 2)) • unitPair w =
      -((δ / (1 + ‖w‖ ^ 2)) • (‖w‖ ^ 2 • (unitPair w).1, -(unitPair w).2)) := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sub, Prod.fst_neg, Prod.smul_fst, smul_zero, zero_sub, smul_smul]
      congr 2
      field_simp
    · have h2 : (√(1 + ‖w‖ ^ 2))⁻¹ • δ • w = δ • (unitPair w).2 := smul_comm _ _ _
      simp only [Prod.snd_sub, Prod.snd_neg, Prod.smul_snd, smul_neg, neg_neg, h2, ← sub_smul]
      congr 1
      field_simp
      ring
  rw [h1, map_neg]
  rfl

/-- **The paths are trajectories.** -/
theorem isTrajectory_linePath {a₀ b₀ : CriticalClass he u q}
    (h₀ : a₀.IsRepresentedBy he u q ⟨a, 0, φ⟩) (h₁ : b₀.IsRepresentedBy he u q ⟨a, 0, ψ⟩)
    (hz : z ≠ 0) : IsTrajectory he u q a₀ b₀
      (linePath he u a φ ψ (rate he u q ⟨a, 0, φ⟩ - rate he u q ⟨a, 0, ψ⟩) z) := by
  have hn := contMDiff_direction he u hu hu0
  have hδ0 := sub_pos.2 hlt
  have hζ : (fun _ => ‖z‖⁻¹ • z) ∈ gaugeGroup Y := ⟨contMDiff_const, fun _ => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]⟩
  have h1 : ContDiff ℝ ∞ fun t : ℝ => unitPair
      (Real.exp ((rate he u q ⟨a, 0, φ⟩ - rate he u q ⟨a, 0, ψ⟩) * t) • z) :=
    contDiff_unitPair.comp ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).smul
      contDiff_const)
  have h2 := contMDiff_spinorSum_family hn hc.1.1.2 hc'.1.1.2 h1
  refine ⟨⟨⟨hc.1.1.1.comp contMDiff_snd, h2⟩,
      contDiff_const⟩, fun t => isConfiguration_sumPoint hu hu0 hq hc hc' hlt _, fun t => ?_,
    ⟨_, h₀, tendsToPoint_linePath_atBot hu hu0 hc.1.1.2 hc'.1.1.2 hδ0⟩,
    ⟨_, h₁.gauge hu hu0 hq hζ, tendsToPoint_linePath_atTop hu hu0 hc.1.1.2 hc'.1.1.2 hδ0 hz⟩⟩
  rw [linePath, blownGradient_sumPoint hu hu0 hq hc hc' hlt]
  exact Prod.ext (funext fun y => funext fun k => (deriv_const _ _).trans neg_zero.symm)
    (Prod.ext ((deriv_const _ _).trans neg_zero.symm) (funext fun y =>
      (hasDerivAt_linePath (a := a) t y).deriv))

end MonopoleFloer
