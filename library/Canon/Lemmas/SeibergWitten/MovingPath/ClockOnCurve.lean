/-
The variation of the clock as an integral over a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.AxisChart
import Canon.Lemmas.SeibergWitten.MovingPath.ClockVariation
import Canon.Lemmas.SeibergWitten.VortexPosition.BoxTangent
import Canon.Lemmas.SeibergWitten.VortexPosition.NearPoints
import Canon.Lemmas.SeibergWitten.VortexSurface.ClockNormal
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveFrame
import Canon.Lemmas.SeibergWitten.VortexSurface.CurvePart

/-!
# The clock on a curve

If a holomorphic curve moves, a clock of the solutions with vortices along it changes by the product
of the velocity with the normal field of the clock.

## Main results

* `SeibergWitten.MovingPath.IsAxisChart.curveIntegral_eq`: the integral over a curve in coordinates.
* `SeibergWitten.MovingPath.clockVariation_eq_curveIntegral`: the variation of the clock.
-/

open Complex Manifold MeasureTheory Metric Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexPosition SeibergWitten.VortexSurface
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]}

/-- The volume of two vectors and the tangent plane of a holomorphic curve. -/
theorem lineVolume_eq_inner (hσ : IsNormalSection he u v Ω σ P B)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {p : ℝ × Y} (h0 : σ p.1 p.2 = 0) (hp : p ∈ Ω) {h : ℍ[ℝ]}
    (hh : derivMap e σ p h = 0) (C V : ℍ[ℝ]) : lineVolume (v p.1 p.2) C V h =
      ⟪derivMap e σ p (imQ (v p.1 p.2) * C), derivMap e σ p V⟫ * ‖h‖ ^ 2 := by
  rcases eq_or_ne h 0 with rfl | hh0
  · simp [lineVolume]
  obtain ⟨w, hw, hw1⟩ : ∃ w : ℍ[ℝ], imQ (v p.1 p.2) * w = w * imQ (direction he u p.2) ∧
      ‖w‖ = 1 := by
    obtain ⟨q, hq⟩ := VortexSurface.exists_alphaPart_ne_zero (v p.1 p.2) (direction he u p.2)
    exact ⟨‖alphaPart (v p.1 p.2) (direction he u p.2) q‖⁻¹ • alphaPart (v p.1 p.2)
      (direction he u p.2) q, by
        rw [mul_smul_comm, imQ_mul_alphaPart (hv1 _ _) (hn1 _), smul_mul_assoc],
      norm_smul_inv_norm hq⟩
  set ν := normalVector e σ p.1 p.2 w
  have h1 {a : ℍ[ℝ]} (ha : derivMap e σ p a = 0) : ⟪a, ν⟫ = 0 := by
    rw [real_inner_comm, inner_normalVector, ha, inner_zero_right]
  have h2 : derivMap e σ p (imQ (v p.1 p.2) * h) = 0 := by
    rw [hσ.derivMap_imQ_mul hn hn1 hv hv1 h0 hp, hh, mul_zero, neg_zero]
  have hf := hσ.isFlatFrame hn1 hv1 h0 hp hw hw1 (τ := ‖h‖⁻¹ • h) (norm_smul_inv_norm hh0)
    (h1 (by rw [map_smul, hh, smul_zero])) (h1 (by rw [mul_smul_comm, map_smul, h2, smul_zero]))
  have h3 (a b : ℍ[ℝ]) := hf.basis.sum_inner_mul_inner a b
  simp only [hf.coe_basis, Fin.sum_univ_four, Matrix.cons_val] at h3
  have h4 (a : ℍ[ℝ]) := (derivMap_apply (e := e) (σ := σ) p a).trans
    (hσ.pathDeriv_eq_sub hn hn1 hv hv1 h0 hp hw hw1 a)
  have h5 : ⟪w, w * imQ (direction he u p.2)⟫ = 0 := by
    have h6 := inner_mul_imQ (direction he u p.2) w w
    rw [real_inner_comm] at h6
    linarith
  have h6 (a b : ℍ[ℝ]) : ⟪derivMap e σ p a, derivMap e σ p b⟫ =
      ⟪ν, a⟫ * ⟪ν, b⟫ + ⟪imQ (v p.1 p.2) * ν, a⟫ * ⟪imQ (v p.1 p.2) * ν, b⟫ := by
    rw [h4, h4]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h5,
      real_inner_comm w (w * _), real_inner_self_eq_norm_sq, norm_mul, hw1, norm_imQ (hn1 p.2)]
    ring
  have h7 : ⟪imQ (v p.1 p.2) * C, imQ (v p.1 p.2) * h⟫ = ⟪C, h⟫ := by
    rw [inner_imQ_mul, ← mul_assoc, imQ_mul_self_of_dotProduct_self (hv1 _ _), neg_one_mul,
      inner_neg_right, neg_neg]
  have h8 := h3 (imQ (v p.1 p.2) * C) V
  simp only [mul_smul_comm, real_inner_smul_left, real_inner_smul_right, h7,
    inner_imQ_mul (v p.1 p.2) C h] at h8
  rw [lineVolume, h6, ← h8, real_inner_comm h V, real_inner_comm (imQ (v p.1 p.2) * h) V,
    real_inner_comm ν, real_inner_comm (imQ (v p.1 p.2) * ν)]
  have h9 : ‖h‖ ≠ 0 := norm_ne_zero_iff.2 hh0
  field_simp
  ring

/-- The derivative of a section on tangent vectors of the surface of its zeros. -/
theorem derivMap_boxQuaternion_eq_zero {Ψ : ℂ × ℂ → ℝ × Y} {ζ : ℂ}
    (hΨ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Ψ (ζ, 0))
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (h : ∀ᶠ z in 𝓝 ζ, σ (Ψ (z, 0)).1 (Ψ (z, 0)).2 = 0) (a : ℂ) :
    derivMap e σ (Ψ (ζ, 0)) (boxQuaternion he Ψ (ζ, 0) (a, 0)) = 0 := by
  have h1 := ((hσ.mdifferentiableAt (by simp)).comp _ hΨ).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (fun z => σ (Ψ (z, 0)).1 (Ψ (z, 0)).2) _ ζ :=
    (h1.comp ζ ((hasFDerivAt_id (𝕜 := ℝ) ζ).prodMk (hasFDerivAt_const (0 : ℂ) ζ)) :)
  rw [derivMap_apply, ← fderiv_comp_eq_pathDeriv hσ hΨ]
  exact DFunLike.congr_fun (h2.unique ((hasFDerivAt_const 0 ζ).congr_of_eventuallyEq h)) a

/-- The tangent vectors in coordinates along the surface. -/
theorem IsAxisChart.derivMap_eq_zero {v' : ℝ → Y → Fin 3 → ℝ} {Z : Set (ℝ × Y)} {K : ℝ}
    {Ψ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (hΨ : IsAxisChart he v' K Z Ψ J)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2) {ζ : ℂ}
    (hζ : ζ ∈ ball 0 2) (h : ∀ᶠ q in 𝓝 (Ψ (ζ, 0)), q ∈ Z → σ q.1 q.2 = 0) (a : ℂ) :
    derivMap e σ (Ψ (ζ, 0)) (boxQuaternion he Ψ (ζ, 0) (a, 0)) = 0 := by
  have hm {ζ : ℂ} (hζ : ζ ∈ ball 0 2) : (ζ, 0) ∈ ball (0 : ℂ × ℂ) 2 := by simpa using hζ
  have h1 := (hΨ.contMDiffOn.contMDiffAt
    (isOpen_ball.mem_nhds (hm hζ))).mdifferentiableAt (n := ∞) (by simp)
  have h2 : ContinuousAt (fun ζ => Ψ (ζ, 0)) ζ :=
    (h1.continuousAt.comp (f := fun ζ : ℂ => (ζ, (0 : ℂ))) (by fun_prop) :)
  refine derivMap_boxQuaternion_eq_zero h1 hσ ?_ a
  filter_upwards [isOpen_ball.mem_nhds hζ, h2.eventually h] with z h3 h4
  exact h4 ((hΨ.mem_iff _ (hm h3)).2 rfl)

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **The integral over the curve** in coordinates along it. -/
theorem IsAxisChart.curveIntegral_eq {v' : ℝ → Y → Fin 3 → ℝ} {Z : Set (ℝ × Y)} {K : ℝ}
    {Ψ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (hΨ : IsAxisChart he v' K Z Ψ J) {d : ℝ}
    {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hS : IsCurveSetting he u v Ω σ P B d foot R) {f : ℝ → Y → ℝ} (hf : IsCurveFunction σ Ω f)
    (h : ∀ t y, f t y ≠ 0 → (t, y) ∈ Ψ '' ball 0 1 ∧
      ((t, y) ∈ Z ↔ σ t y = 0) ∧ ((t, y) ∈ Z → (t, y) ∈ interior Ω ∧ v t y = v' t y)) :
    curveIntegral e σ foot f = ∫ ζ in ball (0 : ℂ) 1,
      f (Ψ (ζ, 0)).1 (Ψ (ζ, 0)).2 * ‖boxQuaternion he Ψ (ζ, 0) (1, 0)‖ ^ 2 := by
  let F (ζ : ℂ) : ℝ × Y := Ψ (ζ, 0)
  have hm {ζ : ℂ} {r : ℝ} (hζ : ζ ∈ ball 0 r) : (ζ, 0) ∈ ball (0 : ℂ × ℂ) r := by
    simpa using hζ
  have hF : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F (ball 0 2) :=
    hΨ.contMDiffOn.comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn fun ζ hζ => hm hζ
  have hFi : InjOn F (ball 0 2) := fun ζ hζ ζ' hζ' h0 =>
    congrArg Prod.fst (hΨ.injOn (hm hζ) (hm hζ') h0)
  have hFZ {ζ : ℂ} (hζ : ζ ∈ ball 0 2) : F ζ ∈ Z := (hΨ.mem_iff _ (hm hζ)).2 rfl
  have hd {ζ : ℂ} (hζ : ζ ∈ ball 0 2) := (hΨ.contMDiffOn.contMDiffAt
    (isOpen_ball.mem_nhds (hm hζ))).mdifferentiableAt (n := ∞) (by simp)
  set H : ℂ → ℂ → ℍ[ℝ] := fun ζ a => boxQuaternion he Ψ (ζ, 0) (a, 0)
  have hFd {ζ : ℂ} (hζ : ζ ∈ ball 0 2) (a : ℂ) :
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F ζ a = tangentVector e (F ζ) (H ζ a) := by
    rw [tangentVector_boxQuaternion, boxDeriv_eq_mfderiv (hd hζ)]
    exact DFunLike.congr_fun ((hd hζ).hasMFDerivAt.comp ζ ((hasFDerivAt_id (𝕜 := ℝ) ζ).prodMk
      (hasFDerivAt_const (0 : ℂ) ζ)).hasMFDerivAt).mfderiv a
  have hH {ζ : ℂ} (hζ : ζ ∈ ball 0 2) (a : ℂ) :
      H ζ (I * a) = imQ (v' (F ζ).1 (F ζ).2) * H ζ a := by
    rw [← hΨ.boxQuaternion_apply _ (hm hζ), hΨ.apply_eq _ (mem_ball_zero_iff.1 hζ)]
    simp [H]
  have h1 : closedBall (0 : ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball one_lt_two
  have hfF {t : ℝ} {y : Y} (h0 : f t y ≠ 0) (hZ : (t, y) ∈ Z) : ∃ ζ ∈ ball 0 1, F ζ = (t, y) := by
    obtain ⟨p, hp, hpt⟩ := (h t y h0).1
    have h1 : p.2 = 0 := (hΨ.mem_iff p (ball_subset_ball one_le_two hp)).1 (hpt ▸ hZ)
    obtain ⟨ζ, w⟩ := p
    obtain rfl : w = 0 := h1
    exact ⟨ζ, by simpa using hp, hpt⟩
  rw [hS.curveIntegral_eq_of_inner_eq_zero isOpen_ball (isCompact_closedBall 0 1) h1 hF hFi
    (h := fun ζ => H ζ 1) (h' := fun ζ => H ζ I) (fun ζ hζ => ⟨hFd hζ 1, hFd hζ I, ?_⟩) hf
    (fun ζ hζ h0 => ?_) fun t y ht h0 => ?_]
  · refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_closedBall
      ball_subset_closedBall fun ζ hζ => mul_eq_zero_of_left ?_ _
    by_contra h0
    obtain ⟨z, h2, h3⟩ := hfF h0 (hFZ (h1 hζ.1))
    exact hζ.2 (hFi (h1 (ball_subset_closedBall h2)) (h1 hζ.1) h3 ▸ h2)
  · have h2 : H ζ I = imQ (v' (F ζ).1 (F ζ).2) * H ζ 1 := by simpa using hH hζ 1
    have h3 : ‖H ζ 1‖ = ‖imQ (v' (F ζ).1 (F ζ).2)‖ * ‖H ζ I‖ := by
      rw [← norm_mul, ← hH hζ, I_mul_I, ← norm_neg]
      simp [H, ← map_neg]
    have h4 : ‖H ζ 1‖ ≠ 0 := fun h4 => by
      have h5 := hΨ.norm_le _ (hm hζ) (1, 0)
      rw [show ‖boxQuaternion he Ψ (ζ, 0) (1, 0)‖ = 0 from h4, mul_zero, norm_le_zero_iff] at h5
      exact one_ne_zero (congrArg Prod.fst h5)
    have h5 := inner_imQ_mul (v' (F ζ).1 (F ζ).2) (H ζ 1) (H ζ 1)
    rw [← h2, real_inner_comm] at h5
    rw [h2, norm_mul, ← mul_assoc, eq_comm, mul_eq_right₀ h4,
      mul_self_eq_one_iff, or_iff_left (by linarith [norm_nonneg (imQ (v' (F ζ).1 (F ζ).2))])] at h3
    exact ⟨norm_ne_zero_iff.1 h4, by rw [h2, norm_mul, h3, one_mul], by linarith⟩
  · have h2 := (h _ _ h0).2
    exact ⟨(h2.2 (hFZ hζ)).1, h2.1.1 (hFZ hζ)⟩
  · obtain ⟨ζ, hζ, h2⟩ := hfF h0 ((h _ _ h0).2.1.2 ht)
    exact ⟨ζ, ball_subset_closedBall hζ, h2⟩

/-- **The variation of the clock** is the product with its normal field. -/
theorem clockVariation_eq_curveIntegral {d : ℝ} {foot : ℝ × Y → ℝ × Y}
    {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hS : IsCurveSetting he u v Ω σ P B d foot R)
    {v' : ℝ → Y → Fin 3 → ℝ} {Z : Set (ℝ × Y)} {K : ℝ} {Ψ : ℂ × ℂ → ℝ × Y}
    {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (hΨ : IsAxisChart he v' K Z Ψ J) {b : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) {η : Y → Fin 3 → ℝ}
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η) (hs : tsupport b ×ˢ tsupport η ⊆ Ψ '' ball 0 1)
    (h : ∀ p ∈ tsupport b ×ˢ tsupport η, (p ∈ Z ↔ σ p.1 p.2 = 0) ∧
      (p ∈ Z → p ∈ interior Ω ∧ v p.1 p.2 = v' p.1 p.2)) {V : ℝ × Y → ℍ[ℝ]} {x : ℝ → Y → ℍ[ℝ]}
    (hx : Continuous fun p : ℝ × Y => x p.1 p.2)
    (hxV : ∀ p ∈ tsupport b ×ˢ tsupport η, p ∈ Z → x p.1 p.2 = derivMap e σ p (V p)) :
    clockVariation he v' b η Ψ V =
      -2 * curveIntegral e σ foot fun t y => ⟪clockNormal he u v σ b η t y, x t y⟫ := by
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  set T := tsupport b ×ˢ tsupport η
  let c (y : Y) : ℍ[ℝ] := imQ fun k => frameCurl he (fun i y => η y i) k y
  have hc : Continuous c := continuous_imQ.comp (FrameHodge.contMDiff_frameCurl_pi he hη).continuous
  have hcη (y : Y) (hy : c y ≠ 0) : y ∈ tsupport η := by
    by_contra h0
    have h1 := notMem_tsupport_iff_eventuallyEq.1 h0
    refine hy ((congrArg imQ (funext fun k => ?_)).trans (map_zero imQCLM))
    rw [frameCurl_congr he (μ' := fun _ _ => 0) fun i => h1.mono fun z hz => congrFun hz i]
    simp [frameCurl, FrameHodge.frameDeriv_constant]
  set f : ℝ → Y → ℝ := fun t y => ⟪clockNormal he u v σ b η t y, x t y⟫
  have hf (t : ℝ) (y : Y) (h0 : f t y ≠ 0) : b t ≠ 0 ∧ c y ≠ 0 := by
    refine ⟨fun hb0 => h0 ?_, fun hc0 => h0 ?_⟩
    · simp [f, clockNormal, hb0]
    · have h1 : pathDeriv e σ t y (c y) = 0 := by rw [hc0]; simp [pathDeriv]
      have h2 : clockNormal he u v σ b η t y = 0 := by
        rw [clockNormal, h1]
        simp [alphaPart]
      simp [f, h2]
  have hfT (t : ℝ) (y : Y) (h0 : f t y ≠ 0) : (t, y) ∈ T :=
    ⟨subset_tsupport b (hf t y h0).1, hcη y (hf t y h0).2⟩
  have hT := isTestField_clockNormal (he := he) (η := η) hS.isNormalSection.contMDiff hn
    hS.contMDiff hb hbc hη
  have hfc : IsCurveFunction σ Ω f := by
    refine ⟨hT.1.continuous.inner hx, .intro' (hbc.isCompact.prod (isClosed_tsupport η).isCompact)
      ((isClosed_tsupport b).prod (isClosed_tsupport η)) fun p hp =>
        not_not.1 (mt (hfT p.1 p.2) hp), ?_⟩
    have h1 : IsClosed ({p : ℝ × Y | σ p.1 p.2 = 0} ∩ T) :=
      (isClosed_eq hS.isNormalSection.contMDiff.continuous continuous_const).inter
        ((isClosed_tsupport b).prod (isClosed_tsupport η))
    refine (closure_minimal (inter_subset_inter_right _ fun p hp => hfT p.1 p.2 hp) h1).trans ?_
    exact fun p hp => interior_subset ((h p hp.2).2 ((h p hp.2).1.2 hp.1)).1
  let F (ζ : ℂ) : ℝ × Y := Ψ (ζ, 0)
  rw [hΨ.curveIntegral_eq hS hfc fun t y h0 => ⟨hs (hfT t y h0), h _ (hfT t y h0)⟩, clockVariation,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_ball fun ζ hζ => ?_
  have hζ : ζ ∈ ball 0 2 := ball_subset_ball one_le_two hζ
  have hFZ : F ζ ∈ Z := (hΨ.mem_iff (ζ, 0) (by simpa using hζ)).2 rfl
  show lineVolume (v' (F ζ).1 (F ζ).2) ((2 * b (F ζ).1) • c (F ζ).2) (V (F ζ))
    (boxQuaternion he Ψ (ζ, 0) (1, 0)) =
      -2 * (f (F ζ).1 (F ζ).2 * ‖boxQuaternion he Ψ (ζ, 0) (1, 0)‖ ^ 2)
  by_cases h0 : b (F ζ).1 ≠ 0 ∧ c (F ζ).2 ≠ 0
  swap
  · have h1 : (2 * b (F ζ).1) • c (F ζ).2 = 0 := by
      rw [smul_eq_zero, mul_eq_zero]
      tauto
    simp [h1, not_not.1 (mt (hf _ _) h0), lineVolume]
  have hT' {q : ℝ × Y} (h1 : b q.1 ≠ 0) (h2 : c q.2 ≠ 0) : q ∈ T := ⟨subset_tsupport b h1, hcη _ h2⟩
  obtain ⟨⟨h1, -⟩, h2⟩ := h _ (hT' h0.1 h0.2)
  obtain ⟨h3, h4⟩ := h2 hFZ
  have h5 : ∀ᶠ q : ℝ × Y in 𝓝 (F ζ), q ∈ Z → σ q.1 q.2 = 0 := by
    filter_upwards [(hb.continuous.comp continuous_fst).continuousAt.eventually_ne h0.1,
      (hc.comp continuous_snd).continuousAt.eventually_ne h0.2] with q h7 h8
    exact (h _ (hT' h7 h8)).1.1
  have h6 := hΨ.derivMap_eq_zero hS.isNormalSection.contMDiff hζ h5 1
  have h8 : f (F ζ).1 (F ζ).2 = -(b (F ζ).1 * ⟪derivMap e σ (F ζ) (imQ (v (F ζ).1 (F ζ).2) *
      c (F ζ).2), derivMap e σ (F ζ) (V (F ζ))⟫) := by
    rw [← real_inner_smul_left, ← inner_neg_left, ← hxV _ (hT' h0.1 h0.2) hFZ]
    exact congrArg (⟪·, _⟫) (hS.isNormalSection.clockNormal_eq (interior_subset h3)
      (h1 hFZ) hn hn1 hS.contMDiff hS.dotProduct_self)
  rw [← h4, lineVolume_eq_inner hS.isNormalSection hn hn1 hS.contMDiff hS.dotProduct_self
    (h1 hFZ) (interior_subset h3) h6, h8, mul_smul_comm, map_smul, real_inner_smul_left]
  ring

end SeibergWitten.MovingPath
