/-
The extended Hessian on the zero modes of a vortex along a closed orbit.
-/
import Canon.Lemmas.SeibergWitten.SpinorFlow.LoopHessian
import Canon.Lemmas.SeibergWitten.VortexLine.SmallFields
import Canon.Lemmas.SeibergWitten.VortexLine.TubeEstimate

/-!
# Zero modes along a closed orbit

Near a vortex along a closed orbit the extended Hessian sends the multiples `s m` of a zero mode `m`
of the vortex nearly to the multiples `i (s' - a s) m`, where `s' = a s` is the linear part of the
equations.

## Main definition

* `SeibergWitten.VortexLine.IsLineMode`: a zero mode with its linear equation.

## Main results

* `SeibergWitten.VortexLine.IsLineMode.exists_norm_sub_le`: the terms of higher order.
* `SeibergWitten.VortexLine.IsLineMode.exists_norm_le`: the estimate in square mean.
-/

open Complex MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.PlaneVortex
open EmbeddedContact.Ends (loops loopDeriv)
open FarTopology.InstantonClosed (FrameFields)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The zero mode `m` of a vortex along a closed orbit: the linear part of the equations holds for
its multiples `s m` with the second parts `N s` if `s' = a s`. -/
structure IsLineMode (T : LinearTube e) (κ : ℝ) (q α : ℂ → ℂ)
    (η : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)) (m : ℂ → EuclideanSpace ℂ (Fin 2))
    (a : ℝ → ℂ →L[ℝ] ℂ) (N : ℝ × ℂ → ℂ →L[ℝ] EuclideanSpace ℂ (Fin 2)) : Prop where
  isDecaying : IsDecaying fun _ => m
  linearised_eq_zero (z : ℂ) : linearised κ q α m z = 0
  hasDecay : HasDecay N
  equation (t : ℝ) (z s : ℂ) : adjointLinearised κ q α (fun w => N (t, w) s) z +
    bracketFirst κ (s • m z) (η t z) +
    I • (transport q (T.rotation t) (T.shear t) (s • m) z + a t s • m z) = 0

/-- The pair is near the vortex with the second parts `η + r B` in a linear tube, in lengths `ρ⁻¹`,
where `r B` is cut off. -/
def IsNearVortex (T : LinearTube e) (κ : ℝ) (q α : ℂ → ℂ) (η : ℝ → ℂ → EuclideanSpace ℂ (Fin 2))
    (B : ℂ → EuclideanSpace ℂ (Fin 2)) (C ρ r : ℝ) (w : MonopoleFloer.Field Y) : Prop :=
  ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → ‖extendedSection (0, w) (T p) -
    vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2 - √(2 * κ) • pairValue 0
      (η p.1 (ρ * p.2) + (r * T.cutoff p.2) • B (ρ * p.2))‖ * ρ ≤ C * (1 + ‖ρ * p.2‖ ^ 2)

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {T : LinearTube e} {κ C : ℝ}
  {q α : ℂ → ℂ} {η : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {m B : ℂ → EuclideanSpace ℂ (Fin 2)}
  {a : ℝ → ℂ →L[ℝ] ℂ} {N : ℝ × ℂ → ℂ →L[ℝ] EuclideanSpace ℂ (Fin 2)}

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
theorem IsLineMode.contDiff (h : IsLineMode T κ q α η m a N) : ContDiff ℝ ∞ m :=
  h.isDecaying.1.comp (contDiff_const (c := (0 : ℝ)) |>.prodMk contDiff_id)

/-- Decaying functions and their derivatives are bounded by exponential functions. -/
theorem HasDecay.exists_norm_le_exp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u : ℝ × ℂ → G} (h : HasDecay u) : ∃ c C, 0 < c ∧ 0 ≤ C ∧
      ∀ p, ‖u p‖ ≤ C * Real.exp (-c * ‖p.2‖) ∧
        ‖_root_.fderiv ℝ u p‖ ≤ C * Real.exp (-c * ‖p.2‖) := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨C₀, h0, h1⟩ := h.exists_nonneg 0
  obtain ⟨C₁, h2, h3⟩ := h.exists_nonneg 1
  refine ⟨c, C₀ + C₁, hc, by positivity, fun p => ⟨?_, ?_⟩⟩
  · have := h1 p
    rw [norm_iteratedFDeriv_zero] at this
    exact this.trans (by gcongr; linarith)
  · have := h3 p
    rw [norm_iteratedFDeriv_one] at this
    exact this.trans (by gcongr; linarith)

/-- Decaying operators at the points of a line. -/
theorem HasDecay.exists_norm_apply_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {N : ℝ × ℂ → ℂ →L[ℝ] G} (h : HasDecay N) : ∃ c C, 0 < c ∧ 0 ≤ C ∧ ∀ (t : ℝ) (z s : ℂ),
      DifferentiableAt ℝ (fun w => N (t, w) s) z ∧
      ‖N (t, z) s‖ ≤ C * Real.exp (-c * ‖z‖) * ‖s‖ ∧
      ‖_root_.fderiv ℝ (fun w => N (t, w) s) z‖ ≤ C * Real.exp (-c * ‖z‖) * ‖s‖ := by
  obtain ⟨c, C, hc, hC, h1⟩ := h.exists_norm_le_exp
  refine ⟨c, C, hc, hC, fun t z s => ?_⟩
  have h2 : HasFDerivAt (fun w => N (t, w) s) _ z := ((h.contDiff.differentiable (by simp)
    (t, z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right t z)).clm_apply (hasFDerivAt_const s z)
  refine ⟨h2.differentiableAt, ((N (t, z)).le_opNorm s).trans (mul_le_mul_of_nonneg_right
    (h1 (t, z)).1 (norm_nonneg s)),
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_⟩
  have h3 : _root_.fderiv ℝ (fun w => N (t, w) s) z v = _root_.fderiv ℝ N (t, z) (0, v) s := by
    rw [h2.fderiv]
    simp
  have h4 := (_root_.fderiv ℝ N (t, z)).le_of_opNorm_le (h1 (t, z)).2 (0, v)
  rw [h3, mul_right_comm]
  refine ((_root_.fderiv ℝ N (t, z) (0, v)).le_opNorm s).trans ?_
  gcongr
  simpa [Prod.norm_def] using h4

/-- Polynomials grow more slowly than exponential functions. -/
private theorem exists_one_add_sq_mul_exp_le {c : ℝ} (hc : 0 < c) :
    ∃ C, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x →
      (1 + x ^ 2) * Real.exp (-c * x) ≤ C * Real.exp (-(c / 2) * x) := by
  refine ⟨1 + 8 / c ^ 2, by positivity, fun x hx => ?_⟩
  have h1 := Real.quadratic_le_exp_of_nonneg (x := c / 2 * x) (by positivity)
  have h2 : 1 + x ^ 2 ≤ (1 + 8 / c ^ 2) * Real.exp (c / 2 * x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
    have h3 : 8 / c ^ 2 * ((c / 2 * x) ^ 2 / 2) = x ^ 2 := by field_simp; norm_num
    have h4 : 0 ≤ 8 / c ^ 2 * (1 + c / 2 * x) := by positivity
    have h5 : 0 ≤ c / 2 * x + (c / 2 * x) ^ 2 / 2 := by positivity
    linarith
  have h3 : Real.exp (-(c / 2) * x) = Real.exp (c / 2 * x) * Real.exp (-c * x) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h3, ← mul_assoc]
  gcongr

/-- **The extended Hessian on a zero mode.** -/
theorem IsLineMode.exists_norm_sub_le (h : IsLineMode T κ q α η m a N) (hT : T.IsAdapted he u v b)
    (hκ : 0 < κ) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hC : 0 ≤ C) :
    ∃ K c, 0 ≤ K ∧ 0 < c ∧ ∀ ρ, 1 ≤ ρ → ∀ (r : ℝ) (w : MonopoleFloer.Field Y)
      (hw : IsSmoothField w), IsNearVortex T κ q α η B C ρ r w →
      ∀ s s' : loops, (∀ t, (s' : ℝ → ℂ) t =
        I * (T.period⁻¹ • (loopDeriv s : ℝ → ℂ) t - a (T.period * t) ((s : ℝ → ℂ) t))) →
      ∀ (t : ℝ) (z : ℂ), ‖z‖ < ρ * T.radius →
        ‖(sliceOperator hn isSmoothMap_zero hw (T.loopField ρ he h.contDiff s) -
            T.loopField ρ he h.contDiff s') (T (T.period * t, z / ρ)) -
          firstPair ((ρ * T.cutoff (z / ρ)) • ((r * T.cutoff (z / ρ)) • bracketFirst κ
            ((s : ℝ → ℂ) t • m z) (B z) - adjointLinearised κ q α
              (fun w => N (T.period * t, w) ((s : ℝ → ℂ) t)) z))‖ ≤
          K * Real.exp (-c * ‖z‖) * ‖(s : ℝ → ℂ) t‖ := by
  obtain ⟨K, hK0, hK⟩ := hT.exists_norm_sub_le hκ hn h.contDiff h.linearised_eq_zero hC
  obtain ⟨c, C₀, hc, hC0, h1⟩ := (isDecaying_iff.1 h.isDecaying).exists_norm_le_exp
  obtain ⟨C₁, hC1, h2⟩ := exists_one_add_sq_mul_exp_le hc
  refine ⟨K * (C₀ * C₁), c / 2, by positivity, by positivity,
    fun ρ hρ r w hw hwv s s' hs t z hz => ?_⟩
  have hρ0 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 (one_pos.trans_le hρ).ne'
  have h3 := hK ρ hρ (fun t z => η t z + (r * T.cutoff (z / ρ)) • B z) w hw (by
    simpa only [mul_div_cancel_left₀ _ hρ0, IsNearVortex] using hwv) s t z hz
  have h4 : T.loopField ρ he h.contDiff s' (T (T.period * t, z / ρ)) =
      firstPair ((ρ * T.cutoff (z / ρ)) • (s' : ℝ → ℂ) t • m z) := by
    rw [T.loopField_apply]
    · simp only [mul_div_cancel₀ _ hρ0, mul_div_cancel_left₀ _ T.period_pos.ne']
    · rwa [norm_div, norm_real, Real.norm_of_nonneg (one_pos.trans_le hρ).le,
        div_lt_iff₀' (one_pos.trans_le hρ)]
  have h5 := h.equation (T.period * t) z ((s : ℝ → ℂ) t)
  rw [FrameFields.coe_sub, Pi.sub_apply, h4, sub_sub, ← map_add, ← smul_add]
  refine le_trans (Eq.le ?_) (h3.trans ?_)
  · congr 4
    rw [hs, bracketFirst_add_right, bracketFirst_smul_right]
    linear_combination (norm := module) (-1 : ℂ) • h5
  · have h6 := h2 ‖z‖ (norm_nonneg z)
    have h7 := (h1 (0, z)).1
    calc K * ((1 + ‖z‖ ^ 2) * ‖m z‖) * ‖(s : ℝ → ℂ) t‖
        ≤ K * ((1 + ‖z‖ ^ 2) * (C₀ * Real.exp (-c * ‖z‖))) * ‖(s : ℝ → ℂ) t‖ := by gcongr
      _ = K * (C₀ * ((1 + ‖z‖ ^ 2) * Real.exp (-c * ‖z‖))) * ‖(s : ℝ → ℂ) t‖ := by ring
      _ ≤ K * (C₀ * (C₁ * Real.exp (-(c / 2) * ‖z‖))) * ‖(s : ℝ → ℂ) t‖ := by gcongr
      _ = _ := by ring

theorem norm_firstPair (x : EuclideanSpace ℂ (Fin 2)) : ‖firstPair x‖ = ‖x‖ := by
  have h := norm_pairValue_sq x 0
  rw [norm_zero, zero_pow two_ne_zero, add_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
/-- The main terms of the extended Hessian on a zero mode decay. -/
theorem IsLineMode.exists_norm_main_le (h : IsLineMode T κ q α η m a N) (hκ : 0 ≤ κ)
    (hq : ∃ C, ∀ z, ‖q z‖ ≤ C) (hα : ∀ z, ‖α z‖ ≤ 1) (hB : ∃ C, ∀ z, ‖B z‖ ≤ C) :
    ∃ K c, 0 ≤ K ∧ 0 < c ∧ ∀ (t : ℝ) (z s : ℂ),
      ‖bracketFirst κ (s • m z) (B z)‖ ≤ K * Real.exp (-c * ‖z‖) * ‖s‖ ∧
      ‖adjointLinearised κ q α (fun w => N (t, w) s) z‖ ≤ K * Real.exp (-c * ‖z‖) * ‖s‖ := by
  obtain ⟨c, C, hc, hC, h1⟩ := (isDecaying_iff.1 h.isDecaying).exists_norm_le_exp
  obtain ⟨c', C', hc', hC', h2⟩ := h.hasDecay.exists_norm_apply_le
  obtain ⟨A, hA⟩ := hq
  obtain ⟨D, hD⟩ := hB
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  set k := 2 * √κ * (C * D) with hk
  set k' := (4 + A + 2 * √(2 * κ)) * C' with hk'
  refine ⟨k + k', min c c', by positivity, lt_min hc hc', fun t z s => ⟨?_, ?_⟩⟩
  · have h3 : Real.exp (-c * ‖z‖) ≤ Real.exp (-min c c' * ‖z‖) := by
      gcongr
      exact min_le_left _ _
    calc ‖bracketFirst κ (s • m z) (B z)‖ ≤ 2 * √κ * (‖s • m z‖ * ‖B z‖) :=
          norm_bracketFirst_le hκ _ _
      _ ≤ 2 * √κ * (‖s‖ * (C * Real.exp (-c * ‖z‖)) * D) := by
          rw [norm_smul]
          gcongr
          · exact (h1 (0, z)).1
          · exact hD z
      _ = k * Real.exp (-c * ‖z‖) * ‖s‖ := by ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
  · have h3 : Real.exp (-c' * ‖z‖) ≤ Real.exp (-min c c' * ‖z‖) := by
      gcongr
      exact min_le_right _ _
    obtain ⟨h4, h5, h6⟩ := h2 t z s
    have h6 := (norm_linearised_le (κ := κ) h4 h5 h6 (hA z) (hα z)).2
    refine h6.trans ?_
    calc _ = k' * Real.exp (-c' * ‖z‖) * ‖s‖ := by ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)

/-- The extended Hessian on a multiple of a mode vanishes off the tube. -/
theorem sliceOperator_loopField_eq_zero {ρ : ℝ} {hm : ContDiff ℝ ∞ m}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {w : MonopoleFloer.Field Y}
    (hw : IsSmoothField w) (s : loops) {y : Y} (hy : y ∉ T.image T.radius) :
    sliceOperator hn isSmoothMap_zero hw (T.loopField ρ he hm s) y = 0 := by
  have hr := T.radius_pos
  refine sliceOperator_eq_zero hn hw (T.eventuallyEq_zero (d := 2 * T.radius / 3) (by linarith)
    (fun y hy => ?_) fun ⟨p, hp, h⟩ => hy ⟨p, lt_of_le_of_lt hp
      (by linarith : 2 * T.radius / 3 < T.radius), h⟩)
  by_cases h : y ∈ T.image T.radius
  · obtain ⟨p, hp, rfl⟩ := h
    rw [T.loopField_apply ρ hp, T.cutoff_eq_zero (not_lt.1 fun h => hy ⟨p, h, rfl⟩), mul_zero,
      zero_smul, map_zero]
  · exact T.loopField_eq_zero ρ h

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **The extended Hessian nearly keeps the multiples of a zero mode.** -/
theorem IsLineMode.exists_norm_le (h : IsLineMode T κ q α η m a N) (hT : T.IsAdapted he u v b)
    (hα : IsVortex κ q α) (hκ : 0 < κ) (hq : ∃ C, ∀ z, ‖q z‖ ≤ C) (hB : ∃ C, ∀ z, ‖B z‖ ≤ C)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hC : 0 ≤ C) :
    ∃ K, 0 ≤ K ∧ ∀ ρ, 1 ≤ ρ → ∀ (r : ℝ) (w : MonopoleFloer.Field Y) (hw : IsSmoothField w),
      IsNearVortex T κ q α η B C ρ r w →
      ∀ s s' : loops, (∀ t, (s' : ℝ → ℂ) t =
        I * (T.period⁻¹ • (loopDeriv s : ℝ → ℂ) t - a (T.period * t) ((s : ℝ → ℂ) t))) →
      ‖sliceOperator hn isSmoothMap_zero hw (T.loopField ρ he h.contDiff s) -
        T.loopField ρ he h.contDiff s'‖ ≤ K * (1 + |r|) * ‖s‖ := by
  obtain ⟨K₁, c₁, hK₁, hc₁, h1⟩ := h.exists_norm_sub_le (B := B) hT hκ hn hC
  obtain ⟨K₂, c₂, hK₂, hc₂, h2⟩ := h.exists_norm_main_le hκ.le hq hα.norm_le_one hB
  set c := min c₁ c₂ with hc
  have hc0 : 0 < c := lt_min hc₁ hc₂
  set J := ∫ z : ℂ, Real.exp (-(2 * c) * ‖z‖) with hJ
  have hJi := AndersenKashaev.integrable_exp_neg_mul_norm (volume : Measure ℂ) (by positivity :
    0 < 2 * c)
  refine ⟨√(T.period * J) * (K₁ + K₂), by positivity, fun ρ hρ r w hw hwv s s' hs => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have h3 : ∀ z : ℂ, ((K₁ + K₂) * (1 + |r|) * Real.exp (-c * ‖z‖)) ^ 2 =
      ((K₁ + K₂) * (1 + |r|)) ^ 2 * Real.exp (-(2 * c) * ‖z‖) := fun z => by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have h4 := T.norm_sq_le_of_pull ρ (b := s) hρ0 (V := sliceOperator hn isSmoothMap_zero hw
    (T.loopField ρ he h.contDiff s) - T.loopField ρ he h.contDiff s') (fun y hy => by
      rw [FrameFields.coe_sub, Pi.sub_apply, sliceOperator_loopField_eq_zero hn hw s hy,
        T.loopField_eq_zero ρ hy, sub_zero])
    (Ψ := fun z => (K₁ + K₂) * (1 + |r|) * Real.exp (-c * ‖z‖)) (by
      simp only [h3]
      exact hJi.const_mul _) fun t z hz => ?_
  · simp only [h3, integral_const_mul] at h4
    refine le_of_sq_le_sq (h4.trans_eq ?_) (by positivity)
    simp only [mul_pow]
    rw [Real.sq_sqrt (mul_nonneg T.period_pos.le (integral_nonneg fun _ => (Real.exp_pos _).le))]
    ring
  · have h5 := h1 ρ hρ r w hw hwv s s' hs t z hz
    obtain ⟨h6, h7⟩ := h2 (T.period * t) z ((s : ℝ → ℂ) t)
    have hχ := T.cutoff_mem_Icc (z / ρ)
    have e1 : Real.exp (-c₁ * ‖z‖) ≤ Real.exp (-c * ‖z‖) := Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (norm_nonneg _))
    have e2 : Real.exp (-c₂ * ‖z‖) ≤ Real.exp (-c * ‖z‖) := Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (norm_nonneg _))
    refine (norm_le_norm_sub_add _ _).trans ((add_le_add h5 le_rfl).trans ?_)
    rw [norm_firstPair, norm_smul, norm_mul, Real.norm_of_nonneg hρ0.le, Real.norm_of_nonneg hχ.1]
    set X := Real.exp (-c * ‖z‖) * ‖(s : ℝ → ℂ) t‖ with hX
    have hX0 : 0 ≤ X := by positivity
    have h8 : ‖(r * T.cutoff (z / ρ)) • bracketFirst κ ((s : ℝ → ℂ) t • m z) (B z) -
        adjointLinearised κ q α (fun w => N (T.period * t, w) ((s : ℝ → ℂ) t)) z‖ ≤
          (1 + |r|) * (K₂ * X) := by
      have e3 : K₂ * Real.exp (-c₂ * ‖z‖) * ‖(s : ℝ → ℂ) t‖ ≤ K₂ * X := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e2 (norm_nonneg _)) hK₂
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hχ.1, add_mul, one_mul,
        add_comm]
      refine add_le_add (h7.trans e3) (mul_le_mul ?_ (h6.trans e3) (norm_nonneg _) (abs_nonneg r))
      exact mul_le_of_le_one_right (abs_nonneg r) hχ.2
    have h9 : K₁ * Real.exp (-c₁ * ‖z‖) * ‖(s : ℝ → ℂ) t‖ ≤ ρ * ((1 + |r|) * (K₁ * X)) := by
      have h10 : K₁ * Real.exp (-c₁ * ‖z‖) * ‖(s : ℝ → ℂ) t‖ ≤ 1 * (1 * (K₁ * X)) := by
        rw [one_mul, one_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e1 (norm_nonneg _)) hK₁
      exact h10.trans (by gcongr; linarith [abs_nonneg r])
    have h10 : ρ * T.cutoff (z / ρ) * ‖(r * T.cutoff (z / ρ)) • bracketFirst κ
        ((s : ℝ → ℂ) t • m z) (B z) - adjointLinearised κ q α
          (fun w => N (T.period * t, w) ((s : ℝ → ℂ) t)) z‖ ≤ ρ * ((1 + |r|) * (K₂ * X)) :=
      mul_le_mul (mul_le_of_le_one_right hρ0.le hχ.2) h8 (norm_nonneg _) hρ0.le
    refine (add_le_add h9 h10).trans_eq ?_
    rw [hX]
    ring

end SeibergWitten.VortexLine
