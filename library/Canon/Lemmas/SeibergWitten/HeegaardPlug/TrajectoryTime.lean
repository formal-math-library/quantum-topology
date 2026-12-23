/-
The time along the trajectories of a field with a Heegaard plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Energy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Winding

/-!
# The time along a trajectory

The field of an ellipsoid with a Heegaard plug runs through the plug in the direction of increasing
time. Outside the plug the lines are those of the ellipsoid, and their time continues the one of the
plug, up to multiples of the length `T` of the long orbit. So there is a time along each trajectory.
The integral of the one-form is at least half the time outside the plug.

## Main definitions

* `SeibergWitten.HeegaardPlug.Realisation.IsTime`: the function `θ` is a time along `γ`.

## Main results

* `SeibergWitten.HeegaardPlug.Realisation.exists_isTime`: each trajectory has a time.
-/

open Complex Filter HeegaardFloer Manifold MeasureTheory Metric Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A function that grows by more than `T / 2 - 2` in the time `T`, never faster than with the speed
`1 / 2`, and stays the same at the times `[0, 3]`. -/
theorem exists_slowTime {T : ℝ} (hT : 6 < T) : ∃ (G ρ : ℝ → ℝ) (c : ℝ), T / 2 - 2 < c ∧
    (∀ x, HasDerivAt G (ρ x) x) ∧ (∀ x, 0 ≤ ρ x ∧ ρ x ≤ 1 / 2) ∧
      (∀ x, ∀ k : ℤ, G (x + k * T) = G x + k * c) ∧
        ∀ x ∈ Icc 0 3, G x = 0 ∧ ∀ k : ℤ, ρ (x + k * T) = 0 := by
  set g : ℝ → ℝ := fun x => max 0 (min (1 / 2) (min (2 * (x - 3)) (2 * (T - x))))
  have hg : Continuous g := by fun_prop
  have hg0 (x : ℝ) (hx : x ≤ 3) : g x = 0 :=
    max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
  have hgT : g T = 0 := max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans (by simp)))
  set ρ : ℝ → ℝ := fun x => g (T * Int.fract (x / T))
  have hT0 : T ≠ 0 := by linarith
  have hρ : Continuous ρ := (ContinuousOn.comp_fract'' (f := fun r => g (T * r)) (by fun_prop)
    (by simp only [mul_zero, mul_one, hgT]; exact hg0 0 (by norm_num))).comp
      (continuous_id.div_const T)
  have hρT (x : ℝ) (k : ℤ) : ρ (x + k * T) = ρ x := by
    simp only [ρ]
    rw [add_div, mul_div_cancel_right₀ _ hT0, Int.fract_add_intCast]
  have hρg (x : ℝ) (hx : x ∈ Ico 0 T) : ρ x = g x := by
    simp only [ρ]
    rw [Int.fract_eq_self.2 ⟨div_nonneg hx.1 (by linarith), (div_lt_one (by linarith)).2 hx.2⟩,
      mul_div_cancel₀ _ hT0]
  have hρ0 (x : ℝ) (hx : x ∈ Icc 0 3) : ρ x = 0 := by
    rw [hρg x ⟨hx.1, by linarith [hx.2]⟩, hg0 x hx.2]
  have h0 (x : ℝ) : 0 ≤ ρ x := le_max_left _ _
  have hI (a b : ℝ) : IntervalIntegrable ρ volume a b := hρ.intervalIntegrable a b
  refine ⟨fun x => ∫ y in 0..x, ρ y, ρ, ∫ y in 0..T, ρ y, ?_,
    fun x => (hρ.integral_hasStrictDerivAt 0 x).hasDerivAt,
    fun x => ⟨h0 x, max_le (by norm_num) (min_le_left _ _)⟩, fun x k => ?_,
    fun x hx => ⟨?_, fun k => by rw [hρT, hρ0 x hx]⟩⟩
  · calc T / 2 - 2 < (T - 1 / 4 - (3 + 1 / 4)) • (1 / 2) := by
          rw [smul_eq_mul]
          linarith
      _ = ∫ y in (3 + 1 / 4 : ℝ)..(T - 1 / 4), (1 / 2 : ℝ) :=
          (intervalIntegral.integral_const _).symm
      _ ≤ ∫ y in (3 + 1 / 4 : ℝ)..(T - 1 / 4), ρ y := by
          refine intervalIntegral.integral_mono_on (by linarith) (by simp) (hI _ _) fun y hy => ?_
          rw [hρg y ⟨by linarith [hy.1], by linarith [hy.2]⟩]
          exact (le_min le_rfl (le_min (by linarith [hy.1]) (by linarith [hy.2]))).trans
            (le_max_right _ _)
      _ ≤ ∫ y in 0..T, ρ y := intervalIntegral.integral_mono_interval (by norm_num)
          (by linarith) (by linarith) (ae_of_all _ h0) (hI _ _)
  · have h1 : Function.Periodic ρ T := fun x => by simpa using hρT x 1
    have h2 := h1.intervalIntegral_add_zsmul_eq k x hI
    rw [zsmul_eq_mul, zsmul_eq_mul, h1.intervalIntegral_add_eq x 0, zero_add] at h2
    exact (intervalIntegral.integral_add_adjacent_intervals (hI 0 x) (hI x _)).symm.trans
      (congrArg _ h2)
  · refine (intervalIntegral.integral_congr fun y hy => ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le hx.1] at hy
    exact hρ0 y ⟨hy.1, hy.2.trans hx.2⟩

/-- Angles with the same exponential. -/
theorem exists_eq_add_mul {T : ℝ} (hT : T ≠ 0) {x y : ℝ}
    (h : exp (2 * π / T * (x * I)) = exp (2 * π / T * (y * I))) : ∃ k : ℤ, x = y + k * T := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨k, ?_⟩
  have h4 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT
  have h5 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp at hk
  rw [mul_comm (k : ℝ)]
  exact_mod_cast hk

/-- A curve in the plane that turns with a given speed has an angle. -/
theorem exists_angle_of_hasDerivAt {T : ℝ} (hT : T ≠ 0) {z : ℝ → ℂ} {s : ℝ → ℝ} (hs : Continuous s)
    (hz : ∀ t, HasDerivAt z (2 * π / T * (s t * I) * z t) t) :
    ∃ θ : ℝ → ℝ, (∀ t, HasDerivAt θ (s t) t) ∧
      ∀ t, z t = ‖z 0‖ * exp (2 * π / T * (θ t * I)) := by
  set φ : ℝ → ℝ := fun t => ∫ r in 0..t, s r
  have h1 (t : ℝ) : HasDerivAt φ (s t) t := (hs.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h3 (t : ℝ) : z t = z 0 * exp (2 * π / T * (φ t * I)) := by
    have h4 (t : ℝ) : HasDerivAt (fun t => z t * exp (-(2 * π / T * (φ t * I)))) 0 t := by
      refine ((hz t).mul (((h1 t).ofReal_comp.mul_const I).const_mul (2 * π / T : ℂ)).neg.cexp
        ).congr_deriv ?_
      ring
    have h5 := is_const_of_deriv_eq_zero (fun t => (h4 t).differentiableAt)
      (fun t => (h4 t).deriv) t 0
    have h6 : φ 0 = 0 := intervalIntegral.integral_same
    simp only [h6, ofReal_zero, zero_mul, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h5
    rw [← h5, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  refine ⟨fun t => φ t + T / (2 * π) * (z 0).arg, fun t => (h1 t).add_const _, fun t => ?_⟩
  rw [h3]
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (z 0)]
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  have h4 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT
  push_cast
  field_simp
  ring

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) X} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} {β : OpenPartialHomeomorph (ℂ × ℝ) X}
  {T s u C : ℝ} {E : Ellipsoid o' T} {P : Plug o ι a b c μ β} {thin : Set (S × ℝ)}

namespace ExactField

variable {F : ExactField o} {γ : ℝ → M}

/-- The derivative of a function along a trajectory. -/
theorem IsTrajectory.hasDerivAt (hγ : F.IsTrajectory γ) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : M → V} {t : ℝ} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f (γ t)) :
    HasDerivAt (fun t => f (γ t))
      (show V from mfderiv (𝓡 3) 𝓘(ℝ, V) f (γ t) (F.vector (F.field (γ t)) (γ t))) t := by
  have h1 := HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := V)
    (hasMFDerivAt_iff_hasFDerivAt.1 (HasMFDerivAt.comp t hf.hasMFDerivAt (hγ t)))
  refine h1.congr_deriv (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, V) f (γ t)) ?_)
  exact one_smul ℝ _

/-- The field is a smooth section. -/
theorem contMDiff_vector (F : ExactField o) : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun x => (⟨x, F.vector (F.field x) x⟩ : TangentBundle (𝓡 3) M) :=
  ContMDiff.sum_section fun k _ => ContMDiff.smul_section
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).contDiff.contMDiff.comp
      F.contMDiff) (contMDiffOn_univ.1 (F.isFrame.contMDiffOn k))

/-- The derivative of a smooth function along the field is continuous. -/
theorem continuous_mfderiv_vector (F : ExactField o) {f : M → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) : Continuous fun x =>
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x (F.vector (F.field x) x)) :=
  ((isSmoothForm_differential hf).contMDiff_apply_vectorField F.contMDiff_vector).continuous.congr
    fun x => differential_apply (hf.mdifferentiableAt (by simp)) _

/-- A trajectory that meets a zero of the field stays there. -/
theorem IsTrajectory.field_ne_zero [T2Space M] (hγ : F.IsTrajectory γ) (h0 : F.field (γ 0) ≠ 0)
    (t : ℝ) : F.field (γ t) ≠ 0 := by
  intro h
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  have h1 : F.vector (F.field (γ t)) (γ t) = 0 := by simp [vector, h]
  have h2 := isMIntegralCurve_eq_of_contMDiff (γ' := fun _ => γ t) (t₀ := t)
    (fun _ => BoundarylessManifold.isInteriorPoint) (F.contMDiff_vector.of_le (by norm_num)) hγ
    (isMIntegralCurve_const h1) rfl
  rw [congrFun h2 0] at h0
  exact h0 h

end ExactField

namespace Realisation

/-- The function `θ` is a time along the trajectory `γ`. In the plug it is the time of the plug, up
to a multiple of `T`. If `γ` returns to a point, off the short orbit, then `θ` has grown by a
multiple of `T`. The integral of the one-form is bounded by a multiple of the time, and it is large
if the time grows by `T`, or if `γ` returns to the plug. -/
structure IsTime (R : Realisation E P u thin) (γ : ℝ → M) (θ : ℝ → ℝ) : Prop where
  density_pos (t : ℝ) : 0 < R.density (γ t)
  strictMono : StrictMono θ
  exists_eq (t : ℝ) (ht : γ t ∈ core β P.outer) : ∃ k : ℤ, θ t = P.time (γ t) + k * T
  exists_forall_eq (U : Set ℝ) (hU : IsOpen U) (hU' : IsPreconnected U)
    (h : ∀ t ∈ U, γ t ∈ interior (core β P.outer)) : ∃ k : ℤ, ∀ t ∈ U, θ t = P.time (γ t) + k * T
  eq_short_or (t t' : ℝ) (h : γ t' = γ t) :
    (∃ r, γ t = P.outer (E.short (r, 0))) ∨ ∃ k : ℤ, θ t' = θ t + k * T
  exists_integral_le : ∃ B, ∀ t t', t ≤ t' → ∫ r in t..t', R.density (γ r) ≤ B * (θ t' - θ t)
  lt_integral (t t' : ℝ) (ht : t ≤ t')
    (h : θ t + T ≤ θ t' ∨ ∃ k : ℤ, θ t ≤ 3 + k * T ∧ (k + 1) * T ≤ θ t') :
    T / 2 - 2 < ∫ r in t..t', R.density (γ r)

/-- The speed of the time along the field, and one outside the plug, is a continuous function. -/
theorem exists_rate [T2Space X] (R : Realisation E P u thin) (hβ : cylinder 1 0 3 ⊆ β.source) :
    ∃ f : M → ℝ, Continuous f ∧ (∀ x ∈ interior (core β P.outer),
      f x = (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time x (R.vector (R.field x) x))) ∧
        ∀ x ∉ interior (core β P.outer), f x = 1 := by
  classical
  have h1 (x : M) (hx : x ∈ core β P.outer) (hx' : x ∉ interior (core β P.outer)) :
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time x (R.vector (R.field x) x)) = 1 := by
    have h2 : x ∉ R.handles := fun h => hx' (R.handles_subset h).1
    rw [R.mfderiv_time x hx h2, R.dotProduct_self x hx h2]
  refine ⟨fun x => if x ∈ core β P.outer then
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time x (R.vector (R.field x) x)) else 1, ?_,
    fun x hx => if_pos (interior_subset hx), fun x hx => ite_eq_right_iff.2 fun h => h1 x h hx⟩
  exact continuous_if (fun x hx => h1 x ((P.isClosed_core hβ).frontier_subset hx) hx.2)
    (R.continuous_mfderiv_vector P.contMDiff_time).continuousOn continuousOn_const

/-- The angle of the complex time along a trajectory. -/
theorem exists_angle [T2Space M] [CompactSpace X] (R : Realisation E P u thin) (hT : T ≠ 0)
    (hβ : cylinder 1 0 3 ⊆ β.source) {W : M → ℂ} (hW : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ W)
    (hWc : ∀ x ∈ core β P.outer, W x = exp (2 * π / T * (P.time x * I)))
    (hWo : ∀ x ∈ P.outer.source, W (P.outer x) = E.winding x) {f : M → ℝ} (hf : Continuous f)
    (hfc : ∀ x ∈ interior (core β P.outer),
      f x = (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time x (R.vector (R.field x) x)))
    (hfo : ∀ x ∉ interior (core β P.outer), f x = 1) {γ : ℝ → M} (hγ : R.IsTrajectory γ) :
    ∃ θ : ℝ → ℝ, (∀ t, HasDerivAt θ (f (γ t)) t) ∧
      ∀ t, W (γ t) = ‖W (γ 0)‖ * exp (2 * π / T * (θ t * I)) := by
  refine exists_angle_of_hasDerivAt hT (hf.comp hγ.continuous) fun t => ?_
  by_cases hx : γ t ∈ interior (core β P.outer)
  · have h3 := hγ.hasDerivAt (P.contMDiff_time.mdifferentiableAt (by simp) (x := γ t))
    rw [← hfc _ hx] at h3
    have h4 := ((h3.ofReal_comp.mul_const I).const_mul (2 * π / T : ℂ)).cexp
    rw [← hWc _ (interior_subset hx)] at h4
    refine (h4.congr_deriv (mul_comm _ _)).congr_of_eventuallyEq ?_
    filter_upwards [hγ.continuous.continuousAt (isOpen_interior.mem_nhds hx)] with s hs using
      hWc _ (interior_subset hs)
  · refine (hγ.hasDerivAt (hW.mdifferentiableAt (by simp))).congr_deriv ?_
    rw [hfo _ hx]
    obtain ⟨x', hx', hxb, hxx⟩ := P.exists_of_notMem_interior_core hβ hx
    have h3 : W ∘ P.outer =ᶠ[𝓝 x'] E.winding :=
      Filter.eventually_of_mem (P.outer.open_source.mem_nhds hx') hWo
    have h4 := mfderiv_comp x' (hW.mdifferentiableAt (by simp))
      (P.isSmoothChart_outer.mdifferentiable.mdifferentiableAt hx')
    have h5 := R.vector_outer hx' fun h => hxb (image_mono (Set.prod_mono
      (closedBall_subset_ball (by norm_num)) (Icc_subset_Ioo (by norm_num) (by norm_num))) h)
    have h6 := E.mfderiv_winding x' (E.field x')
    have h7 : E.vector (E.field x' ⨯₃ E.field x') x' = 0 := by simp [ExactField.vector]
    rw [h7, map_zero, E.dotProduct_self, ← h3.mfderiv_eq, h4] at h6
    rw [← hxx, h5, hWo x' hx']
    have h8 (z w : ℂ) (h : 0 = I * z + 2 * π / T * (1 : ℝ) * w) :
        z = 2 * π / T * ((1 : ℝ) * I) * w := by
      linear_combination I * h + z * I_sq
    exact h8 _ _ h6

/-- Each trajectory without zeros has a time. -/
theorem exists_isTime [T2Space M] [CompactSpace M] [T2Space X] [CompactSpace X]
    (R : Realisation E P u thin) (hT : 6 < T) (hs : 0 < s) (hs1 : s < 1 / 8) (hu : 0 < u)
    (hβ : E.IsBox s β)
    (hC : ∀ x ∈ core β P.outer, ∀ v : EuclideanSpace ℝ (Fin 3),
      (∀ w, extDeriv (𝓡 3) P.form x ![v, w] = 0) →
        |P.form x fun _ => v| ≤ C * |(show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time x v)|)
    (huC : u * C < 1) {γ : ℝ → M} (hγ : R.IsTrajectory γ) (h0 : R.field (γ 0) ≠ 0) :
    ∃ θ, R.IsTime γ θ := by
  have hT0 : T ≠ 0 := by linarith
  have hβ' := hβ.cylinder_subset hs hs1
  obtain ⟨W, hW, hWc, hWo⟩ := P.exists_winding hs hs1 hβ
  obtain ⟨f, hf, hfc, hfo⟩ := R.exists_rate hβ'
  obtain ⟨θ, hθ, hθW⟩ := R.exists_angle hT0 hβ' hW hWc hWo hf hfc hfo hγ
  obtain ⟨G, ρ, k₀, hk₀, hG, hρ, hGT, hG0⟩ := exists_slowTime hT
  have hγ0 := hγ.field_ne_zero h0
  have hf0 (t : ℝ) : 0 < f (γ t) := by
    by_cases hxc : γ t ∈ interior (core β P.outer)
    · rw [hfc _ hxc]
      exact R.mfderiv_time_pos hu hxc
        (fun i h => hγ0 t (by rw [h, ← R.lower_zero, (R.isFlatZero_lower i).field_zero]))
        fun i h => hγ0 t (by rw [h, ← R.upper_zero, (R.isFlatZero_upper i).field_zero])
    · rw [hfo _ hxc]
      exact one_pos
  have hd0 (t : ℝ) : 0 < R.density (γ t) :=
    R.density_pos hu hC huC (fun i h => hγ0 t (by rw [h, (R.isFlatZero_lower i).field_zero]))
      fun i h => hγ0 t (by rw [h, (R.isFlatZero_upper i).field_zero])
  have hcore (t : ℝ) (ht : γ t ∈ core β P.outer) : ∃ k : ℤ, θ t = P.time (γ t) + k * T := by
    have h1 := hθW t
    rw [hWc _ ht] at h1
    have h2 (x : ℝ) : ‖exp (2 * π / T * (x * I))‖ = 1 := by
      have h3 : (2 * π / T * (x * I) : ℂ) = (2 * π / T * x : ℝ) * I := by
        push_cast
        ring
      rw [h3, Complex.norm_exp_ofReal_mul_I]
    have h3 := congrArg (‖·‖) h1
    simp only [norm_mul, h2, norm_norm, norm_real, mul_one] at h3
    rw [← h3, ofReal_one, one_mul] at h1
    exact exists_eq_add_mul hT0 h1.symm
  have hmono : StrictMono θ := strictMono_of_deriv_pos fun t => by
    rw [(hθ t).deriv]
    exact hf0 t
  have hdc : Continuous fun t => R.density (γ t) := R.continuous_density.comp hγ.continuous
  refine ⟨θ, hd0, hmono, hcore, fun U hU hU' h => ?_, fun t t' h => ?_, ?_, fun t t' ht h => ?_⟩
  · rcases U.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
    · exact ⟨0, fun t ht => ht.elim⟩
    have h1 (t : ℝ) (ht : t ∈ U) : HasDerivAt (fun t => θ t - P.time (γ t)) 0 t := by
      refine ((hθ t).sub (hγ.hasDerivAt
        (P.contMDiff_time.mdifferentiableAt (by simp)))).congr_deriv ?_
      rw [hfc _ (h t ht)]
      exact sub_self _
    obtain ⟨k, hk⟩ := hcore t₀ (interior_subset (h t₀ ht₀))
    refine ⟨k, fun t ht => ?_⟩
    have h2 : θ t - P.time (γ t) = θ t₀ - P.time (γ t₀) := hU.is_const_of_deriv_eq_zero hU'
      (fun t ht => (h1 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (h1 t ht).deriv) ht ht₀
    linarith
  · by_cases hW0 : W (γ t) = 0
    · have h2 : γ t ∉ core β P.outer := fun h => Complex.exp_ne_zero _ ((hWc _ h).symm.trans hW0)
      obtain ⟨x', hx', -, hxx⟩ := P.exists_of_notMem_interior_core hβ'
        fun h => h2 (interior_subset h)
      rw [← hxx, hWo x' hx'] at hW0
      obtain ⟨r, rfl⟩ := (E.winding_eq_zero_iff x').1 hW0
      exact .inl ⟨r, hxx.symm⟩
    · refine .inr (exists_eq_add_mul hT0 (mul_left_cancel₀ (left_ne_zero_of_mul (hθW t ▸ hW0))
        ((hθW t').symm.trans ((congrArg W h).trans (hθW t)))))
  · obtain ⟨B, hB⟩ := (isCompact_range R.continuous_density).bddAbove
    refine ⟨max B 2, fun t t' ht => ?_⟩
    rw [mul_sub]
    refine intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le ht
      (fun r _ => ((hθ r).const_mul _).continuousAt.continuousWithinAt)
      (fun r _ => ((hθ r).const_mul _).hasDerivWithinAt) hdc.integrableOn_Icc fun r _ => ?_
    by_cases hr : γ r ∈ interior (core β P.outer)
    · have h2 := (abs_le.1 (R.abs_density_sub_le hu hC hr)).2
      have h4 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time (γ r) (R.vector (R.field (γ r)) (γ r)) = f (γ r) :=
        (hfc _ hr).symm
      rw [h4, abs_of_pos (hf0 r)] at h2
      nlinarith [le_max_right B 2, mul_le_mul_of_nonneg_right huC.le (hf0 r).le, hf0 r]
    · rw [hfo _ hr, mul_one]
      exact (hB ⟨_, rfl⟩).trans (le_max_left _ _)
  · have hG' (r : ℝ) := (hG (θ r)).comp r (hθ r)
    have h1 : G (θ t') - G (θ t) ≤ ∫ r in t..t', R.density (γ r) := by
      refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht
        (fun r _ => (hG' r).continuousAt.continuousWithinAt) (fun r _ => (hG' r).hasDerivWithinAt)
        hdc.integrableOn_Icc fun r _ => ?_
      by_cases hx : γ r ∈ interior (core β P.outer)
      · obtain ⟨k, hk⟩ := hcore r (interior_subset hx)
        rw [hk, (hG0 _ (P.time_mem_Icc_of_mem_core R.isPositiveFrame hβ' (interior_subset hx))).2 k,
          zero_mul]
        exact (hd0 r).le
      · rw [hfo _ hx, mul_one]
        exact (hρ _).2.trans (R.half_le_density hx)
    have hGm : Monotone G := monotone_of_deriv_nonneg (fun x => (hG x).differentiableAt) fun x => by
      rw [(hG x).deriv]
      exact (hρ x).1
    refine hk₀.trans_le (le_trans ?_ h1)
    rcases h with h | ⟨k, h2, h3⟩
    · have h4 := hGm h
      have h5 := hGT (θ t) 1
      rw [Int.cast_one, one_mul, one_mul] at h5
      linarith
    · have h4 := (hGm h2).trans_eq (hGT 3 k)
      have h5 := (hGT 0 (k + 1)).symm.trans_le
        (hGm (show 0 + ((k + 1 : ℤ) : ℝ) * T ≤ θ t' by push_cast; linarith))
      rw [(hG0 3 (by norm_num)).1] at h4
      rw [(hG0 0 (by norm_num)).1] at h5
      push_cast at h5
      linarith

end Realisation

end SeibergWitten.HeegaardPlug
