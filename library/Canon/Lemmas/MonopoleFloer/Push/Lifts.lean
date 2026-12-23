/-
Critical points of pushed functionals near a critical point on the boundary.
-/
import Canon.Lemmas.MonopoleFloer.Push.NearReducible
import Canon.Lemmas.MonopoleFloer.Push.RadialTame
import Canon.Lemmas.MonopoleFloer.Push.RescaledZeros

/-!
# Critical points near the boundary

Rescaled zeros of the gradient near a critical point on the boundary of the blow-up give critical
points of the pushed functionals.  They tend to the point on the boundary, and they are
non-degenerate if the rescaled zeros are regular.

## Main results

* `MonopoleFloer.gradient_add_radialTerm`: the gradient on the scale of a hill.
* `MonopoleFloer.hasGaugeKernel_of_fixed`: regularity in a global gauge.
* `MonopoleFloer.isLift_blowUp_add_smul`: the critical points.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ} {φ : Y → ℍ[ℝ]}
  {k κ : ℝ → ℝ} {C t : ℝ} {y : Field Y}

/-- The norm of a multiple of a spinor. -/
theorem integral_norm_sq_smul (t : ℝ) (φ : Y → ℍ[ℝ]) :
    ∫ z, ‖(t • φ) z‖ ^ 2 ∂frameVolume e = t ^ 2 * ∫ z, ‖φ z‖ ^ 2 ∂frameVolume e := by
  simp [norm_smul, mul_pow, integral_const_mul]

/-- On the scale of a hill its gradient is that of the profile. -/
theorem gradient_add_radialTerm (ht : t ≠ 0) :
    gradient he u (q + radialTerm e fun x => k (x / t ^ 2)) ((a, 0) + t • y) =
      t • (t⁻¹ • gradient he u q ((a, 0) + t • y) +
        (0, k (∫ z, ‖y.2 z‖ ^ 2 ∂frameVolume e) • y.2)) := by
  have h1 : ((a, 0) + t • y).2 = t • y.2 := zero_add _
  rw [gradient_eq_add _ _ (q + _), Pi.add_apply, ← add_assoc, ← gradient_eq_add, smul_add,
    smul_inv_smul₀ ht, radialTerm, h1, integral_norm_sq_smul,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 ht), smul_comm]
  exact congrArg _ (Prod.ext (smul_zero t).symm rfl)

/-- The derivative of a radial term. -/
theorem fieldDerivative_radialTerm_one [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hκ : ContDiff ℝ ∞ κ)
    {x h : Field Y} (hx : IsSmoothField x) (hh : IsSmoothField h) :
    fieldDerivative (radialTerm e κ) ![h] x = (0, radialDerivative e κ x.2 h.2) := by
  have h1 : HasDerivAt (fun s : ℝ => ∫ z, ‖(x + s • h).2 z‖ ^ 2 ∂frameVolume e)
      (2 * ∫ z, ⟪x.2 z, h.2 z⟫ ∂frameVolume e) 0 := by
    have h2 := (isGradientOf_spinorPart he x h hx hh).const_mul 2
    simpa [fieldInner, spinorPart, ← mul_assoc] using h2
  have h2 : HasDerivAt (fun s : ℝ => κ (∫ z, ‖(x + s • h).2 z‖ ^ 2 ∂frameVolume e)) _ 0 :=
    HasDerivAt.comp (h₂ := κ) 0 (hκ.differentiable (by simp) _).hasDerivAt h1
  refine Prod.ext (funext fun y => by simp [fieldDerivative, radialTerm]) (funext fun y => ?_)
  have h3 : HasDerivAt (fun s : ℝ => (x + s • h).2 y) (h.2 y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (h.2 y)).const_add (x.2 y)
  refine (h2.smul h3).deriv.trans ?_
  simp [radialDerivative]

/-- A radial term adds its derivative to that of the gradient. -/
theorem fieldDerivative_gradient_add_radialTerm [CompactSpace Y]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hq : IsSmoothMap q)
    (hκ : ContDiff ℝ ∞ κ) {x h : Field Y} (hx : IsSmoothField x) (hh : IsSmoothField h) :
    fieldDerivative (gradient he u (q + radialTerm e κ)) ![h] x =
      fieldDerivative (gradient he u q) ![h] x + (0, radialDerivative e κ x.2 h.2) := by
  have h1 : gradient he u (q + radialTerm e κ) = fun z => gradient he u q z + radialTerm e κ z :=
    funext fun z => by
      rw [gradient_eq_add _ _ (q + _), Pi.add_apply, ← add_assoc, ← gradient_eq_add]
  rw [h1, fieldDerivative_fun_add (isSmoothMap_gradient hn hq) (isSmoothMap_radialTerm he hκ) hx hh,
    fieldDerivative_radialTerm_one he hκ hx hh]

/-- On the scale of a hill the derivative of its gradient is that of the profile. -/
theorem fieldDerivative_gradient_add_hill [CompactSpace Y]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hq : IsSmoothMap q)
    (hk : ContDiff ℝ ∞ k) (ht : t ≠ 0) (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    (hy : IsSmoothField y) {h : Field Y} (hh : IsSmoothField h) :
    fieldDerivative (gradient he u (q + radialTerm e fun x => k (x / t ^ 2))) ![h]
        ((a, 0) + t • y) =
      fieldDerivative (gradient he u q) ![h] ((a, 0) + t • y) +
        (0, radialDerivative e k y.2 h.2) := by
  have hκ : ContDiff ℝ ∞ fun x => k (x / t ^ 2) := hk.comp (contDiff_id.div_const _)
  rw [fieldDerivative_gradient_add_radialTerm hn hq hκ
    (isSmoothField_add_smul ⟨ha, contMDiff_const⟩ hy t) hh]
  set N := ∫ z, ‖y.2 z‖ ^ 2 ∂frameVolume e with hN
  have ht2 := pow_ne_zero 2 ht
  have h2 : ((a, 0) + t • y).2 = t • y.2 := zero_add _
  have h3 : deriv (fun x => k (x / t ^ 2)) (t ^ 2 * N) = deriv k N / t ^ 2 := by
    rw [← mul_one_div]
    exact (HasDerivAt.comp (h₂ := k) (t ^ 2 * N)
      (by simpa [ht2] using (hk.differentiable (by simp) N).hasDerivAt)
      ((hasDerivAt_id _).div_const _)).deriv
  suffices radialDerivative e (fun x => k (x / t ^ 2)) ((a, 0) + t • y).2 h.2 =
    radialDerivative e k y.2 h.2 by rw [this]
  rw [radialDerivative, radialDerivative, h2, integral_norm_sq_smul, ← hN, h3,
    mul_div_cancel_left₀ _ ht2]
  simp only [Pi.smul_apply, real_inner_smul_left, integral_const_mul, smul_smul]
  congr 2
  field_simp

/-- The point over a rescaled pair. -/
theorem blowUp_add_smul (ht : 0 < t) (y : Field Y) : blowUp e ((a, 0) + t • y) =
    ⟨a + t • y.1, t * √(∫ z, ‖y.2 z‖ ^ 2 ∂frameVolume e),
      (√(∫ z, ‖y.2 z‖ ^ 2 ∂frameVolume e))⁻¹ • y.2⟩ := by
  have h1 : ((a, 0) + t • y).2 = t • y.2 := zero_add _
  have h2 : √(∫ z, ‖((a, 0) + t • y).2 z‖ ^ 2 ∂frameVolume e) =
      t * √(∫ z, ‖y.2 z‖ ^ 2 ∂frameVolume e) := by
    rw [h1, integral_norm_sq_smul, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  rw [blowUp, h2, h1, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]
  rfl

/-- **Points over rescaled pairs** tend to the boundary. -/
theorem tendsToPair_blowUp_add_smul [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {δ : ℕ → ℝ} {s : ℝ}
    {y : ℕ → Field Y} (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0)) (hs : 0 < s)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (hφ1 : ∫ z, ‖φ z‖ ^ 2 ∂frameVolume e = 1)
    (hy : ∀ n, IsSmoothField (y n))
    (h : ∀ m, Tendsto (fun n => fieldNorm e m (y n - (0, √s • φ))) atTop (𝓝 0)) :
    TendsToPair e (fun n => blowUp e ((a, 0) + δ n • y n)) ⟨a, 0, φ⟩ ∧ Tendsto (fun n =>
      (blowUp e ((a, 0) + δ n • y n)).radius ^ 2 / δ n ^ 2) atTop (𝓝 s) := by
  have hφs : IsSmoothField ((0, √s • φ) : Field Y) :=
    ⟨contMDiff_const, (√s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hφ⟩
  have hs' := (Real.sqrt_pos.2 hs).ne'
  have h1 := tendsto_integral_norm_sq he hy hφs (h 0)
  rw [integral_norm_sq_smul, hφ1, mul_one, Real.sq_sqrt hs.le] at h1
  simp only [blowUp_add_smul (hδ _)]
  refine ⟨⟨fun m => ?_, by simpa using hδ0.mul h1.sqrt⟩, h1.congr fun n => ?_⟩
  · have h2 := (tendsto_fieldNorm_smul he hy hφs (h m) hδ0).add
      (tendsto_fieldNorm_smul he hy hφs (h m) (h1.sqrt.inv₀ hs'))
    rw [add_zero] at h2
    refine squeeze_zero (fun n => Real.sqrt_nonneg _) (fun n => ?_) h2
    have h3 (r r' : ℝ) := isSmoothField_sub (isSmoothField_smul (hy n) r)
      (isSmoothField_smul hφs r')
    have h4 : a + δ n • (y n).1 - a = (δ n • y n - (0 : ℝ) • (0, √s • φ)).1 := by simp
    have h5 (r : ℝ) : r • (y n).2 - φ = (r • y n - (√s)⁻¹ • (0, √s • φ)).2 := by
      simp [smul_smul, inv_mul_cancel₀ hs']
    beta_reduce
    rw [BlownUp.form_mk, BlownUp.form_mk, BlownUp.spinor_mk, BlownUp.spinor_mk, h4, h5]
    exact fieldNorm_mk_le he (h3 _ _) (h3 _ _)
  · rw [BlownUp.radius_mk, mul_pow, mul_div_cancel_left₀ _ (pow_pos (hδ n) 2).ne',
      Real.sq_sqrt (integral_nonneg fun z => sq_nonneg _)]

variable [CompactSpace Y] [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- The pushed perturbations are tame. -/
theorem IsPush.isTame {K : ℝ} {δ : ℕ → ℝ} {q' : ℕ → Field Y → Field Y} (hk : IsHillProfile k C K)
    (hq' : IsPush e k q δ q') (n : ℕ) : IsTame he u (q' n) := by
  rw [hq'.eq_add]
  exact isTame_add hu hu0 hq (isTame_radialTerm hu hu0 (hk.contDiff.comp (contDiff_id.div_const _))
    fun x hx => hk.eq_zero _ ((one_le_div (pow_pos (hq'.pos n) 2)).2 hx))

/-- If the derivative of the gradient at a monopole is injective in a global gauge, its kernel is
tangent to the gauge orbit. -/
theorem hasGaugeKernel_of_fixed (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) {x : Field Y}
    (hx : IsMonopole he u q x) (h0 : ∫ z, ⟪φ z, x.2 z⟫ ∂frameVolume e ≠ 0)
    (h : ∀ h, IsSmoothField h → fixingAdjoint he u φ h = 0 →
      fieldDerivative (gradient he u q) ![h] x = 0 → h = 0) : HasGaugeKernel he u q x := by
  intro v hv hv0
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨f, hf, hfix⟩ := exists_fixingAdjoint_sub hu hu0 hφ hx.smooth h0 hv
  have hS := isSmoothField_orbitDirection hf hn hx.smooth
  have h1 := (isSmoothMap_gradient hn hq.smooth).fieldDerivative_add hx.smooth
    (isSmoothField_sub hv hS) hS
  rw [sub_add_cancel, hv0, hx.fieldDerivative_orbitDirection hu hu0 hq hf, add_zero] at h1
  exact ⟨f, hf, sub_eq_zero.1 (h _ (isSmoothField_sub hv hS) hfix h1.symm)⟩

/-- **Rescaled zeros give critical points** of the pushed functionals. -/
theorem isLift_blowUp_add_smul {K s : ℝ} {δ : ℕ → ℝ} {q' : ℕ → Field Y → Field Y}
    (hk : IsHillProfile k C K) (hq' : IsPush e k q δ q') (hs : 0 < s)
    (hc : IsConfiguration e ⟨a, 0, φ⟩) {y : ℝ → Field Y} (hy : ∀ t, IsSmoothField (y t))
    (h : ∀ m, Tendsto (fun t => fieldNorm e m (y t - (0, √s • φ))) (𝓝 0) (𝓝 0))
    (h0 : ∀ᶠ t in 𝓝[≠] 0, IsRescaledZero he u q φ k a t (y t) ∧ ∀ h, IsSmoothField h →
      fixingAdjoint he u φ h = 0 → fieldDerivative (gradient he u q) ![h] ((a, 0) + t • y t) +
        (0, radialDerivative e k (y t).2 h.2) = 0 → h = 0) :
    IsLift he u q' δ s (fun n => blowUp e ((a, 0) + δ n • y (δ n))) ⟨a, 0, φ⟩ ∧
      ∀ᶠ n in atTop, IsNondegenerate he u (q' n) (blowUp e ((a, 0) + δ n • y (δ n))) := by
  have hn := contMDiff_direction he u hu hu0
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := hc.1.2
  have hφ1 : ∫ z, ‖φ z‖ ^ 2 ∂frameVolume e = 1 := hc.2.2
  have ha : IsSmoothField ((a, 0) : Field Y) := ⟨hc.1.1, contMDiff_const⟩
  have hφs : IsSmoothField ((0, √s • φ) : Field Y) :=
    ⟨contMDiff_const, (√s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hφ⟩
  have hδ : Tendsto δ atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨hq'.tendsto, .of_forall fun n => (hq'.pos n).ne'⟩
  have h1 := tendsto_integral_norm_sq he hy hφs (h 0)
  rw [integral_norm_sq_smul, hφ1, mul_one, Real.sq_sqrt hs.le] at h1
  have h2 := tendsto_integral_inner he hy hφs (h 0) hφ
  have h3 : ∫ z, ⟪φ z, (√s • φ) z⟫ ∂frameVolume e ≠ 0 := by
    simp [real_inner_smul_right, integral_const_mul, hφ1, (Real.sqrt_pos.2 hs).ne']
  have key : ∀ᶠ n in atTop, IsCriticalPoint he u (q' n) (blowUp e ((a, 0) + δ n • y (δ n))) ∧
      IsNondegenerate he u (q' n) (blowUp e ((a, 0) + δ n • y (δ n))) := by
    filter_upwards [hδ.eventually h0, hq'.tendsto.eventually (h1.eventually_const_lt hs),
      hq'.tendsto.eventually (h2.eventually_ne h3)] with n ⟨hz, hz'⟩ hN hp
    have hR := hq'.isTame hu hu0 hq hk n
    have ht := (hq'.pos n).ne'
    rw [hq'.eq_add] at hR ⊢
    set t := δ n
    set x := (a, 0) + t • y t with hx
    have hx2 : x.2 = t • (y t).2 := zero_add _
    have hxm : IsMonopole he u (q + radialTerm e fun x => k (x / t ^ 2)) x := by
      refine ⟨⟨isSmoothField_add_smul ha (hy t) t, ?_⟩, ?_⟩
      · rw [gradient_add_radialTerm ht, hz.equation, smul_zero]
      · rw [hx2]
        refine smul_ne_zero ht fun h => ?_
        simp [h] at hN
    refine ⟨hxm.isCriticalPoint, isNondegenerate_of_hasGaugeKernel hu hu0 hR hxm.isCriticalPoint
      (isConfiguration_blowUp he hxm.smooth hxm.spinor_ne_zero).2.ne' ?_⟩
    rw [blowDown_blowUp he hxm.smooth hxm.spinor_ne_zero]
    refine hasGaugeKernel_of_fixed hu hu0 hR hφ hxm ?_ fun v hv hv0 hv1 => hz' v hv hv0 ?_
    · rw [hx2]
      simpa [real_inner_smul_right, integral_const_mul, ht] using hp
    · rwa [hx, fieldDerivative_gradient_add_hill hn hq.smooth hk.contDiff ht ha.1 (hy t)
        hv] at hv1
  have h4 := tendsToPair_blowUp_add_smul (a := a) he hq'.pos hq'.tendsto hs hφ hφ1
    (fun n => hy (δ n)) fun m => (h m).comp hq'.tendsto
  exact ⟨⟨key.mono fun n hn => hn.1, h4.1, h4.2⟩, key.mono fun n hn => hn.2⟩

end MonopoleFloer
