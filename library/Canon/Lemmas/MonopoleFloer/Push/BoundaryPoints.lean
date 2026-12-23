/-
The critical points of pushed functionals near a critical point on the boundary.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Gauge
import Canon.Lemmas.MonopoleFloer.Push.GlobalGauge
import Canon.Lemmas.MonopoleFloer.Push.Lifts
import Canon.Lemmas.MonopoleFloer.Push.Limits

/-!
# Pushed critical points near the boundary

Let critical points of pushed functionals tend to a point `(a, 0, φ)` on the boundary of the
blow-up, at distances comparable to the radii `δ` of the hills.  After gauge transformations the
pairs below are `(a, 0) + δ w`, where `w` is a rescaled zero of the gradient close to a multiple of
`φ`.  So there is exactly one such critical point up to gauge for each of these multiples that is
allowed by the profile of the hills.

## Main results

* `MonopoleFloer.IsPush.exists_isRescaledZero`: the critical points as rescaled zeros.
* `MonopoleFloer.exists_isLift`: they exist and are unique.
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
  {k : ℝ → ℝ} {C K : ℝ} {δ : ℕ → ℝ} {q' : ℕ → Field Y → Field Y}

/-- **Pushed critical points near the boundary** are rescaled zeros in a global gauge. -/
theorem IsPush.isRescaledZero (hk : IsHillProfile k C K) (hq' : IsPush e k q δ q') {n : ℕ}
    {c : BlownUp Y} (hc : IsCriticalPoint he u (q' n) c) (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    (hr : 0 < c.radius) (hr' : c.radius ≤ δ n)
    (h0 : fixingAdjoint he u φ ((δ n)⁻¹ • (c.blowDown - (a, 0))) = 0) :
    IsRescaledZero he u q φ k a (δ n) ((δ n)⁻¹ • (c.blowDown - (a, 0))) := by
  have hδ := hq'.pos n
  have h1 : ((δ n)⁻¹ • (c.blowDown - (a, 0))).2 = (δ n)⁻¹ • c.radius • c.spinor := by
    simp [BlownUp.blowDown]
  have h2 : ((δ n)⁻¹) ^ 2 * c.radius ^ 2 = c.radius ^ 2 / δ n ^ 2 := by field_simp
  have h3 : IsSmoothField c.blowDown :=
    ⟨hc.1.1.1, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.1.2⟩
  refine ⟨isSmoothField_smul (isSmoothField_sub h3 ⟨ha, contMDiff_const⟩) _, h0, ?_⟩
  rw [smul_inv_smul₀ hδ.ne', add_sub_cancel, hq'.gradient_blowDown_eq hk hc hr, h1,
    integral_norm_sq_smul, integral_norm_sq_smul, hc.1.2.2, mul_one, h2,
    min_eq_left ((div_le_one (pow_pos hδ 2)).2 (pow_le_pow_left₀ hc.1.2.1 hr' 2))]
  refine Prod.ext (by simp) ?_
  simp only [BlownUp.blowDown, Prod.smul_mk, Prod.mk_add_mk, Prod.snd_zero]
  module

/-- The gauge fixing of multiples of a one-form and a spinor. -/
theorem fixingAdjoint_smul_eq_zero {b : Y → Fin 3 → ℝ} (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (h : orbitAdjoint he u 0 (b, 0) = 0) {ψ : Y → ℍ[ℝ]}
    (h' : ∫ z, ⟪spinorSMul (direction he u z) Complex.I (φ z), ψ z⟫ ∂frameVolume e = 0) (r s : ℝ) :
    fixingAdjoint he u φ (r • b, s • ψ) = 0 := by
  funext y
  have h1 := congrFun h y
  have h2 (i : Fin 3) : frameDeriv e i (fun z => r * b z i) y =
      r * frameDeriv e i (fun z => b z i) y :=
    frameDeriv_clm_apply e i (r • ContinuousLinearMap.id ℝ ℝ)
      ((contMDiff_pi_space.1 hb i).mdifferentiableAt (by simp))
  rw [orbitAdjoint_zero] at h1
  simp only [fixingAdjoint, orbitAdjoint_zero, Pi.smul_apply, real_inner_smul_right, smul_eq_mul,
    integral_const_mul, h', h2, mul_left_comm _ r, ← mul_add, ← Finset.mul_sum, h1]
  simp

variable [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- **The rescaled pairs converge** to a multiple of the spinor of the critical point. -/
theorem IsPush.tendsto_rescaled (hx : IsMorseAt he u q (a, 0)) (hk : IsHillProfile k C K)
    (hq' : IsPush e k q δ q') {s : ℝ} (hs : 0 < s) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    {c : ℕ → BlownUp Y} (hc : ∀ n, IsCriticalPoint he u (q' n) (c n))
    (h : Tendsto (fun n => fieldNorm e 2 ((c n).form - a, (c n).spinor - φ)) atTop (𝓝 0))
    (h0 : ∀ n, orbitAdjoint he u 0 ((c n).form - a, 0) = 0)
    (hr : Tendsto (fun n => (c n).radius ^ 2 / δ n ^ 2) atTop (𝓝 s)) :
    Tendsto (fun n => fieldNorm e 2 ((δ n)⁻¹ • ((c n).blowDown - (a, 0)) - (0, √s • φ)))
      atTop (𝓝 0) := by
  have hφ' : IsSmoothField ((a, φ) : Field Y) := ⟨hx.smooth.1, hφ⟩
  have hp (n : ℕ) : IsSmoothField ((c n).form, (c n).spinor) := (hc n).1.1
  have h' : Tendsto (fun n => fieldNorm e 2 (((c n).form, (c n).spinor) - (a, φ))) atTop (𝓝 0) := h
  have hρ : Tendsto (fun n => (c n).radius / δ n) atTop (𝓝 √s) := hr.sqrt.congr fun n => by
    rw [← div_pow, Real.sqrt_sq (div_nonneg (hc n).1.2.1 (hq'.pos n).le)]
  have hr0 : Tendsto (fun n => (c n).radius) atTop (𝓝 0) := by
    have h1 := hρ.mul hq'.tendsto
    rw [mul_zero] at h1
    exact h1.congr fun n => div_mul_cancel₀ _ (hq'.pos n).ne'
  have hb (n : ℕ) : IsSmoothField ((c n).form - a, 0) :=
    ⟨(hp n).1.sub hx.smooth.1, contMDiff_const⟩
  have hd (n : ℕ) : IsSmoothField (((c n).form, (c n).spinor) - (a, φ)) :=
    isSmoothField_sub (hp n) hφ'
  -- the distance of the connection is small compared to the scale
  have h1 : Tendsto (fun n => (δ n)⁻¹ * fieldNorm e 2 ((c n).form - a, 0)) atTop (𝓝 0) := by
    refine (Asymptotics.isLittleO_one_iff ℝ).1 ((Asymptotics.isLittleO_iff.2 fun η hη =>
      ?_).trans_isBigO ((hρ.mul (h'.add_const (fieldNorm e 2 (a, φ)))).isBigO_one ℝ))
    obtain ⟨ε, hε, h1⟩ := exists_fieldNorm_fst_le hu hu0 hq hx le_rfl hη
    have h2 := h'.add (tendsto_fieldNorm_smul he hp hφ' h' hr0)
    simp only [zero_smul, sub_zero, add_zero] at h2
    filter_upwards [h2.eventually_le_const hε, hr.eventually_const_lt hs] with n hn hn'
    have hδ := hq'.pos n
    have hr1 := (hc n).1.2.1
    have hrp := isSmoothField_smul (hp n) (c n).radius
    have h3 := h1 ((c n).form - a, (c n).radius • (c n).spinor) ⟨(hb n).1, hrp.2⟩ (h0 n) (by
      rw [Prod.mk_add_mk, add_sub_cancel, zero_add]
      exact congrArg Prod.fst (hq'.gradient_blowDown_eq hk (hc n)
        (hr1.lt_of_ne' fun h => hn'.ne' (by simp [h]))))
      ((fieldNorm_mk_le he (hd n) hrp).trans hn)
    have h4 : fieldNorm e 2 (0, (c n).radius • (c n).spinor) ≤ (c n).radius *
        (fieldNorm e 2 (((c n).form, (c n).spinor) - (a, φ)) + fieldNorm e 2 (a, φ)) := by
      have h5 := fieldNorm_add_le he 2 (hd n) hφ'
      rw [sub_add_cancel] at h5
      refine (fieldNorm_snd_le he hrp).trans ?_
      rw [fieldNorm_smul he 2 (hp n), abs_of_nonneg hr1]
      exact mul_le_mul_of_nonneg_left h5 hr1
    have h5 (x : Field Y) : 0 ≤ fieldNorm e 2 x := Real.sqrt_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (inv_pos.2 hδ).le (h5 _)), Real.norm_of_nonneg (mul_nonneg
      (div_nonneg hr1 hδ.le) (add_nonneg (h5 _) (h5 _))), div_eq_inv_mul, mul_assoc, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 hη.le))
      (inv_pos.2 hδ).le
  have h2 := h1.add (tendsto_fieldNorm_smul he hp hφ' h' hρ)
  rw [add_zero] at h2
  refine squeeze_zero (fun n => Real.sqrt_nonneg _) (fun n => ?_) h2
  have h3 : (δ n)⁻¹ • ((c n).blowDown - (a, 0)) - (0, √s • φ) =
      (((δ n)⁻¹ • (((c n).form - a, 0) : Field Y)).1,
        (((c n).radius / δ n) • ((c n).form, (c n).spinor) - √s • (a, φ)).2) := by
    refine Prod.ext (by simp [BlownUp.blowDown]) ?_
    simp [BlownUp.blowDown, smul_smul, div_eq_inv_mul]
  rw [h3]
  refine (fieldNorm_mk_le he (isSmoothField_smul (hb n) _) (isSmoothField_sub (isSmoothField_smul
    (hp n) _) (isSmoothField_smul hφ' _))).trans_eq ?_
  rw [fieldNorm_smul he 2 (hb n), abs_inv, abs_of_pos (hq'.pos n)]

/-- **Pushed critical points near the boundary are rescaled zeros** after gauge transformations. -/
theorem IsPush.exists_isRescaledZero (hx : IsMorseAt he u q (a, 0)) (hk : IsHillProfile k C K)
    (hq' : IsPush e k q δ q') {s : ℝ} (hs : s ∈ Ioo 0 1)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (hφ1 : ∫ z, ‖φ z‖ ^ 2 ∂frameVolume e = 1)
    {c : ℕ → BlownUp Y} (hc : ∀ n, IsCriticalPoint he u (q' n) (c n))
    (h : Tendsto (fun n => fieldNorm e 2 ((c n).form - a, (c n).spinor - φ)) atTop (𝓝 0))
    (hr : Tendsto (fun n => (c n).radius ^ 2 / δ n ^ 2) atTop (𝓝 s)) :
    ∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧ ∃ w : ℕ → Field Y,
      (∀ n, gaugeField he u (g n) (c n).blowDown = (a, 0) + δ n • w n) ∧
      Tendsto (fun n => fieldNorm e 2 (w n - (0, √s • φ))) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, IsRescaledZero he u q φ k a (δ n) (w n) := by
  obtain ⟨g, hg, hg1, hg0⟩ := exists_gaugeField_fixed (he := he) hu hu0 (x := (a, φ))
    ⟨hx.smooth.1, hφ⟩ le_rfl (p := fun n => ((c n).form, (c n).spinor)) (fun n => (hc n).1.1) h
      (hφ1.symm ▸ one_pos)
  have hd (n : ℕ) : IsCriticalPoint he u (q' n) ((c n).gauge (e := e) he u (g n)) :=
    (CriticalClass.IsRepresentedBy.gauge hu hu0 (hq'.isTame hu hu0 hq hk n) (hg n)
      ⟨hc n, rfl⟩).1
  refine ⟨g, hg, fun n => (δ n)⁻¹ • (((c n).gauge (e := e) he u (g n)).blowDown - (a, 0)),
    fun n => ?_, hq'.tendsto_rescaled hu hu0 hq hx hk hs.1 hφ hd hg1 (fun n => (hg0 n).1) hr, ?_⟩
  · rw [smul_inv_smul₀ (hq'.pos n).ne', add_sub_cancel, blowDown_gauge]
  · filter_upwards [hr.eventually_const_lt hs.1, hr.eventually_lt_const hs.2] with n h1 h2
    have hδ := hq'.pos n
    have hr0 := (hc n).1.2.1
    rw [div_lt_one (pow_pos hδ 2)] at h2
    refine hq'.isRescaledZero hk (hd n) hx.smooth.1 (hr0.lt_of_ne' fun h => h1.ne' (by simp [h]))
      ((pow_le_pow_iff_left₀ hr0 hδ.le two_ne_zero).1 h2.le) ?_
    have h3 := fixingAdjoint_smul_eq_zero ((hd n).1.1.1.sub hx.smooth.1) (hg0 n).1 (hg0 n).2
      (δ n)⁻¹ ((δ n)⁻¹ * (c n).radius)
    rw [← h3]
    refine congrArg _ (Prod.ext rfl ?_)
    simp [BlownUp.blowDown, BlownUp.gauge, smul_smul]

/-- **Critical points near the boundary.**  If all critical points are non-degenerate and the
profile of the hills has minus the eigenvalue of a critical point on the boundary as the value at
`s`, there are non-degenerate critical points of the pushed functionals that tend to this point,
with radii about `√s δ n`, and they are unique up to gauge. -/
theorem exists_isLift (hc : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c)
    (hk : IsHillProfile k C K) (hq' : IsPush e k q δ q') {c₀ : BlownUp Y}
    (h₀ : IsCriticalPoint he u q c₀) (hr : c₀.radius = 0) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (hs' : s ≠ 1 / 2) (hks : k s = -rate he u q c₀) :
    ∃ c, IsLift he u q' δ s c c₀ ∧ (∀ᶠ n in atTop, IsNondegenerate he u (q' n) (c n)) ∧
      ∀ c', IsLift he u q' δ s c' c₀ →
        ∀ᶠ n in atTop, AreGaugeEquivalent (e := e) he u (c n) (c' n) := by
  obtain ⟨a, r, φ⟩ := c₀
  obtain rfl : r = 0 := hr
  have hks' : deriv k s ≠ 0 := hs'.lt_or_gt.elim (fun h => (hk.deriv_pos s h).ne')
    fun h => (hk.deriv_neg s ⟨h, hs.2⟩).ne
  have hx : IsMorseAt he u q (a, 0) := (isMorse_of_isNondegenerate hu hu0 hq hc).isMorseAt (a, 0)
    trivial ⟨⟨h₀.1.1.1, contMDiff_const⟩, h₀.gradient_reducible hu hu0 hq⟩
  obtain ⟨y, hy, hy0, hy1, ε, hε, hy2⟩ :=
    exists_isRescaledZero hu hu0 hq (hc _ h₀) hk.contDiff hs.1 hks hks'
  obtain ⟨h1, h2⟩ := isLift_blowUp_add_smul hu hu0 hq hk hq' hs.1 h₀.1 hy hy0 hy1
  refine ⟨_, h1, h2, fun c' h' => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 h'.eventually_isCriticalPoint
  have hM := tendsto_add_atTop_nat N
  have hq'' : IsPush e k q (fun n => δ (n + N)) fun n => q' (n + N) :=
    ⟨fun n => hq'.pos _, hq'.tendsto.comp hM, fun n => hq'.eq_add _⟩
  obtain ⟨g, hg, w, hw, hw0, hw1⟩ := hq''.exists_isRescaledZero hu hu0 hq hx hk hs h₀.1.1.2 h₀.1.2.2
    (c := fun n => c' (n + N)) (fun n => hN _ (Nat.le_add_left _ _))
    ((h'.tendsToPair.tendsto_fieldNorm 2).comp hM) (h'.tendsto_div.comp hM)
  rw [← map_add_atTop_eq_nat N, eventually_map]
  filter_upwards [hw1, hw0.eventually_lt_const hε, hq''.tendsto.eventually_lt_const hε,
    hM.eventually h1.eventually_isCriticalPoint, (h1.tendsto_div.comp hM).eventually_const_lt hs.1,
    (h'.tendsto_div.comp hM).eventually_const_lt hs.1] with n hn1 hn2 hn3 hn4 hn5 hn6
  have hδ := hq''.pos n
  have hr0 {c : BlownUp Y} (h : 0 < c.radius ^ 2 / δ (n + N) ^ 2) : c.radius ≠ 0 := fun h0 => by
    simp [h0] at h
  have h3 := hw n
  rw [hy2 _ hδ.ne' (by rwa [abs_of_pos hδ]) _ hn1 hn2] at h3
  refine (areGaugeEquivalent_iff hu0 hn4.1 (hr0 hn5) (hN _ (Nat.le_add_left _ _)).1 (hr0 hn6)).2
    ⟨_, inv_mem_gaugeGroup (hg n), ?_⟩
  rw [blowDown_blowUp he (isSmoothField_add_smul hx.smooth (hy _) _) fun h4 => hr0 hn5 (by
    simp [blowUp, h4]), ← h3, gaugeField_inv_gaugeField hu0 (hg n)]

end MonopoleFloer
