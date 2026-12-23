/-
Limits of trajectories are unique up to gauge transformations and translations.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombSymmetry
import Canon.Lemmas.MonopoleFloer.Push.GaugeLimits
import Canon.Lemmas.MonopoleFloer.Push.Nearby
import Canon.Lemmas.MonopoleFloer.Signs.GaugeTransforms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearGauge

/-!
# Limits of trajectories are unique

The connections of two trajectories whose points are gauge equivalent at each time have the same
velocity, and the products of the spinors with their velocities vanish.  So one gauge transformation
moves one trajectory to the other.  Hence the limit of a sequence of trajectories is unique up to
gauge, also if the trajectories are translated: the translations are bounded, as a limit that moves
has points which are not gauge equivalent to the ends.

## Main results

* `MonopoleFloer.IsTrajectory.comp_add_const`: translates of trajectories.
* `FurtherProofs.MonopoleKnot.SliceDatum.mem_gaugeOrbit_of_forall`: trajectories with gauge
  equivalent points.
* `FurtherProofs.MonopoleKnot.SliceDatum.mem_orbit_of_tendsToPath`: limits are unique.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter MonopoleFloer
open SeibergWitten (spinorSMul direction direction_sq_add_sq_add_sq contMDiff_direction)

noncomputable section

namespace MonopoleFloer

/-- **Translates of trajectories** are trajectories. -/
theorem IsTrajectory.comp_add_const {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a b : CriticalClass he u q}
    {γ : ℝ → BlownUp Y} (h : IsTrajectory he u q a b γ) (s : ℝ) :
    IsTrajectory he u q a b fun t => γ (t + s) := by
  have hs : ContDiff ℝ ∞ fun t : ℝ => t + s := contDiff_id.add contDiff_const
  have key {l l' : Filter ℝ} (hl : Tendsto (fun t => t + s) l' l) {c : BlownUp Y}
      (h : TendsToPoint e l γ c) : TendsToPoint e l' (fun t => γ (t + s)) c :=
    ⟨fun w ε hε => hl.eventually (h.1 w ε hε), h.2.1.comp hl,
      fun w ε hε => hl.eventually (h.2.2 w ε hε)⟩
  refine ⟨⟨FurtherProofs.MonopoleKnot.isSmoothFamily_comp h.1.1 hs, h.1.2.comp hs⟩,
    fun t => h.2.1 _, fun t => ?_,
    h.2.2.2.1.imp fun c hc => ⟨hc.1, key (tendsto_atBot_add_const_right _ s tendsto_id) hc.2⟩,
    h.2.2.2.2.imp fun c hc => ⟨hc.1, key (tendsto_atTop_add_const_right _ s tendsto_id) hc.2⟩⟩
  refine Eq.trans (Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_)))
    (h.2.2.1 (t + s))
  · exact deriv_comp_add_const (fun r => (γ r).form y k) s t
  · exact deriv_comp_add_const (fun r => (γ r).radius) s t
  · exact deriv_comp_add_const (fun r => (γ r).spinor y) s t

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {a b a' b' : D.BlownUpClass} {γ δ : ℝ → BlownUp D.Slice}

/-- The products of the changes of two spinors under multiplication by one number. -/
private theorem inner_spinorSMul_sub {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) {z : ℂ}
    (hz : ‖z‖ = 1) (ψ φ : ℍ[ℝ]) :
    ⟪spinorSMul n z ψ - ψ, spinorSMul n z φ - φ⟫ = 2 * (1 - z.re) * ⟪ψ, φ⟫ := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_spinorSMul hn hz,
    spinorSMul_eq n z ψ, spinorSMul_eq n z φ, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    MonopoleFloer.inner_spinorSMul_I hn]
  ring

/-- Gauge transformations which do not move the connections are constant. -/
private theorem exists_eq_const {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice)
    (h : ∀ i y, ((g y)⁻¹ * frameDeriv D.frame i g y).im = 0) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ g = fun _ => z := by
  obtain ⟨y₀⟩ : Nonempty D.Slice := inferInstance
  refine ⟨g y₀, hg.2 y₀, funext fun y => eq_of_frameDeriv_eq_zero D.isLocalFrameOn
    (hg.1.mdifferentiable (by simp)) (fun i y => ?_) y y₀⟩
  rw [SeibergWitten.frameDeriv_eq_I_mul_im_mul hg.1 hg.2, ← inv_eq_conj hg, h]
  simp

/-- **Trajectories with gauge equivalent points** at each time are gauge equivalent. -/
theorem mem_gaugeOrbit_of_forall (hγ : IsTrajectory _ _ _ a b γ) (hδ : IsTrajectory _ _ _ a' b' δ)
    (h : ∀ t, AreGaugeEquivalent D.isLocalFrameOn D.field (γ t) (δ t)) :
    δ ∈ gaugeOrbit D.isLocalFrameOn D.field γ := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hq := D.isTame
  choose g hg hz using h
  have hκ := hγ.gauge hu hu0 hq (hg 0)
  refine ⟨g 0, hg 0, ?_⟩
  set κ : ℝ → BlownUp D.Slice := fun t => (γ t).gauge D.isLocalFrameOn D.field (g 0) with hκdef
  have h0 : δ 0 = κ 0 := hz 0
  let w (t : ℝ) (y : D.Slice) : ℂ := (g 0 y)⁻¹ * g t y
  have hw (t : ℝ) : w t ∈ gaugeGroup D.Slice :=
    mul_mem_gaugeGroup (inv_mem_gaugeGroup (hg 0)) (hg t)
  have hwδ (t : ℝ) : δ t = (κ t).gauge D.isLocalFrameOn D.field (w t) := by
    rw [hκdef, gauge_gauge_point hu0 (hw t) (hg 0), hz t]
    refine congrArg (fun g => (γ t).gauge D.isLocalFrameOn D.field g) (funext fun y => ?_)
    exact (mul_inv_cancel_left₀ (norm_ne_zero_iff.1 (by simp [(hg 0).2 y])) _).symm
  have hv (t : ℝ) : tangentTimeDeriv (coordinates δ) t =
      turnTangent D.isLocalFrameOn D.field (w t) (tangentTimeDeriv (coordinates κ) t) := by
    rw [hδ.2.2.1, hκ.2.2.1, hwδ t, blownGradient_gauge hu hu0 hq (hw t) (hκ.2.1 t).1]
    exact Prod.ext rfl (Prod.ext rfl (funext fun y => by simp [turnTangent, spinorSMul]))
  -- the connections are equal
  have hf (t : ℝ) (y : D.Slice) (i : Fin 3) : (δ t).form y i = (κ t).form y i := by
    have h1 {ζ : ℝ → BlownUp D.Slice} (hζ : IsSmoothTangentPath (coordinates ζ)) (t : ℝ) :
        HasDerivAt (fun t => (ζ t).form y i) ((tangentTimeDeriv (coordinates ζ) t).1 y i) t :=
      ((contDiff_pi.1 (contDiff_of_isSmoothFamily hζ.1 y).1 i).differentiable (by simp)
        t).hasDerivAt
    have h2 (t : ℝ) : HasDerivAt (fun t => (δ t).form y i - (κ t).form y i) 0 t :=
      ((h1 hδ.1 t).sub (h1 hκ.1 t)).congr_deriv (by rw [hv]; exact sub_self _)
    have h3 := is_const_of_deriv_eq_zero (fun t => (h2 t).differentiableAt) (fun t => (h2 t).deriv)
      t 0
    rw [h0, sub_self] at h3
    exact sub_eq_zero.1 h3
  choose c hc hwc using fun t => exists_eq_const (hw t) fun i y => by
    have h1 := hf t y i
    rw [hwδ t] at h1
    have h2 : (κ t).form y i - 2 * ((w t y)⁻¹ * frameDeriv D.frame i (w t) y).im =
      (κ t).form y i := h1
    linarith
  -- the distance of the spinors is constant
  let z (t : ℝ) : MonopoleFloer.Field D.Slice := (0, fun y => (δ t).spinor y - (κ t).spinor y)
  have hz : IsSmoothFamily z := ⟨contMDiff_const, hδ.1.1.2.sub hκ.1.1.2⟩
  have h1 (t : ℝ) : fieldInner D.frame (timeDeriv 1 z t) (z t) = 0 := by
    have h2 := (isTangent_tangentTimeDeriv D.isLocalFrameOn hκ.1 hκ.2.1 t).2
    have h3 (y : D.Slice) : ⟪(timeDeriv 1 z t).2 y, (z t).2 y⟫ = 2 * (1 - (c t).re) *
        ⟪(κ t).spinor y, (tangentTimeDeriv (coordinates κ) t).2.2 y⟫ := by
      have hn := direction_sq_add_sq_add_sq D.isLocalFrameOn D.field (hu0 y)
      have h4 : (timeDeriv 1 z t).2 y = (tangentTimeDeriv (coordinates δ) t).2.2 y -
          (tangentTimeDeriv (coordinates κ) t).2.2 y := by
        rw [timeDeriv_one]
        exact deriv_fun_sub ((contDiff_of_isSmoothFamily hδ.1.1 y).2.differentiable (by simp) t)
          ((contDiff_of_isSmoothFamily hκ.1.1 y).2.differentiable (by simp) t)
      have h5 : (z t).2 y = spinorSMul (direction D.isLocalFrameOn D.field y) (c t)
          ((κ t).spinor y) - (κ t).spinor y := by
        simp only [z]
        rw [hwδ t, hwc t]
        rfl
      rw [h4, h5, hv, hwc t]
      set V := (tangentTimeDeriv (coordinates κ) t).2.2 y
      show ⟪spinorSMul _ (c t) V - V, _⟫ = _
      rw [inner_spinorSMul_sub hn (hc t), real_inner_comm]
    simp only [fieldInner, h3]
    simp only [z, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, integral_const_mul, h2]
  have h2 (t : ℝ) : HasDerivAt (fun t => fieldInner D.frame (z t) (z t)) 0 t :=
    (hasDerivAt_fieldInner_path D.isLocalFrameOn hz hz t).congr_deriv (by
      rw [fieldInner_comm (z t), h1, add_zero])
  funext t
  have h3 := is_const_of_deriv_eq_zero (fun t => (h2 t).differentiableAt) (fun t => (h2 t).deriv)
    t 0
  have h4 : z 0 = 0 := Prod.ext rfl (funext fun y => by simp [z, h0])
  rw [h4, show fieldInner D.frame 0 0 = 0 by simp [fieldInner]] at h3
  have h5 := eq_zero_of_fieldInner_self D.isLocalFrameOn (isSmoothField_slice hz t) h3
  refine BlownUp.ext (funext fun y => funext fun i => hf t y i)
    ((congrArg BlownUp.radius (hwδ t)).trans rfl) (funext fun y => ?_)
  exact sub_eq_zero.1 (congrFun (congrArg Prod.snd h5) y)

/-- The point `c'` is within the distance `r` of a gauge transform of `c`, in the norm of `L²`. -/
private def IsOrbitNear (D : SliceDatum) (r : ℝ) (c c' : BlownUp D.Slice) : Prop :=
  ∃ g ∈ gaugeGroup D.Slice, MonopoleFloer.IsNear D.frame 0 r (c.gauge D.isLocalFrameOn D.field g) c'

/-- Gauge transformations keep the distances in `L²`. -/
private theorem isNear_gauge {r : ℝ} {c c' : BlownUp D.Slice}
    (h : MonopoleFloer.IsNear D.frame 0 r c c') {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) :
    MonopoleFloer.IsNear D.frame 0 r (c.gauge D.isLocalFrameOn D.field g)
      (c'.gauge D.isLocalFrameOn D.field g) := by
  refine ⟨?_, h.2⟩
  have h1 := gaugeField_add_smul (he := D.isLocalFrameOn) (u := D.field) (g := g)
    (c.form, c.spinor) (c'.form - c.form, c'.spinor - c.spinor) 1
  rw [one_smul, one_smul, Prod.mk_add_mk, add_sub_cancel, add_sub_cancel,
    ← sub_eq_iff_eq_add'] at h1
  refine (congrArg _ h1).trans_lt ?_
  rw [fieldNorm_zero_turnField D.field_ne_zero hg]
  exact h.1

/-- Points near a common point are near each other. -/
private theorem IsOrbitNear.trans {r s : ℝ} {c c' x : BlownUp D.Slice}
    (hc : IsConfiguration D.frame c) (hc' : IsConfiguration D.frame c')
    (hx : IsConfiguration D.frame x) (h : D.IsOrbitNear r c x) (h' : D.IsOrbitNear s c' x) :
    D.IsOrbitNear (r + s) c c' := by
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  obtain ⟨g, hg, h1⟩ := h
  obtain ⟨g', hg', h2⟩ := h'
  have h3 := isNear_gauge h1 (inv_mem_gaugeGroup hg')
  have h4 := isNear_gauge h2 (inv_mem_gaugeGroup hg')
  rw [gauge_gauge_point D.field_ne_zero (inv_mem_gaugeGroup hg') hg] at h3
  rw [gauge_inv_gauge D.field_ne_zero hg'] at h4
  have hk := mul_mem_gaugeGroup hg (inv_mem_gaugeGroup hg')
  refine ⟨_, hk, ?_, ?_⟩
  · have s1 := isSmoothField_gaugeField (he := D.isLocalFrameOn) hn (inv_mem_gaugeGroup hg') hx.1
    have s2 := isSmoothField_gaugeField (he := D.isLocalFrameOn) hn hk hc.1
    have h5 := fieldNorm_sub_le D.isLocalFrameOn hc'.1 s1 s2 0
    rw [fieldNorm_sub_comm D.isLocalFrameOn hc'.1 s1] at h5
    exact h5.trans_lt ((add_lt_add h4.1 h3.1).trans_eq (add_comm _ _))
  · refine ((abs_sub_le _ x.radius _).trans_eq (congrArg (· + _) (abs_sub_comm _ _))).trans_lt ?_
    exact (add_lt_add h4.2 h3.2).trans_eq (add_comm _ _)

/-- **Points whose orbits come as near as one likes** are gauge equivalent. -/
private theorem areGaugeEquivalent_of_isOrbitNear {c c' : BlownUp D.Slice}
    (hc : IsConfiguration D.frame c) (hc' : IsConfiguration D.frame c')
    (h : ∀ r > 0, D.IsOrbitNear r c c') : AreGaugeEquivalent D.isLocalFrameOn D.field c c' := by
  choose g hg h1 using fun n : ℕ => h _ (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have h2 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  obtain ⟨k, hk, h3⟩ := exists_gaugeField_eq_of_tendsto (he := D.isLocalFrameOn) D.contMDiff_field
    D.field_ne_zero hc'.1 hc.1 hg (k := 0) (squeeze_zero (fun n => Real.sqrt_nonneg _)
      (fun n => (fieldNorm_sub_comm D.isLocalFrameOn (isSmoothField_gaugeField hn (hg n) hc.1)
        hc'.1 0).trans_le (h1 n).1.le) h2)
  refine ⟨k, hk, BlownUp.ext (congrArg Prod.fst h3).symm ?_ (congrArg Prod.snd h3).symm⟩
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (ge_of_tendsto' h2 fun n => (h1 n).2.le)
    (abs_nonneg _)))

/-- Paths which converge come near each other at each time. -/
private theorem eventually_isOrbitNear {γ' : ℕ → ℝ → BlownUp D.Slice}
    (h : MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ' γ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ t, D.IsOrbitNear r (γ t) (γ' n t) := by
  obtain ⟨g, g', θ, θ', hg, hθ, hθ', h1⟩ := h
  have hexp {θ : ℝ → D.Slice → ℝ} (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × D.Slice => θ p.1 p.2) (t α : ℝ) :
      (fun y => Complex.exp ((θ t y + α) * Complex.I)) ∈ gaugeGroup D.Slice := by
    have h2 := exp_mem_gaugeGroup ((hθ.comp (contMDiff_const (c := t).prodMk contMDiff_id)).add
      (contMDiff_const (c := α))) 1
    simpa using h2
  filter_upwards [hθ', h1 0 r hr] with n ⟨hg', hθ'⟩ h2 t
  obtain ⟨α, h3⟩ := (h2 t).2
  have hB : (fun y => g' n y * Complex.exp (θ' n t y * Complex.I)) ∈ gaugeGroup D.Slice := by
    simpa using mul_mem_gaugeGroup hg' (hexp hθ'.contMDiff t 0)
  have hA := mul_mem_gaugeGroup hg (hexp hθ.contMDiff t α)
  have h4 := isNear_gauge h3 (inv_mem_gaugeGroup hB)
  rw [gauge_inv_gauge D.field_ne_zero hB, gauge_gauge_point D.field_ne_zero
    (inv_mem_gaugeGroup hB) hA] at h4
  exact ⟨_, mul_mem_gaugeGroup hA (inv_mem_gaugeGroup hB), h4⟩

/-- Paths which converge come near their limits. -/
private theorem eventually_isOrbitNear_of_tendsto {l : Filter ℝ} {c : BlownUp D.Slice}
    (h : Tendsto (fun t => fieldNorm D.frame 0 (((γ t).form, (γ t).spinor) - (c.form, c.spinor))) l
      (𝓝 0)) (h' : Tendsto (fun t => (γ t).radius) l (𝓝 c.radius)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ t in l, D.IsOrbitNear r c (γ t) := by
  filter_upwards [h.eventually_lt_const hr, Metric.tendsto_nhds.1 h' r hr] with t h2 h3
  refine ⟨fun _ => 1, const_mem_gaugeGroup norm_one, ?_⟩
  rw [BlownUp.gauge_one]
  exact ⟨h2, h3⟩

/-- Trajectories are continuous. -/
private theorem eventually_isOrbitNear_nhds (hγ : IsTrajectory _ _ _ a b γ) (t : ℝ) {r : ℝ}
    (hr : 0 < r) : ∀ᶠ s in 𝓝 t, D.IsOrbitNear r (γ t) (γ s) := by
  refine eventually_isOrbitNear_of_tendsto ?_ (hγ.1.2.continuous.tendsto t) hr
  have h1 := isSmoothFamily_const (P := ℝ) (hγ.2.1 t).1
  have h2 := (continuous_fieldNorm_family D.isLocalFrameOn (z := fun s =>
    ((γ s).form, (γ s).spinor) - ((γ t).form, (γ t).spinor)) ⟨hγ.1.1.1.sub h1.1, hγ.1.1.2.sub h1.2⟩
      0).tendsto t
  rwa [sub_self, fieldNorm_zero_field D.isLocalFrameOn] at h2

/-- **Limits of trajectories are unique** up to gauge transformations and translations. -/
theorem mem_orbit_of_tendsToPath (hγ : IsTrajectory _ _ _ a b γ) (hδ : IsTrajectory _ _ _ a' b' δ)
    {γ₁ γ₂ : ℕ → ℝ → BlownUp D.Slice} (h₀ : ∀ᶠ n in atTop, ∀ t, IsConfiguration D.frame (γ₁ n t))
    (h₁ : MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ₁ γ)
    (h₂ : MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ₂ δ) :
    ((∃ᶠ n in atTop, γ₂ n ∈ gaugeOrbit D.isLocalFrameOn D.field (γ₁ n)) →
      δ ∈ gaugeOrbit D.isLocalFrameOn D.field γ) ∧
    (¬ IsConstantModuloGauge D.isLocalFrameOn D.field δ →
      (∃ᶠ n in atTop, γ₂ n ∈ unparametrisedOrbit D.isLocalFrameOn D.field (γ₁ n)) →
        δ ∈ unparametrisedOrbit D.isLocalFrameOn D.field γ) := by
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  -- points of the limits at times whose distances converge
  have key {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {s : ℕ → ℝ} (hs : ∀ j, γ₂ (φ j) ∈
      gaugeOrbit D.isLocalFrameOn D.field fun t => γ₁ (φ j) (t + s j)) {t : ℝ} {c : BlownUp D.Slice}
      (hc : IsConfiguration D.frame c)
      (h : ∀ r > 0, ∃ᶠ j in atTop, D.IsOrbitNear r c (γ (t + s j))) :
      AreGaugeEquivalent D.isLocalFrameOn D.field c (δ t) := by
    refine areGaugeEquivalent_of_isOrbitNear hc (hδ.2.1 t) fun r hr => ?_
    have hr3 : 0 < r / 3 := by positivity
    obtain ⟨j, h3, h4, h5, h6⟩ := ((h _ hr3).and_eventually (hφ.eventually (h₀.and
      ((eventually_isOrbitNear h₁ hr3).and (eventually_isOrbitNear h₂ hr3))))).exists
    obtain ⟨k, hk, h7⟩ := hs j
    obtain ⟨g, hg, h8⟩ := h5 (t + s j)
    have h9 : γ₂ (φ j) t = (γ₁ (φ j) (t + s j)).gauge D.isLocalFrameOn D.field k := congrFun h7 t
    have h10 := isNear_gauge h8 hk
    rw [gauge_gauge_point D.field_ne_zero hk hg, ← h9] at h10
    have h11 : IsConfiguration D.frame (γ₂ (φ j) t) := h9 ▸ (h4 _).gauge hn hk D.field_ne_zero
    have h12 := IsOrbitNear.trans (hδ.2.1 t) (hγ.2.1 _) h11 (h6 t)
      ⟨_, mul_mem_gaugeGroup hg hk, h10⟩
    have h13 := IsOrbitNear.trans hc (hδ.2.1 t) (hγ.2.1 _) h3 h12
    rwa [show r / 3 + (r / 3 + r / 3) = r by ring] at h13
  refine ⟨fun h => ?_, fun hne h => ?_⟩
  · obtain ⟨φ, hφ, h3⟩ := extraction_of_frequently_atTop h
    refine mem_gaugeOrbit_of_forall hγ hδ fun t => key hφ.tendsto_atTop (s := fun _ => 0)
      (by simpa using h3) (hγ.2.1 t) fun r hr => .of_forall fun j => ?_
    rw [add_zero]
    exact (eventually_isOrbitNear_nhds hγ t hr).self_of_nhds
  · obtain ⟨φ, hφ, h3⟩ := extraction_of_frequently_atTop h
    choose s hs using h3
    obtain ⟨σ, ψ, hψ, h4⟩ := CompactSpace.tendsto_subseq fun j => (s j : EReal)
    have h5 {t : ℝ} {c : BlownUp D.Slice} := key (t := t) (c := c)
      (hφ.tendsto_atTop.comp hψ.tendsto_atTop) (fun j => hs (ψ j))
    have hS := equivalence_areGaugeEquivalent (he := D.isLocalFrameOn) D.field_ne_zero
    -- the times stay bounded, as the limit is not constant
    have h6 {l : Filter ℝ} {c : BlownUp D.Slice} (hc : IsConfiguration D.frame c)
        (h : TendsToPoint D.frame l γ c) (hl : ∀ t, Tendsto (fun j => t + s (ψ j)) atTop l) :
        False := by
      have h7 := (tendsToField_iff D.isLocalFrameOn (fun t => (hγ.2.1 t).1) hc.1).1 ⟨h.1, h.2.2⟩ 0
      have h8 (t : ℝ) := h5 (t := t) hc fun r hr =>
        ((hl t).eventually (eventually_isOrbitNear_of_tendsto h7 h.2.1 hr)).frequently
      exact hne fun t => hS.trans (hS.symm (h8 0)) (h8 t)
    induction σ using EReal.rec with
    | bot =>
      obtain ⟨c, hc, h7⟩ := hγ.2.2.2.1
      exact (h6 hc.1.1 h7 fun t => tendsto_atBot_add_const_left _ t
        (EReal.tendsto_coe_nhds_bot_iff.1 h4)).elim
    | top =>
      obtain ⟨c, hc, h7⟩ := hγ.2.2.2.2
      exact (h6 hc.1.1 h7 fun t => tendsto_atTop_add_const_left _ t
        (EReal.tendsto_coe_nhds_top_iff.1 h4)).elim
    | coe s₀ =>
      refine ⟨s₀, mem_gaugeOrbit_of_forall (hγ.comp_add_const s₀) hδ fun t => h5 (hγ.2.1 _)
        fun r hr => (((EReal.tendsto_coe.1 h4).const_add t).eventually
          (eventually_isOrbitNear_nhds hγ (t + s₀) hr)).frequently⟩

end FurtherProofs.MonopoleKnot.SliceDatum
