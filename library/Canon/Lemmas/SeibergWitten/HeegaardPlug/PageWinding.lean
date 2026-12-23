/-
Components of spinors turn once about the page of their zeros.
-/
import Canon.Lemmas.EmbeddedContact.Ends.CircleWinding
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LimitOrders
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaneLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SpinorComponents
import Canon.Lemmas.SeibergWitten.LargeField.NearbySections
import Canon.Lemmas.SeibergWitten.MovingPath.LargeSequence

/-!
# Components of spinors near a page

We consider solutions for larger and larger multiples of a field, whose zeros tend to one page
outside the plug. Along small circles about this page each component of their spinors turns once, if
it does not vanish on the line bundle of the vacuum.

## Main result

* `SeibergWitten.HeegaardPlug.IsFieldSequence.eventually_hasWinding`
-/

open Complex EmbeddedContact EmbeddedContact.Ends Filter Manifold MeasureTheory Metric Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.MovingPath
open SeibergWitten.SpinorFlow
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A function with simple zeros turns once along small circles across its zeros. -/
private theorem eventually_hasWinding_disc {f : ℂ × ℂ → ℂ} {q : ℂ × ℂ} (hf : AnalyticAt ℂ f q)
    (h0 : ∀ᶠ w in 𝓝 q.1, f (w, q.2) = 0) (h1 : analyticOrderAt (fun z => f (q.1, z)) q.2 = 1)
    {D : ℂ → ℂ × ℂ} (hD : ContDiff ℝ 1 D) (hD0 : D 0 = q)
    (hD2 : (fun ζ => (D ζ).2) =ᶠ[𝓝 0] fun ζ => q.2 + ζ) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, HasWinding (fun t => f (D (ρ * exp (2 * Real.pi * t * I)))) 1 1 := by
  set L := fderiv ℂ f q
  have hL : HasFDerivAt f L q := hf.differentiableAt.hasFDerivAt
  -- the derivative along the zeros
  have h2 (v : ℂ) : L (v, 0) = 0 := by
    have h3 : HasFDerivAt (fun w => f (w, q.2)) (L.comp (.inl ℂ ℂ ℂ)) q.1 :=
      HasFDerivAt.comp (f := fun w => (w, q.2)) q.1 hL (hasFDerivAt_prodMk_left _ _)
    have h4 := h3.unique ((hasFDerivAt_const (0 : ℂ) q.1).congr_of_eventuallyEq h0)
    exact congrArg (fun L => L v) h4
  have h3 (v : ℂ × ℂ) : L v = v.2 * L (0, 1) := by
    rw [show v = (v.1, 0) + v.2 • (0, 1) by ext <;> simp, map_add, map_smul, h2]
    simp
  have h4 : L (0, 1) ≠ 0 := by
    have h5 : HasFDerivAt (fun z => f (q.1, z)) (L.comp (.inr ℂ ℂ ℂ)) q.2 :=
      HasFDerivAt.comp (f := fun z => (q.1, z)) q.2 hL (hasFDerivAt_prodMk_right _ _)
    have h6 : AnalyticAt ℂ (fun z => f (q.1, z)) q.2 :=
      AnalyticAt.comp (f := fun z => (q.1, z)) hf (by fun_prop)
    obtain ⟨g, hg, hg0, h7⟩ := (h6.analyticOrderAt_eq_natCast (n := 1)).1 (by exact_mod_cast h1)
    have h8 := (((hasDerivAt_id q.2).sub_const q.2).mul hg.differentiableAt.hasDerivAt
      ).congr_of_eventuallyEq (f₁ := fun z => f (q.1, z)) (h7.mono fun z hz => by simpa using hz)
    have h9 := h5.hasDerivAt.unique h8
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, id, sub_self,
      zero_mul, add_zero, one_mul] at h9
    rwa [h9]
  -- the function along the disc
  have h5 : HasFDerivAt (fun ζ => f (D ζ)) (L (0, 1) • ContinuousLinearMap.id ℝ ℂ) 0 := by
    have h6 : HasFDerivAt D (fderiv ℝ D 0) 0 := (hD.differentiable (by simp) 0).hasFDerivAt
    have h7 := HasFDerivAt.comp (𝕜 := ℝ) 0 (hD0 ▸ hL.restrictScalars ℝ) h6
    refine h7.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    have h8 := (h6.snd.unique (((hasFDerivAt_id (0 : ℂ)).const_add q.2).congr_of_eventuallyEq hD2))
    have h9 : (fderiv ℝ D 0 v).2 = v := congrArg (fun L => L v) h8
    change L (fderiv ℝ D 0 v) = L (0, 1) * v
    rw [h3, h9, mul_comm]
  have h6 : ∀ᶠ ζ in 𝓝 (0 : ℂ), ‖f (D ζ) - L (0, 1) * ζ‖ ≤ ‖L (0, 1)‖ / 2 * ‖ζ‖ := by
    have h7 := (hasFDerivAt_iff_isLittleO_nhds_zero.1 h5).def (c := ‖L (0, 1)‖ / 2)
      (by have := norm_pos_iff.2 h4; positivity)
    have h8 : f (D 0) = 0 := by
      rw [hD0]
      exact h0.self_of_nhds
    filter_upwards [h7] with ζ hζ
    simpa [h8] using hζ
  have h7 : ∀ᶠ ζ in 𝓝 (0 : ℂ), ContinuousAt (fun ζ => f (D ζ)) ζ := by
    have h8 := hD.continuous.continuousAt.eventually (hD0 ▸ hf.eventually_continuousAt)
    exact h8.mono fun ζ hζ => ContinuousAt.comp (f := D) hζ hD.continuous.continuousAt
  obtain ⟨s, hs, h8⟩ := eventually_nhds_iff_ball.1 (h6.and h7)
  filter_upwards [Ioo_mem_nhdsGT hs] with ρ hρ
  have hc (t : ℝ) : ‖(ρ : ℂ) * exp (2 * Real.pi * t * I)‖ = ρ := by
    have h9 : ‖exp (2 * Real.pi * t * I)‖ = 1 := by
      exact_mod_cast norm_exp_ofReal_mul_I (2 * Real.pi * t)
    rw [norm_mul, h9, mul_one, norm_real, Real.norm_of_nonneg hρ.1.le]
  have hb (t : ℝ) : (ρ : ℂ) * exp (2 * Real.pi * t * I) ∈ ball (0 : ℂ) s := by
    rw [mem_ball_zero_iff, hc]
    exact hρ.2
  have hw : HasWinding (fun t => L (0, 1) * (ρ * exp (2 * Real.pi * t * I))) 1 1 :=
    HasWinding.const_mul ⟨fun t => norm_ne_zero_iff.1 ((hc t).trans_ne hρ.1.ne'), id, continuous_id,
      fun t => by rw [hc]; rfl, by simp⟩ h4
  have he : exp (2 * Real.pi * (1 : ℝ) * I) = exp (2 * Real.pi * (0 : ℝ) * I) := by simp
  refine hw.of_norm_sub_lt (r := 1) (by fun_prop) (by simp only [he]) (continuous_iff_continuousAt.2
    fun t => ContinuousAt.comp (f := fun t : ℝ => (ρ : ℂ) * exp (2 * Real.pi * t * I))
      (h8 _ (hb t)).2 (by fun_prop)) (by simp only [he]) fun t => ?_
  rw [ofReal_one, one_mul, one_mul]
  refine (h8 _ (hb t)).1.trans_lt ?_
  rw [hc, norm_mul, hc]
  have := norm_pos_iff.2 h4
  nlinarith [hρ.1, mul_pos this hρ.1]

/-- If the parts `β` of a closed curve of spinors are small, then its product with a fixed spinor
turns as often as that of the parts `α`. -/
private theorem hasWinding_spinorInner {v n : ℝ → Fin 3 → ℝ} {φ : ℝ → ℍ[ℝ]} {ψ : ℍ[ℝ]} {k : ℤ}
    (hv : Continuous v) (hn : Continuous n) (hφ : Continuous φ)
    (h01 : v 1 = v 0 ∧ n 1 = n 0 ∧ φ 1 = φ 0) (hv1 : ∀ t, v t ⬝ᵥ v t = 1)
    (hn1 : ∀ t, n t ⬝ᵥ n t = 1) (hβ : ∀ t, 2 * ‖betaPart (v t) (n t) (φ t)‖ * ‖ψ‖ <
      ‖alphaPart (v t) (n t) (φ t)‖ * ‖alphaPart (v t) (n t) ψ‖)
    (h : HasWinding (fun t => spinorInner (n t) (alphaPart (v t) (n t) (φ t))
      (‖alphaPart (v t) (n t) ψ‖⁻¹ • alphaPart (v t) (n t) ψ)) 1 k) :
    HasWinding (fun t => spinorInner (n t) (φ t) ψ) 1 k := by
  obtain ⟨h0, θ, hθ, h1, h2⟩ := h
  let f (t : ℝ) : ℂ := spinorInner (n t) (alphaPart (v t) (n t) (φ t)) (alphaPart (v t) (n t) ψ)
  have h3 (t : ℝ) : ‖alphaPart (v t) (n t) ψ‖ ≠ 0 := fun h4 => by
    have h5 := hβ t
    rw [h4, mul_zero] at h5
    exact h5.not_ge (by positivity)
  have h4 (t : ℝ) : f t = ‖alphaPart (v t) (n t) ψ‖ * spinorInner (n t)
      (alphaPart (v t) (n t) (φ t)) (‖alphaPart (v t) (n t) ψ‖⁻¹ • alphaPart (v t) (n t) ψ) := by
    simp only [f, LargeField.spinorInner_eq, inner_smul_right]
    apply Complex.ext <;> simp [h3]
  have hf : HasWinding f 1 k := by
    refine ⟨fun t => ?_, θ, hθ, fun t => ?_, h2⟩
    · rw [h4]
      exact mul_ne_zero (ofReal_ne_zero.2 (h3 t)) (h0 t)
    · rw [h4, norm_mul, norm_real, norm_norm, ofReal_mul, mul_assoc, ← h1 t]
  refine hf.of_norm_sub_lt (r := 1) (hn.spinorInner (continuous_alphaPart hv hn hφ)
    (continuous_alphaPart hv hn continuous_const)) (by simp only [f, h01])
      (hn.spinorInner hφ continuous_const) (by simp only [h01]) fun t => ?_
  rw [ofReal_one, one_mul, one_mul, norm_spinorInner_eq (hn1 t)
    (imQ_mul_alphaPart (hv1 t) (hn1 t)) (imQ_mul_alphaPart (hv1 t) (hn1 t))]
  exact (norm_spinorInner_sub_alphaPart_le (hv1 t) (hn1 t) _ _).trans_lt (hβ t)

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {ε D : ℝ} {Q : PathSequence o}
  (h : IsFieldSequence F A ε D Q)
include h

omit [T2Space M] [CompactSpace M] in
/-- The points of the disc are outside the set where the field changes. -/
private theorem point_notMem (hT : 6 < T) (X : F.PageDisc) {z : ℂ} (hz : ‖z‖ < 1 / 2)
    (hzX : ‖z‖ ≤ X.radius) : (X.time + z).im ∈ Ioo (5 / 2) (T + 1 / 2) ∧ X.point z ∉ A := by
  have h1 := abs_lt.1 ((abs_im_le_norm z).trans_lt hz)
  have h2 : (X.time + z).im ∈ Ioo (5 / 2) (T + 1 / 2) := by
    rw [add_im, X.im_time]
    constructor <;> linarith
  have h3 := h.backMap_notMem (q := (2 + I * (X.time + z), X.place z.re))
    (by simpa using (F.mem_back_source_of_mem h2 hT _).1)
  have h4 : (F.backMap (2 + I * (X.time + z), X.place z.re)).2 = X.point z :=
    congrArg Prod.snd (X.planeMap_eq hzX)
  rw [h4] at h3
  exact ⟨h2, h3⟩

variable (hT : 6 < T) (X : F.PageDisc)
  (hQ : ∀ q : ℂ × ℂ, (X.time + q.2).im ∈ Ioo (5 / 2) (T + 1 / 2) →
    Q.TendstoAt (F.planeMap X.time) (fun _ z => if z = 0 then 1 else 0) q)
  {ψ : ℍ[ℝ]}
include hT hQ

/-- Components turn once along small circles. -/
private theorem eventually_hasWinding_small (hψ : alphaPart (F.field (X.point 0))
    (Q.direction (X.point 0)) ψ ≠ 0) : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop, HasWinding (fun t =>
      spinorInner (Q.direction (X.point (ρ * exp (2 * Real.pi * t * I))))
        ((Q.path i 0).2 (X.point (ρ * exp (2 * Real.pi * t * I)))) ψ) 1 1 := by
  let D₁ (ζ : ℂ) : ℂ × ℂ := (X.place ζ.re, ζ)
  have hD₁ : ContDiff ℝ ∞ D₁ := (X.contDiff_place.comp reCLM.contDiff).prodMk contDiff_id
  let Φ := F.planeMap X.time
  have hD0 : D₁ 0 = (X.place 0, 0) := by simp [D₁]
  have hq : (X.time + (0 : ℂ)).im ∈ Ioo (5 / 2) (T + 1 / 2) := by
    rw [add_zero, X.im_time]
    constructor <;> linarith
  obtain ⟨W, f, hW, hqW, hf, hfN⟩ := (hQ (X.place 0, 0) hq).exists_tendstoZeros_plane
  have hf0 : ∀ᶠ w in 𝓝 (X.place 0), f (w, 0) = 0 := by
    have h1 : ContinuousAt (fun w : ℂ => (w, (0 : ℂ))) (X.place 0) := by fun_prop
    filter_upwards [h1.eventually_mem (hW.mem_nhds hqW)] with w hwW
    by_contra h0
    refine one_ne_zero ((if_pos rfl).symm.trans ((hfN _ hwW).trans ?_))
    exact (AnalyticAt.comp (f := fun z => (w, z)) (hf.analyticOnNhd _ hwW)
      (by fun_prop)).analyticOrderAt_eq_zero.2 h0
  have hwind := eventually_hasWinding_disc (hf.analyticOnNhd _ hqW) hf0
    ((hfN _ hqW).symm.trans (if_pos rfl)) (hD₁.of_le (by simp)) hD0
      (.of_forall fun ζ => (zero_add ζ).symm)
  -- a small disc
  have hαc : Continuous fun y => alphaPart (F.field y) (Q.direction y) ψ :=
    continuous_alphaPart F.contMDiff.continuous Q.contMDiff_direction.continuous continuous_const
  have hr := lt_min X.radius_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have hball : ∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ∈ ball (0 : ℂ) (min X.radius (1 / 2)) := ball_mem_nhds 0 hr
  obtain ⟨s₀, hs₀, hgood⟩ := eventually_nhds_iff_ball.1 ((hball.and
    (hD₁.continuous.continuousAt.eventually_mem (hD0 ▸ hW.mem_nhds hqW))).and
      ((hαc.comp X.continuous_point).continuousAt.eventually_ne hψ))
  filter_upwards [hwind, Ioo_mem_nhdsGT (half_pos hs₀)] with ρ hwind hρ
  have hb (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 2) : (ρ : ℂ) * ζ ∈ ball (0 : ℂ) s₀ := by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hρ.1.le]
    nlinarith [hρ.1, hρ.2, mem_ball_zero_iff.1 hζ]
  have hbX (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 2) :=
    lt_min_iff.1 (mem_ball_zero_iff.1 (hgood _ (hb ζ hζ)).1.1)
  have hΦ (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 2) : Φ (D₁ (ρ * ζ)) = (0, X.point (ρ * ζ)) :=
    X.planeMap_eq (hbX ζ hζ).1.le
  have hXA (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 2) := point_notMem h hT X (hbX ζ hζ).2 (hbX ζ hζ).1.le
  have hDρ : ContDiff ℝ ∞ fun ζ : ℂ => D₁ (ρ * ζ) := hD₁.comp (by fun_prop)
  have h12 : closedBall (0 : ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball one_lt_two
  have hΦs (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 2) :
      ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ (D₁ (ρ * ζ)) :=
    F.isBox_planeMap.contMDiffOn.contMDiffAt (F.isComplexChart_planeMap.isOpen.mem_nhds
      (F.mem_back_source_of_mem (hXA ζ hζ).1 hT _))
  have hXs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun ζ : ℂ => X.point (ρ * ζ)) (ball 0 2) := fun ζ hζ =>
    ((((hΦs ζ hζ).comp ζ hDρ.contMDiff.contMDiffAt).snd.contMDiffWithinAt).congr
      (fun ζ hζ => (congrArg Prod.snd (hΦ ζ hζ)).symm) (congrArg Prod.snd (hΦ ζ hζ)).symm :)
  have hcirc (ζ : ℂ) (hζ : ‖ζ‖ = 1) : ∃ t : ℝ, exp (2 * Real.pi * t * I) = ζ := by
    refine ⟨arg ζ / (2 * Real.pi), ?_⟩
    have h1 := norm_mul_exp_arg_mul_I ζ
    rw [hζ, ofReal_one, one_mul] at h1
    refine Eq.trans (congrArg exp ?_) h1
    have := Real.pi_ne_zero
    push_cast
    field_simp
  have hint := hf.eventually_eq (fun ζ => D₁ (ρ * ζ)) 1 hDρ
    (fun ζ hζ => (hgood _ (hb ζ (h12 hζ))).1.2) hwind
  have hoff := hf.eventually_notMem ((fun ζ : ℂ => D₁ (ρ * ζ)) '' sphere 0 1)
    ((isCompact_sphere _ _).image hDρ.continuous) (image_subset_iff.2 fun ζ hζ =>
      (hgood _ (hb ζ (h12 (sphere_subset_closedBall hζ)))).1.2) (forall_mem_image.2 fun ζ hζ => by
        obtain ⟨t, rfl⟩ := hcirc ζ (mem_sphere_zero_iff_norm.1 hζ)
        exact hwind.1 t)
  have hlt := Q.eventually_norm_betaPart_lt h.field_eq
    (K := (fun ζ : ℂ => X.point (ρ * ζ)) '' sphere 0 1)
    ((isCompact_sphere _ _).image (X.continuous_point.comp (by fun_prop)))
    (forall_mem_image.2 fun ζ hζ => h.isSteadyAt (hXA ζ (h12 (sphere_subset_closedBall hζ))).2)
    (forall_mem_image.2 fun ζ hζ => (hgood _ (hb ζ (h12 (sphere_subset_closedBall hζ)))).2) 0
  filter_upwards [hint, hoff, hlt] with i hint hoff hlt
  have hsm := ((h.isPathOn i 1).isPathAt 0 (by simp) _ (hXA 0 (by simp)).2).smooth
  have hτ := Q.isWindingForm i
  rw [h.field_eq i] at hτ
  have hdir : direction F.isFrame (fun x => F.vector (Q.direction x) x) = Q.direction := by
    have h1 := Q.direction_eq i
    rwa [h.field_eq i] at h1
  have hα (ζ : ℂ) : alphaPath F.isFrame (fun x => F.vector (Q.direction x) x) F.field (Q.path i) 0
      (X.point (ρ * ζ)) = alphaPart (F.field (X.point (ρ * ζ))) (Q.direction (X.point (ρ * ζ)))
        ((Q.path i 0).2 (X.point (ρ * ζ))) := by rw [alphaPath, hdir]
  have hF1 (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 2) :
      F.field (X.point (ρ * ζ)) ⬝ᵥ F.field (X.point (ρ * ζ)) = 1 :=
    F.dotProduct_self _ fun h1 => (hXA ζ hζ).2 (h.handles_subset h1)
  have hsmall (ζ : ℂ) (hζ : ‖ζ‖ = 1) : (0, X.point (ρ * ζ)) ∉ Q.smallSet i := by
    rw [← hΦ ζ (h12 (mem_closedBall_zero_iff.2 hζ.le))]
    exact hoff _ ⟨ζ, mem_sphere_zero_iff_norm.2 hζ, rfl⟩
  let a (ζ : ℂ) : ℍ[ℝ] :=
    alphaPart (F.field (X.point (ρ * ζ))) (Q.direction (X.point (ρ * ζ))) ψ
  have has : ContDiffOn ℝ ∞ a (ball 0 2) := by
    have h1 := (imQCLM.contMDiff.comp F.contMDiff).comp_contMDiffOn hXs
    have h2 := (imQCLM.contMDiff.comp Q.contMDiff_direction).comp_contMDiffOn hXs
    exact ((contDiffOn_const.sub ((h1.contDiffOn.mul contDiffOn_const).mul
      h2.contDiffOn)).const_smul (1 / 2 : ℝ))
  have ha0 (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 2) : a ζ ≠ 0 := (hgood _ (hb ζ hζ)).2
  have he (t : ℝ) : ‖exp (2 * Real.pi * t * I)‖ = 1 := by
    exact_mod_cast norm_exp_ofReal_mul_I (2 * Real.pi * t)
  have hb1 (t : ℝ) := h12 (mem_closedBall_zero_iff.2 (he t).le)
  have hw := hτ.hasWinding (by rw [hdir]; exact Q.contMDiff_direction)
    (fun y => by rw [hdir, Q.direction_self]) F.contMDiff hsm (isOpen_ball (x := (0 : ℂ)) (ε := 2))
    h12 hXs hF1 (q := fun ζ => ‖a ζ‖⁻¹ • a ζ) ?_ (fun ζ hζ => ?_) (s := 0) (fun ζ hζ => ?_)
    (k := 1) ?_
  · have hc : Continuous fun t : ℝ => X.point (ρ * exp (2 * Real.pi * t * I)) :=
      X.continuous_point.comp (by fun_prop)
    refine hasWinding_spinorInner (F.contMDiff.continuous.comp hc)
      (Q.contMDiff_direction.continuous.comp hc) (hsm.2.continuous.comp
        (continuous_const.prodMk hc)) (by simp) (fun t => hF1 _ (hb1 t))
          (fun t => Q.direction_self _) (fun t => ?_) ?_
    · exact hlt _ ⟨_, mem_sphere_zero_iff_norm.2 (he t), rfl⟩ (hsmall _ (he t))
    · convert hw using 2 with t
      rw [hα, hdir]
      rfl
  · exact ((has.norm ℝ ha0).inv fun ζ hζ => norm_ne_zero_iff.2 (ha0 ζ hζ)).smul has
  · refine ⟨norm_smul_inv_norm (ha0 ζ hζ), ?_⟩
    rw [hdir, mul_smul_comm, smul_mul_assoc, imQ_mul_alphaPart (hF1 ζ hζ) (Q.direction_self _)]
  · have h1 := hsmall ζ hζ
    rw [Q.smallSet_eq (h.field_eq i)] at h1
    exact not_lt.1 h1
  · refine (setIntegral_congr_fun measurableSet_ball fun ζ hζ => ?_).trans hint
    have h1 : ζ ∈ ball (0 : ℂ) 2 := ball_subset_ball one_le_two hζ
    have h2 : (fun ζ => (0, X.point (ρ * ζ))) =ᶠ[𝓝 ζ] fun ζ => Φ (D₁ (ρ * ζ)) :=
      eventually_of_mem (isOpen_ball.mem_nhds h1) fun ζ' hζ' => (hΦ ζ' hζ').symm
    exact (discDensity_congr h2).trans (discDensity_comp (Ψ := fun ζ => D₁ (ρ * ζ))
      ((hΦs ζ h1).of_le (by simp)) (hDρ.differentiable (by simp) ζ))

/-- **Components turn once** along circles about the page where the zeros are. -/
theorem IsFieldSequence.eventually_hasWinding {x : ℕ → ℝ → MonopoleFloer.Field M}
    (hx : ∀ i, Q.path i = scaledPath (Q.strength i) (x i)) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 (1 / 2))
    (hρX : ρ ≤ X.radius) (hψ : ∀ z, ‖z‖ ≤ ρ →
      alphaPart (F.field (X.point z)) (Q.direction (X.point z)) ψ ≠ 0) :
    ∀ᶠ i in atTop, HasWinding (fun t =>
      spinorInner (Q.direction (X.point (ρ * exp (2 * Real.pi * t * I))))
        ((x i 0).2 (X.point (ρ * exp (2 * Real.pi * t * I)))) ψ) 1 1 := by
  obtain ⟨r, hr, hrρ⟩ := ((eventually_hasWinding_small h hT X hQ (hψ 0 (by simp [hρ.1.le]))).and
    (Ioo_mem_nhdsGT hρ.1)).exists
  set K : Set ℂ := {z | ‖z‖ ∈ Icc r ρ}
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) ρ).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) fun z hz => mem_closedBall_zero_iff.2 hz.2
  have hA (z : ℂ) (hz : z ∈ K) := point_notMem h hT X (hz.2.trans_lt hρ.2) (hz.2.trans hρX)
  have hoff : ∀ᶠ i in atTop, ∀ p ∈ (fun z => ((0 : ℝ), X.point z)) '' K, p ∉ Q.smallSet i := by
    refine PathSequence.eventually_forall_notMem
      (hK.image (continuous_const.prodMk X.continuous_point)) (forall_mem_image.2 fun z hzK => ?_)
    have h1 := X.planeMap_eq (hzK.2.trans hρX)
    have h2 := h.isSteadyAt (hA z hzK).2
    have h3 : Q.IsSteadyAt D (F.planeMap X.time (X.place z.re, z)).2 := by rwa [h1]
    have h4 := (hQ (X.place z.re, z) (hA z hzK).1).eq_zero_iff h3 (h3.isBoxAt (κ := .refl ℂ)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) z) trivial (.of_forall fun n =>
        ⟨_, F.isComplexChart_planeMap.isOpen, F.mem_back_source_of_mem (hA z hzK).1 hT _,
          h.field_eq n ▸ F.isBox_planeMap⟩)).map_nhds
    rw [h1] at h4
    exact h4.1 (if_neg fun h5 => (hrρ.1.trans_le hzK.1).ne' (norm_eq_zero.2 h5))
  have hlt := Q.eventually_norm_betaPart_lt h.field_eq (K := X.point '' K)
    (hK.image X.continuous_point) (forall_mem_image.2 fun z hz => h.isSteadyAt (hA z hz).2)
    (forall_mem_image.2 fun z hz => hψ z hz.2) 0
  filter_upwards [hr, hoff, hlt, Q.tendsto_strength.eventually_gt_atTop 0] with i h1 h2 h3 hi
  have hsm := ((h.isPathOn i 1).isPathAt 0 (by simp) _
    (hA ρ (by simp [K, abs_of_pos hρ.1, hrρ.2.le])).2).smooth
  have h4 := h1.of_circle (f := fun z => spinorInner (Q.direction (X.point z))
    ((Q.path i 0).2 (X.point z)) ψ) isPreconnected_Icc (fun x hx => hrρ.1.le.trans hx.1)
      ((Q.contMDiff_direction.continuous.comp X.continuous_point).spinorInner (hsm.2.continuous.comp
        (continuous_const.prodMk X.continuous_point)) continuous_const).continuousOn
      (fun z hz => spinorInner_ne_zero
        (F.dotProduct_self _ fun h4 => (hA z hz).2 (h.handles_subset h4)) (Q.direction_self _)
          (h3 _ ⟨z, hz, rfl⟩ (h2 _ ⟨z, hz, rfl⟩)))
      (left_mem_Icc.2 hrρ.2.le) (right_mem_Icc.2 hrρ.2.le)
  have hi' : √(Q.strength i) ≠ 0 := (Real.sqrt_pos.2 hi).ne'
  have h5 (y : M) : (Q.path i 0).2 y = (√(Q.strength i))⁻¹ • (x i 0).2 y := by
    rw [hx]
    rfl
  convert h4.const_mul (ofReal_ne_zero.2 hi') using 2 with t
  simp only [h5, LargeField.spinorInner_eq, smul_mul_assoc, real_inner_smul_left]
  apply Complex.ext <;> simp [hi']

end SeibergWitten.HeegaardPlug
