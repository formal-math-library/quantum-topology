/-
Solutions of the Seiberg-Witten equations for perturbations that change in time.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FlowLine
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyEnd
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyTrajectory
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidSolution
import Canon.Lemmas.SeibergWitten.VortexSurface.TemporalGauge

/-!
# Solutions near approximate solutions for moving perturbations

Near an approximate solution of the Seiberg-Witten equations on the product of the line with a
three-manifold there is a solution, if the linearised equations are uniformly onto. The perturbation
may change in time. If the products with some fields control the kernel of the linearised equations
at the approximate solution, then they do so at the solution, too.

## Main results

* `SeibergWitten.VortexSurface.IsUniformlyOnto.pathMean_le`: the linearised equations are onto.
* `SeibergWitten.VortexSurface.exists_isMovingLine`: the solutions.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} [MeasurableSpace Y] [BorelSpace Y]

/-- Functions that are small in mean square on intervals of length one are so on longer ones. -/
theorem sqrt_setIntegral_le_of_windowMean_le [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {V : ℝ → Y → SpinorPair}
    (hV : Continuous fun p : ℝ × Y => V p.1 p.2) {K B : ℝ} {n : ℕ} (hn : K + 1 ≤ n)
    (h : ∀ s, windowMean e V s ≤ B) :
    √(∫ p in Icc (-K) K ×ˢ univ, ‖V p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e))) ≤
      √(2 * n) * B := by
  obtain ⟨b, hb⟩ : ∃ b : ℝ → ℝ, b = fun t => max 0 (min 1 (K + 1 - |t|)) := ⟨_, rfl⟩
  have hb1 (t : ℝ) : b t ∈ Icc 0 1 := by
    rw [hb]
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hb0 {t : ℝ} (ht : K + 1 ≤ |t|) : b t = 0 := by
    rw [hb]
    exact max_eq_left (min_le_iff.2 (.inr (sub_nonpos.2 ht)))
  have hbV : Continuous fun p : ℝ × Y => b p.1 • V p.1 p.2 :=
    ((hb ▸ by fun_prop : Continuous b).comp continuous_fst).smul hV
  have hc : IsCompactPath fun t y => b t • V t y :=
    ⟨hbV, HasCompactSupport.intro' (K := Icc (-(K + 1)) (K + 1) ×ˢ univ)
      (isCompact_Icc.prod isCompact_univ) (isClosed_Icc.prod isClosed_univ) fun p hp => by
        simp only [hb0 (not_lt.1 fun h => hp ⟨abs_le.1 h.le, trivial⟩), zero_smul]⟩
  refine le_trans (Real.sqrt_le_sqrt ?_) (pathMean_le_of_windowMean_le he
    (f := fun t y => b t • V t y) hbV (n := n)
    (fun t y ht => by simp only [hb0 (hn.trans ht.le), zero_smul]) fun s => ?_)
  · rw [setIntegral_congr_fun (g := fun p : ℝ × Y => ‖b p.1 • V p.1 p.2‖ ^ 2)
      (measurableSet_Icc.prod .univ) fun p hp => ?_]
    · exact setIntegral_le_integral ((hc.memLp he 2).integrable_norm_pow two_ne_zero)
        (.of_forall fun p => by positivity)
    · have h1 : b p.1 = 1 := by
        rw [hb]
        simp only
        rw [min_eq_left (by linarith [abs_le.2 hp.1]), max_eq_right zero_le_one]
      simp only [h1, one_smul]
  · have h1 := windowMean_le_add he (h := fun t y => b t • V t y) hV hV hbV zero_le_one le_rfl
      (fun t y => by
        rw [norm_smul, zero_mul, add_zero, Real.norm_of_nonneg (hb1 t).1]
        exact mul_le_mul_of_nonneg_right (hb1 t).2 (norm_nonneg _)) s
    linarith [h s]

/-- The linearised equations are onto. -/
theorem IsUniformlyOnto.pathMean_le [CompactSpace Y] {v m : ℝ → Y → Fin 3 → ℝ} {τ ρ : ℝ}
    {χ : ℝ → Y → ℝ} {A φ : ℝ → Y → ℍ[ℝ]} (h : IsUniformlyOnto he u v m τ ρ χ A φ)
    (hu0 : ∀ x, u x ≠ 0) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hρ : 0 < ρ) {U : ℝ → Y → SpinorPair}
    (hU : IsTestField univ U) : pathMean e U ≤
      ρ ^ τ * (1 + ρ ^ (-1 / 4 : ℝ)) * pathMean e (pathHessian he u (-1) A φ U) := by
  have h1 := h.abs_inner_le U U hU hU
  simp only [real_inner_self_eq_norm_sq] at h1
  rw [← pathMean_sq, abs_of_nonneg (sq_nonneg _)] at h1
  have h2 : pathMean e (fun t y => χ t y • slowValue (v t y) (m t y) (direction he u y) (U t y)) ≤
      1 * pathMean e U := by
    refine hU.isCompactPath.pathMean_le_mul he zero_le_one fun t y => ?_
    rw [norm_smul, Real.norm_of_nonneg (h.cutoff_mem t y).1]
    have h2 := norm_slowHalf_le (hv1 t y).le (h.dotProduct_plane_le t y)
      (dotProduct_direction_self he u (hu0 y)).le (-1) (U t y)
    rw [slowHalf, if_neg (by norm_num)] at h2
    exact mul_le_mul (h.cutoff_mem t y).2 h2 (norm_nonneg _) zero_le_one
  rcases (pathMean_nonneg (e := e) U).eq_or_lt with h3 | h3
  · rw [← h3]
    exact mul_nonneg (by positivity) (pathMean_nonneg _)
  · refine le_of_mul_le_mul_left (a := pathMean e U) ?_ h3
    rw [← sq]
    refine h1.trans ?_
    have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_left h2
      (ρ ^ (-1 / 4 : ℝ) * pathMean e U)) (by positivity : 0 ≤ ρ ^ τ))
      (pathMean_nonneg (e := e) (pathHessian he u (-1) A φ U))
    linarith

/-- Solutions in temporal gauge are rigid if they are rigid before the gauge transformation. -/
private theorem isRigidWith_of_gauge
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {A φ : ℝ → Y → ℍ[ℝ]}
    {θ : ℝ → Y → ℝ} (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)
    (hθA : ∀ t y, deriv (fun s => θ s y) t = (A t y).re / 2) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    {z : ℝ → MonopoleFloer.Field Y} (hz : ∀ t, z t = gaugeField he u g (gaugeField he u
      (fun y => Complex.exp (θ t y * Complex.I)) (fun y => imPart (A t y), φ t)))
    {k : ℕ} {W : Fin k → ℝ → Y → SpinorPair} (hW : ∀ i t y, (W i t y).snd = 0)
    (h1 : ∃ K : ℝ, ∀ U : ℝ → Y → SpinorPair, IsTestField univ U →
      pathMean e U ≤ K * pathMean e (pathHessian he u (-1) A φ U))
    (h2 : ∃ K : ℝ, ∀ V : ℝ → Y → SpinorPair, IsTestField univ V →
      pathMean e V ≤ K * (pathMean e (pathHessian he u 1 A φ V) +
        ‖fun i => ∫ p : ℝ × Y, ⟪W i p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))‖)) :
    IsRigidWith he u W z := by
  have h0 {f f' : ℝ → Y → SpinorPair} (h : ∀ t y, ‖f t y‖ = ‖f' t y‖) :
      pathMean e f = pathMean e f' := by
    simp only [pathMean, h]
  obtain ⟨K₁, h1⟩ := h1
  obtain ⟨K₂, h2⟩ := h2
  refine ⟨⟨K₁, fun U hU => ?_⟩, ⟨K₂, fun U hU => ?_⟩⟩
  · obtain ⟨U', hU', h3, h4⟩ := hU.exists_temporal hu hu0 hθ hθA hg hz
    rw [← h0 fun t y => (h3 t y).1, ← h0 (h4 (-1))]
    exact h1 U' hU'
  · obtain ⟨U', hU', h3, h4⟩ := hU.exists_temporal hu hu0 hθ hθA hg hz
    have h5 (i : Fin k) (p : ℝ × Y) : ⟪W i p.1 p.2, U p.1 p.2⟫ = ⟪W i p.1 p.2, U' p.1 p.2⟫ := by
      have h6 : (W i p.1 p.2).ofLp.2 = 0 := hW _ _ _
      have h7 : (U' p.1 p.2).ofLp.1 = (U p.1 p.2).ofLp.1 := (h3 _ _).2
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, h6, h7, inner_zero_left,
        inner_zero_left]
    rw [← h0 fun t y => (h3 t y).1, ← h0 (h4 1)]
    simp only [h5]
    exact h2 U' hU'

end SeibergWitten.VortexSurface

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

omit [ConnectedSpace Y] in
/-- **The kernel of the linearised equations** near an approximate solution is controlled by the
products with the fields `W i`. -/
theorem exists_pathMean_le_add (K : ℝ) {τ : ℝ} (hτ : 0 < τ) (hτ' : 128 * τ ≤ 1) : ∃ ρ₀ : ℝ,
    ∀ (ρ τ₀ : ℝ) (v m w : ℝ → Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ) {k : ℕ}
      (W : Fin k → ℝ → Y → SpinorPair) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
      τ₀ ≤ τ → IsMovingStart he u w v m K τ₀ ρ χ W A φ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) →
      (∀ s, windowMean e V s ≤ ρ ^ (τ - 1)) → IsSlowlySmall he u v m τ ρ χ V →
      ∃ C : ℝ, ∀ F : ℝ → Y → SpinorPair, IsTestField univ F →
        pathMean e F ≤ C * (pathMean e (pathHessian he u 1 (fun t y => A t y - 2 * star (V t y).fst)
          (fun t y => φ t y + (V t y).snd) F) +
            ‖fun i => ∫ p : ℝ × Y, ⟪W i p.1 p.2, F p.1 p.2⟫ ∂(volume.prod (frameVolume e))‖) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (K + 1)
  obtain ⟨ρ₀, H⟩ := Filter.eventually_atTop.1
    (((tendsto_rpow_atTop (y := 1 / 8) (by norm_num)).eventually_ge_atTop (4 * K)).and
      (((tendsto_rpow_atTop (y := 1 / 2) (by norm_num)).eventually_ge_atTop
        (16 * K ^ 2 * √(2 * n))).and ((tendsto_rpow_atTop hτ).eventually_ge_atTop 8)))
  refine ⟨max 1 ρ₀, fun ρ τ₀ v m w χ k W A φ V hρ hτ₀ h hV hVm hVs => ?_⟩
  obtain ⟨hρ1, hρ⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨hK, hK', hρ8⟩ := H ρ hρ
  obtain ⟨U, hU, hUW, hW⟩ := h.exists_clock
  refine (h.isUniformlyOnto.mono (τ' := 2 * τ) (by linarith) hρ1).exists_pathMean_le hu hu0
    h.contMDiff_unit.continuous h.dotProduct_unit h.contMDiff_form h.contMDiff_spinor hV hVs
    (hρ8.trans (Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith))) (by linarith) hρ1
    (le_trans (by norm_num) (hρ8.trans (Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith))))
    (fun i => (hU i).1) hW hUW hK ?_
  refine (mul_le_mul_of_nonneg_left (sqrt_setIntegral_le_of_windowMean_le he hV.continuous hn
    fun s => (hVm s).trans (Real.rpow_le_rpow_of_exponent_le hρ1
      (show τ - 1 ≤ -(1 / 2) by linarith))) (by positivity)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hK' (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hρ0, add_neg_cancel, Real.rpow_zero]

/-- **Solutions near approximate solutions** for moving perturbations, and their ends. -/
theorem exists_isMovingLine : ∃ N : ℝ, 1 ≤ N ∧ ∀ K τ : ℝ, 0 < τ → N * τ ≤ 1 → ∃ ρ₀ : ℝ,
    ∀ (ρ : ℝ) (v m w : ℝ → Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ) {k : ℕ} (W : Fin k → ℝ → Y → SpinorPair)
      (A φ : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ → (∀ i t y, (W i t y).snd = 0) →
      IsMovingStart he u w v m K τ ρ χ W A φ → ∃ x y V z, HasMonopoleEnds he u w x y ∧
        IsNearbyLine he u v m (N * τ) ρ χ w A φ V z ∧ IsMovingLine he u w x y z ∧
          IsRigidWith he u W z ∧
          (∃ V', IsNearbyEnd e (N * τ) ρ (A (-ρ ^ τ)) (φ (-ρ ^ τ)) V' x) ∧
          ∃ V', IsNearbyEnd e (N * τ) ρ (A (ρ ^ τ)) (φ (ρ ^ τ)) V' y := by
  obtain ⟨N₁, hN₁, H1⟩ := exists_isUniformlyOnto_add (he := he) hu hu0
  obtain ⟨N₂, hN₂, H2⟩ := exists_solution_of_eq_const (he := he) hu hu0
  have hN : 1 ≤ N₁ * N₂ := one_le_mul_of_one_le_of_one_le hN₁ hN₂
  refine ⟨128 * (N₁ * N₂), by linarith, fun K τ hτ hNτ => ?_⟩
  have hτ2 : τ ≤ N₂ * τ := le_mul_of_one_le_left hτ.le hN₂
  have h2τ : N₂ * τ ≤ N₁ * (N₂ * τ) := le_mul_of_one_le_left (by positivity) hN₁
  obtain ⟨ρ₁, H1⟩ := H1 (N₂ * τ) (by positivity) (by linarith)
  obtain ⟨ρ₂, H2⟩ := H2 τ hτ (by linarith)
  obtain ⟨ρ₃, H3⟩ := exists_pathMean_le_add (he := he) hu hu0 K (τ := N₂ * τ) (by positivity)
    (by linarith)
  refine ⟨max (max 1 ρ₁) (max ρ₂ ρ₃), fun ρ v m w χ k W A φ hρ hW h => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρ₁⟩, hρ₂, hρ₃⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨V, x, hV, hVb, hE, hVm, hVn, hVs, hx⟩ := H2 ρ v m w χ A φ hρ₂ h.contMDiff_unit
    h.dotProduct_unit h.contMDiff_perturbation h.isTame_end h.contMDiff_form h.contMDiff_spinor
    h.eq_end h.isUniformlyOnto h.norm_le h.windowMean_le
  obtain ⟨hx₀, hxn₀, hA₀, hφ₀⟩ := hx (-1) (by simp)
  obtain ⟨hx₁, hxn₁, hA₁, hφ₁⟩ := hx 1 (by simp)
  simp only [neg_one_mul, one_mul] at hA₀ hφ₀ hA₁ hφ₁
  have hA' := contMDiff_sub_two_mul_star_fst h.contMDiff_form hV
  have hφ' := contMDiff_add_snd h.contMDiff_spinor hV
  have hw : HasMonopoleEnds he u w (x (-1)) (x 1) := by
    refine ⟨h.contMDiff_perturbation, ρ ^ τ, w (-1 * ρ ^ τ), w (1 * ρ ^ τ), fun t ht => ?_,
      fun t ht => ?_, ?_⟩
    · simpa using (h.eq_end (-1) (by simp) (-t) (by linarith)).1
    · simpa using (h.eq_end 1 (by simp) t ht).1
    · rintro p (rfl | rfl)
      exacts [⟨h.isTame_end _ (by simp), hx₀, hxn₀⟩, ⟨h.isTame_end _ (by simp), hx₁, hxn₁⟩]
  -- the trajectory
  obtain ⟨θ, θ', hθ, hθ', hθt, hzs, hzf, hzx, hzy⟩ := exists_flow_of_pathError_eq_zero
    (A := fun t p => A t p - 2 * star (V t p).fst) (φ := fun t p => φ t p + (V t p).snd) (w := w) hu
    hu0 hx₀.smooth hx₁.smooth hA' hφ' hA₀ hφ₀ hA₁ hφ₁ fun t p => by
      rw [hE]
      exact ⟨by simp, rfl⟩
  have hγ := exp_mem_gaugeGroup hθ' 1
  simp only [one_mul] at hγ
  -- the estimates
  have hon := H1 ρ v m χ A φ V hρ₁ h.contMDiff_unit h.dotProduct_unit h.contMDiff_form
    h.contMDiff_spinor hV (fun l => by
      obtain ⟨B₁, hB₁⟩ := exists_norm_pathDerivs_le he h.contMDiff_form
        (fun s hs t ht y => congrFun (h.eq_end s hs t ht).2.2.2.2.1 y) l
      obtain ⟨B₂, hB₂⟩ := exists_norm_pathDerivs_le he h.contMDiff_spinor
        (fun s hs t ht y => congrFun (h.eq_end s hs t ht).2.2.2.2.2 y) l
      obtain ⟨B₃, hB₃⟩ := hVb l
      exact ⟨max B₁ (max B₂ B₃), fun t y => ⟨(hB₁ t y).trans (le_max_left _ _),
        (hB₂ t y).trans (le_max_of_le_right (le_max_left _ _)),
        (hB₃ t y).trans (le_max_of_le_right (le_max_right _ _))⟩⟩)
    (h.isUniformlyOnto.mono hτ2 hρ1) hVs
  have hone : (fun _ => 1 : Y → ℂ) ∈ gaugeGroup Y := const_mem_gaugeGroup norm_one
  have hVn' (t : ℝ) (p : Y) := (hVn t p).trans (Real.rpow_le_rpow_of_exponent_le hρ1
    (show 1 / 2 + N₂ * τ ≤ 1 / 2 + 128 * (N₁ * N₂) * τ by linarith))
  have hVm' (s : ℝ) := (hVm s).trans (Real.rpow_le_rpow_of_exponent_le hρ1
    (show N₂ * τ - 1 ≤ 128 * (N₁ * N₂) * τ - 1 by linarith))
  have hends {s : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) := exists_isNearbyEnd he hs h.contMDiff_form
    h.contMDiff_spinor (fun t ht => (h.eq_end s hs t ht).2.2.2.2) (hx s hs).1.smooth
      (hx s hs).2.2.1 (hx s hs).2.2.2 hV hVn' hVm'
  exact ⟨x (-1), x 1, V, _, hw, ⟨hV, hVb, hVn', hVm', hVs.mono (by linarith) hρ1,
        hon.mono (by linarith) hρ1, hE, fun s hs => ⟨x s, (hx s hs).1.smooth, (hx s hs).2.2⟩,
          θ, fun _ => 1, hone, hθ, hθt, fun t => (gaugeField_one ..).symm⟩,
      ⟨hzs, hzf, hzx, _, hγ, hzy⟩,
    isRigidWith_of_gauge hu hu0 hθ hθt hone (fun t => (gaugeField_one ..).symm) hW
      ⟨_, fun U hU => hon.pathMean_le hu0 h.dotProduct_unit hρ0 hU⟩
      (H3 ρ τ v m w χ W A φ V hρ₃ hτ2 h hV hVm hVs),
    by simpa only [neg_one_mul] using hends (s := -1) (by simp),
    by simpa only [one_mul] using hends (s := 1) (by simp)⟩

end SeibergWitten.VortexSurface
