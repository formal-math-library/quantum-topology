/-
Trajectories near a current are moved in time so that they have a zero on a given line.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.RegularConvergence
import Canon.Lemmas.SeibergWitten.LargeField.DiscZero
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisDisc
import Canon.Lemmas.SeibergWitten.VortexPosition.ThickLimit

/-!
# The shift

The zeros of a sequence of trajectories converge to a holomorphic current. At a simple point where
the direction of time is not tangent to the current we take a line across the current. After small
moves in time the trajectories have a zero on this line: the disc spanned by it and the direction of
time meets the current once.

## Main result

* `SeibergWitten.VortexPosition.HasThickLimit.exists_eq_zero`
-/

open Complex EmbeddedContact FarFloer.Taubes Filter Manifold Metric FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open SeibergWitten.VortexSurface (IsReebFrame leftMul)
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {o : Manifold.Orientation (𝓡 3) Y}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsReebFrame o he α v) {E : ℝ}
  {r a : ℕ → ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y} {p m : Set Y →₀ ℕ} {𝒞 : Set (ℝ × Y) →₀ ℕ}
  (h : HasThickLimit he u v b α E r a z p m 𝒞) {K : ℝ} {Ψ : ℂ × ℂ → ℝ × Y}
  {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (hΨ : IsAxisChart he v K (simplePart 𝒞) Ψ J) {x₁ : ℂ}
  (hx₁ : ∀ (s t : ℝ) (c : ℂ), boxQuaternion he Ψ 0 (c, t * x₁) = s → s = 0 ∧ t = 0)

include hdir hn hα h hΨ hx₁

/-- Zeros near a given transverse line, after small moves. -/
theorem HasThickLimit.eventually_exists_eq_zero {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop,
    ∃ x : ℝ × ℝ, ‖x‖ ≤ ε ∧ alphaPath he u v (z n) ((Ψ (0, x.2 * x₁)).1 + (a n + x.1))
      (Ψ (0, x.2 * x₁)).2 = 0 := by
  obtain ⟨c, hc, hlim⟩ := h.exists_isBrokenLimit
  have hcurrent := hlim.isTamedCurrent 0
  have hcurve := hlim.tendstoCurve 0
  obtain ⟨D, hD, hD0, hs, hD1⟩ := hΨ.exists_disc hα hx₁
  let φ (ζ : ℂ) : ℝ × Y := Ψ (ζ, 0)
  have hφ : IsHolomorphicMap (leftMul he v) (ball 0 1) φ :=
    ⟨hΨ.isHolomorphicMap.1.mono (ball_subset_ball one_le_two), fun ζ hζ =>
      hΨ.isHolomorphicMap.2 ζ (ball_subset_ball one_le_two hζ)⟩
  have hφ0 : φ 0 = Ψ 0 := rfl
  have h0 : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 := mem_ball_self two_pos
  have hw0 : currentWeight 𝒞 (Ψ 0) = 1 := (hΨ.mem_iff 0 h0).2 rfl
  have hw (U : Set ℂ) (hU : U ∈ 𝓝 0) := hΨ.eventually_currentWeight_eq_one hα hcurrent hU
  -- a small disc meets the current only in the centre
  obtain ⟨ρ, hρ, hρε, h2⟩ : ∃ ρ > 0, ρ ≤ ε ∧ ∀ ζ ∈ closedBall (0 : ℂ) 1,
      currentWeight 𝒞 (D (0 + (ρ : ℝ) * ζ)) ≠ 0 ↔ ζ = 0 := by
    have h2 := eventually_eq_of_intersectionSign_ne_zero hα.isContactForm (r := ((0 : ℂ), (0 : ℂ)))
      (g := φ) (g' := D) ((hφ.1.contMDiffAt (ball_mem_nhds 0 one_pos)).of_le (by simp))
      ((hD 0).of_le (by simp)) hD0.symm hs
    rw [nhds_prod_eq] at h2
    obtain ⟨U, hU, V, hV, h3⟩ := Filter.eventually_prod_iff.1 h2
    have h4 := hw _ hU
    rw [← hD0] at h4
    obtain ⟨κ, hκ, h5⟩ := Metric.eventually_nhds_iff_ball.1
      ((hD.continuous.continuousAt.eventually h4).and hV)
    have hρ : 0 < min (κ / 2) ε := lt_min (half_pos hκ) hε
    refine ⟨_, hρ, min_le_right _ _, fun ζ hζ => ⟨fun h6 => ?_, ?_⟩⟩
    · obtain ⟨h7, h8⟩ := h5 (0 + (min (κ / 2) ε : ℝ) * ζ) (by
        rw [zero_add, mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
        nlinarith [mem_closedBall_zero_iff.1 hζ, norm_nonneg ζ, min_le_left (κ / 2) ε])
      obtain ⟨-, w, hwU, h9⟩ := h7 h6
      have h10 := congrArg Prod.snd (h3 hwU h8 h9)
      have h11 : (0 : ℂ) + (min (κ / 2) ε : ℝ) * ζ = 0 := h10
      rw [zero_add] at h11
      exact (mul_eq_zero.1 h11).resolve_left (ofReal_ne_zero.2 hρ.ne')
    · rintro rfl
      rw [mul_zero, add_zero, hD0, hw0]
      exact one_ne_zero
  let D' (ζ : ℂ) : ℝ × Y := D (0 + (ρ : ℝ) * ζ)
  have hD' : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D' :=
    hD.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
  have hD'0 : D' 0 = φ 0 := by
    change D (0 + (ρ : ℝ) * 0) = Ψ 0
    rw [mul_zero, add_zero, hD0]
  have h3 := intersectionSign_add_mul (α := α) (φ := φ) (s := 0)
    (hD.mdifferentiable (by simp) 0) hρ.ne'
  have h4 := hcurve.eventually_eq φ D' hφ hD' (mapsTo_univ _ _) hD'0 (fun U hU => by
    simpa only [hφ0, hw0] using hw U hU) h2 (h3.trans_ne hs)
  have h5 := hcurve.eventually_notMem (D' '' sphere 0 1)
    ((isCompact_sphere (0 : ℂ) 1).image hD'.continuous) (subset_univ _) (by
      rintro _ ⟨ζ, hζ, rfl⟩
      by_contra h6
      rw [(h2 ζ (sphere_subset_closedBall hζ)).1 h6] at hζ
      simp at hζ)
  filter_upwards [h4, h5, h.eventually_isThickPath] with n h4 h5 hz
  obtain ⟨hc1, τ, hτ, hcτ⟩ := hc n
  obtain ⟨ζ, hζ, h6⟩ := hτ.exists_alphaPath_eq_zero hdir hn hα.contMDiff hα.dotProduct_self
    hz.smooth hcτ (D := fun ζ => raise (a n) (D' ζ))
    (((contMDiff_fst.comp hD').add contMDiff_const).prodMk (contMDiff_snd.comp hD')) (fun ζ hζ =>
      h5 _ (mem_image_of_mem D' (mem_sphere_zero_iff_norm.2 hζ))) (by
        rw [h4, hφ0, hw0, Nat.cast_one, mul_one]
        exact h3.trans_ne hs)
  obtain ⟨t, ht, h7⟩ := hD1 (0 + (ρ : ℝ) * ζ)
  have h8 : ‖(0 : ℂ) + (ρ : ℝ) * ζ‖ ≤ ρ := by
    rw [zero_add, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
    exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.1 hζ)
  refine ⟨((0 + (ρ : ℝ) * ζ : ℂ).re, t), ?_, ?_⟩
  · exact max_le (((abs_re_le_norm _).trans h8).trans hρε) ((ht.trans h8).trans hρε)
  · change alphaPath he u v (z n) ((D (0 + (ρ : ℝ) * ζ)).1 + a n) (D (0 + (ρ : ℝ) * ζ)).2 = 0 at h6
    rw [h7] at h6
    rw [add_comm (a n), ← add_assoc]
    exact h6

/-- **The shift**: after small moves the trajectories have a zero on a given transverse line. -/
theorem HasThickLimit.exists_eq_zero :
    ∃ s t : ℕ → ℝ, Tendsto s atTop (𝓝 0) ∧ Tendsto t atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      alphaPath he u v (z n) ((Ψ (0, t n * x₁)).1 + (a n + s n)) (Ψ (0, t n * x₁)).2 = 0 := by
  let P (n : ℕ) (x : ℝ × ℝ) : Prop := alphaPath he u v (z n) ((Ψ (0, x.2 * x₁)).1 + (a n + x.1))
    (Ψ (0, x.2 * x₁)).2 = 0
  have h1 (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∃ x : ℝ × ℝ, ‖x‖ ≤ ε ∧ P n x :=
    h.eventually_exists_eq_zero hdir hn hα hΨ hx₁ hε
  have h2 (n : ℕ) : ∃ x : ℝ × ℝ, ∀ y, P n y → P n x ∧ ‖x‖ < ‖y‖ + 1 / (n + 1) := by
    by_cases hP : ∃ y, P n y
    · obtain ⟨y, hy⟩ := hP
      have h3 : BddBelow (norm '' {y | P n y}) := ⟨0, by
        rintro _ ⟨y, -, rfl⟩
        exact norm_nonneg y⟩
      obtain ⟨_, ⟨x, hx, rfl⟩, h4⟩ := Real.lt_sInf_add_pos (s := norm '' {y | P n y})
        ⟨_, mem_image_of_mem _ hy⟩ (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
      exact ⟨x, fun y hy => ⟨hx, h4.trans_le (by
        gcongr
        exact csInf_le h3 (mem_image_of_mem _ hy))⟩⟩
    · exact ⟨0, fun y hy => absurd ⟨y, hy⟩ hP⟩
  choose x hx using h2
  have h3 : Tendsto x atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [h1 (ε / 2) (half_pos hε), (tendsto_one_div_add_atTop_nhds_zero_nat
      (𝕜 := ℝ)).eventually_lt_const (half_pos hε)] with n h3 h4
    obtain ⟨y, hy, hyP⟩ := h3
    rw [dist_zero_right]
    linarith [(hx n y hyP).2]
  refine ⟨fun n => (x n).1, fun n => (x n).2, (continuous_fst.tendsto _).comp h3,
    (continuous_snd.tendsto _).comp h3, ?_⟩
  filter_upwards [h1 1 one_pos] with n hn
  obtain ⟨y, -, hy⟩ := hn
  exact (hx n y hy).1

end SeibergWitten.VortexPosition
