/-
Clocks fix the time of the solutions near a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ClockRow
import Canon.Lemmas.SeibergWitten.VortexSurface.KernelField

/-!
# Clocks fix the time near a holomorphic curve

A trajectory may be translated in time.  Clocks, the products of a variation with given fields, fix
the time: if the normal fields of the clocks control the kernel of the linearised equations, then a
variation is bounded by its value under these equations and its products with the fields.

## Main result

* `SeibergWitten.VortexSurface.IsCurveSetting.exists_fixesTime`: this bound, near a holomorphic
  curve with thin vortices.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- A bound for one product, from a bound for its sum with another. -/
private theorem mul_abs_le {a I J K C c ρ : ℝ} (hc : 0 < c) (hK : 0 < K) (hρ : 0 < ρ)
    (hρC : 4 * K * C / c ≤ ρ) (ha : 0 ≤ a) (h : |ρ * J + c * I| ≤ C / ρ * a) :
    K * |I| ≤ K * (ρ * |J|) / c + a / 4 := by
  have h1 : c * |I| ≤ ρ * |J| + C / ρ * a := by
    have h1 := abs_sub_abs_le_abs_add (c * I) (ρ * J)
    rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_pos hρ, add_comm (c * I)] at h1
    linarith
  have h2 : K * (C / ρ) ≤ c / 4 := by
    rw [div_le_iff₀ hc] at hρC
    rw [mul_div_assoc', div_le_iff₀ hρ]
    linarith
  rw [div_add' _ _ _ hc.ne', le_div_iff₀ hc]
  linarith [mul_le_mul_of_nonneg_left h1 hK.le, mul_le_mul_of_nonneg_right h2 ha]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d κ m₀ : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  {g : ℂ → ℝ} {μ : ℝ → Y → ℝ} (h : IsCurveSetting he u v Ω σ P B d foot R) (hg : IsProfile κ g)
  (hκ : 0 < κ) (hμ : HasBoundedDerivs e μ) (hm : 0 < m₀) (hμm : ∀ t y, m₀ ≤ μ t y)
  (hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2)
  (hσ : IsTransverseSection he u v σ)

include h hg hκ hμ hm hμm hμσ hσ

/-- The product with the mode of a clock is bounded by that with a field that is nearly the field
of the clock. -/
private theorem IsCurveSetting.exists_mul_abs_le {b : ℝ → ℝ} {η : Y → Fin 3 → ℝ}
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η)
    (hbη : tsupport (fun p : ℝ × Y => clockField he b η p.1 p.2) ⊆ interior Ω)
    (h0 : clockField he b η ≠ 0) {K : ℝ} (hK : 0 < K) : ∃ K' ρ₀ : ℝ, 0 ≤ K' ∧
      ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ p ∈ Ω, ‖A p.1 p.2 - (vortexForm he u v g ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ 1 ∧
        ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ g ρ σ B p.1 p.2‖ ≤ 1) →
      ∃ U : ℝ → Y → SpinorPair, IsTestField univ U ∧ (∀ t y, (U t y).fst.re = 0) ∧
        let W t y := clockField he b η t y - pathHessian he u (-1) A φ U t y
        (∀ t y, ‖U t y‖ ≤ K' * pathMean e W ∧ (K' ≤ |t| → U t y = 0)) ∧ IsTestField univ W ∧
          0 < pathMean e W ∧ (∀ t y, K' ≤ |t| → W t y = 0) ∧ ∀ V, IsTestField univ V →
            K * |∫ p : ℝ × Y, ⟪unitMode he u v κ g σ d foot (clockNormal he u v σ b η) ρ p.1 p.2,
              V p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
            K' * |(∫ p : ℝ × Y, ⟪W p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))) /
              pathMean e W| + (pathMean e V + pathMean e (pathHessian he u 1 A φ V)) / 2 := by
  have hu := h.contMDiff_field
  have hu0 := h.field_ne_zero
  obtain ⟨C, ρ₀, hC⟩ := h.exists_clock hg hκ hμ hm hμm hμσ hb hbc hη hbη hσ
  have hW := isTestField_clockField (he := he) hb hbc hη
  have hW0 := hW.isCompactPath.pathMean_pos he h0
  obtain ⟨c, hc, hc0⟩ : ∃ c : ℝ, c = 2 * √(2 / κ) * √(∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2) ∧
      0 < c := ⟨_, rfl, mul_pos (by positivity) (Real.sqrt_pos.2
        (integral_norm_modeValue_sq_pos hg hκ (.inl one_ne_zero)))⟩
  simp only [← hc] at hC
  obtain ⟨S, hS⟩ : ∃ S : ℝ, ∀ t, S < |t| → b t = 0 := by
    obtain ⟨S, hS⟩ := hbc.isCompact.isBounded.exists_norm_le
    exact ⟨S, fun t ht => image_eq_zero_of_notMem_tsupport fun h1 => (hS t h1).not_gt ht⟩
  have hS0 (t : ℝ) (ht : S < |t|) (y : Y) : clockField he b η t y = 0 := by
    rw [clockField, hS t ht, mul_zero, zero_smul]
    rfl
  obtain ⟨C₁, hC₁, hCC⟩ : ∃ C₁, 0 ≤ C₁ ∧ C ≤ C₁ := ⟨max 0 C, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨K₂, k0, k1, k2⟩ : ∃ K₂, 0 ≤ K₂ ∧ S < K₂ ∧ 4 * K * C₁ / c ≤ K₂ :=
    ((eventually_ge_atTop 0).and ((eventually_gt_atTop S).and
      (eventually_ge_atTop (4 * K * C₁ / c)))).exists
  obtain ⟨ρ₁, r1, r2, r3⟩ : ∃ ρ₁, 1 ≤ ρ₁ ∧ ρ₀ ≤ ρ₁ ∧ 4 * K * C₁ / c ≤ ρ₁ :=
    ((eventually_ge_atTop 1).and ((eventually_ge_atTop ρ₀).and
      (eventually_ge_atTop (4 * K * C₁ / c)))).exists
  refine ⟨K₂, ρ₁, k0, fun ρ A φ hρ hA hφ hAφ => ?_⟩
  obtain ⟨U, hU, hU0, hU1⟩ := hC ρ (r2.trans hρ)
  obtain ⟨hw, hV⟩ := hU1 A φ hA hφ hAφ
  have hρ0 : 0 < ρ := by linarith
  have hUt : IsTestField {p : ℝ × Y | |p.1| ≤ S} U := ⟨hU.1, hU.2.1, closure_minimal
    (fun p hp => not_lt.1 fun h3 => hp ((hU0 p.1 p.2).2.2 (hS0 p.1 h3 p.2)))
    (isClosed_le (by fun_prop) continuous_const)⟩
  have hLU := hUt.pathHessian (he := he) hu hu0 hA hφ (-1)
  have hwt := hW.sub (g := pathHessian he u (-1) A φ U) ⟨hLU.1, hLU.2.1, subset_univ _⟩
  set w := fun t y => clockField he b η t y - pathHessian he u (-1) A φ U t y
  have hp0 := pathMean_nonneg (e := e) w
  have hV' (V : ℝ → Y → SpinorPair) (hVt : IsTestField univ V) := mul_abs_le hc0 hK hρ0
    (r3.trans hρ) (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)) ((hV V hVt).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCC hρ0.le)
        (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _))))
  rcases le_or_gt (c / (4 * K)) (ρ * pathMean e w) with h3 | h3
  · have hp : 0 < pathMean e w :=
      pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h3) hρ0.le
    have h4 : C₁ / ρ ≤ K₂ * pathMean e w := by
      rw [div_le_iff₀ (by positivity)] at h3
      rw [div_le_iff₀ hc0] at k2
      rw [div_le_iff₀ hρ0]
      have h5 := mul_le_mul_of_nonneg_left h3 hC₁
      have h6 := mul_le_mul_of_nonneg_right k2 (mul_nonneg hρ0.le hp0)
      refine le_of_mul_le_mul_left (a := c) ?_ hc0
      linarith
    refine ⟨U, hU, fun t y => by rw [(hU0 t y).1]; rfl, fun t y => ⟨?_, fun ht => ?_⟩, hwt, hp,
      fun t y ht => ?_, fun V hVt => (hV' V hVt).trans (add_le_add ?_ ?_)⟩
    · exact (hU0 t y).2.1.trans ((div_le_div_of_nonneg_right hCC hρ0.le).trans h4)
    · exact (hU0 t y).2.2 (hS0 t (by linarith) y)
    · have h5 : pathHessian he u (-1) A φ U t y = 0 := image_eq_zero_of_notMem_tsupport
        (f := fun p : ℝ × Y => pathHessian he u (-1) A φ U p.1 p.2) (x := (t, y))
        fun h6 => (show |t| ≤ S from hLU.2.2 h6).not_gt (by linarith)
      exact (congrArg₂ (· - ·) (hS0 t (by linarith) y) h5).trans (sub_zero 0)
    · have h5 : ρ * pathMean e w ≤ C₁ := by
        rw [← le_div_iff₀' hρ0]
        exact hw.trans (div_le_div_of_nonneg_right hCC hρ0.le)
      rw [abs_div, abs_of_pos hp, mul_div_assoc', le_div_iff₀ hp, div_mul_eq_mul_div,
        div_le_iff₀ hc0]
      rw [div_le_iff₀ hc0] at k2
      have h6 := abs_nonneg (∫ p : ℝ × Y, ⟪w p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
      have h7 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hK.le) h6
      have h8 := mul_le_mul_of_nonneg_right k2 h6
      linarith [mul_nonneg (mul_nonneg hK.le hC₁) h6]
    · linarith [pathMean_nonneg (e := e) V, pathMean_nonneg (e := e) (pathHessian he u 1 A φ V)]
  · have hz : IsTestField (∅ : Set (ℝ × Y)) fun _ _ => (0 : SpinorPair) :=
      ⟨contMDiff_const, .zero, (tsupport_eq_empty_iff.2 rfl).subset⟩
    have hz1 := hz.pathHessian (he := he) hu hu0 hA hφ (-1)
    have hz0 : pathHessian he u (-1) A φ (fun _ _ => 0) = fun _ _ => 0 := funext₂ fun t y =>
      image_eq_zero_of_notMem_tsupport (x := (t, y))
        (f := fun p : ℝ × Y => pathHessian he u (-1) A φ (fun _ _ => 0) p.1 p.2) fun h6 =>
          (hz1.2.2 h6).elim
    refine ⟨fun _ _ => 0, ⟨hz.1, hz.2.1, subset_univ _⟩, fun t y => rfl, ?_⟩
    simp only [hz0, sub_zero, norm_zero, implies_true, and_true]
    refine ⟨fun _ _ => mul_nonneg k0 (pathMean_nonneg _), hW, hW0,
      fun t y ht => hS0 t (by linarith) y, fun V hVt => (hV' V hVt).trans ?_⟩
    have h5 := hwt.isCompactPath.abs_integral_inner_le he hVt.isCompactPath
    have h6 := pathMean_nonneg (e := e) V
    have h7 := pathMean_nonneg (e := e) (pathHessian he u 1 A φ V)
    have h8 : K * (ρ * |∫ p : ℝ × Y, ⟪w p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))|) / c ≤
        pathMean e V / 4 := by
      rw [lt_div_iff₀ (by positivity)] at h3
      rw [div_le_iff₀ hc0]
      have h9 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hK.le hρ0.le)
      have h10 := mul_le_mul_of_nonneg_right h3.le h6
      linarith
    have h9 : 0 ≤ K₂ * |(∫ p : ℝ × Y, ⟪clockField he b η p.1 p.2, V p.1 p.2⟫
        ∂(volume.prod (frameVolume e))) / pathMean e (clockField he b η)| :=
      mul_nonneg k0 (abs_nonneg _)
    linarith

/-- **Clocks fix the time** of the solutions near a curve, if their normal fields control the
kernel of the linearised equations. -/
theorem IsCurveSetting.exists_fixesTime {n : ℕ} {b : Fin n → ℝ → ℝ} {η : Fin n → Y → Fin 3 → ℝ}
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hbc : ∀ i, HasCompactSupport (b i))
    (hη : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η i))
    (hbη : ∀ i, tsupport (fun p : ℝ × Y => clockField he (b i) (η i) p.1 p.2) ⊆ interior Ω)
    (h0 : ∀ i, clockField he (b i) (η i) ≠ 0) (K : ℝ) :
    ∃ K' ρ₀ : ℝ, ∀ (ρ M : ℝ) (A φ : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ t y, ‖A t y‖ ≤ M ∧ ‖φ t y‖ ≤ M) →
      (∀ p ∈ Ω, ‖A p.1 p.2 - (vortexForm he u v g ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ 1 ∧
        ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ g ρ σ B p.1 p.2‖ ≤ 1) →
      (∀ U, IsTestField univ U → pathMean e U ≤ K * pathMean e (pathHessian he u (-1) A φ U)) →
      (∀ V, IsTestField univ V → pathMean e V ≤ K * (pathMean e (pathHessian he u 1 A φ V) +
        ‖fun i => ∫ p : ℝ × Y, ⟪unitMode he u v κ g σ d foot (clockNormal he u v σ (b i) (η i)) ρ
          p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))‖)) →
      ∃ U : Fin n → ℝ → Y → SpinorPair,
        (∀ i, IsTestField univ (U i) ∧ ∀ t y, (U i t y).fst.re = 0) ∧
        let W i t y := clockField he (b i) (η i) t y - pathHessian he u (-1) A φ (U i) t y
        (∀ i t y, ‖U i t y‖ ≤ K' * pathMean e (W i) ∧ (K' ≤ |t| → U i t y = 0)) ∧
          FixesTime he u K' A φ W := by
  obtain ⟨K₁, hK₁, hKK⟩ : ∃ K₁, 1 ≤ K₁ ∧ K ≤ K₁ := ⟨max 1 K, le_max_left _ _, le_max_right _ _⟩
  have hK0 : 0 < K₁ := by linarith
  choose K' ρ' hK' H using fun i => h.exists_mul_abs_le hg hκ hμ hm hμm hμσ hσ (hb i) (hbc i) (hη i)
    (hbη i) (h0 i) hK0
  obtain ⟨ρ₀, hρ₀⟩ := (finite_range ρ').bddAbove
  obtain ⟨K₂, hK₂⟩ := (finite_range K').bddAbove
  replace hK₂ (i : Fin n) : K' i ≤ |K₂| := (hK₂ (mem_range_self i)).trans (le_abs_self _)
  refine ⟨2 * K₁ + 1 + 2 * |K₂| + 1, ρ₀, fun ρ M A φ hρ hA hφ hM hAφ h1 h2 => ?_⟩
  choose U hU hU0 hU1 hW hW0 hW1 hV using fun i =>
    H i ρ A φ ((hρ₀ (mem_range_self i)).trans hρ) hA hφ hAφ
  have hK3 := abs_nonneg K₂
  refine ⟨U, fun i => ⟨hU i, hU0 i⟩, fun i t y => ⟨(hU1 i t y).1.trans
    (mul_le_mul_of_nonneg_right (by linarith [hK₂ i]) (pathMean_nonneg _)),
      fun ht => (hU1 i t y).2 (by linarith [hK₂ i])⟩, fixesTime_of_pathMean_le h.contMDiff_field
        h.field_ne_zero hA hφ hM (by linarith) hW hW0 (fun i t y ht => hW1 i t y
          (by linarith [hK₂ i])) (fun U hU => (h1 U hU).trans
            (mul_le_mul_of_nonneg_right (by linarith) (pathMean_nonneg _))) fun V hVt => ?_⟩
  have h3 := h2 V hVt
  have h4 := pathMean_nonneg (e := e) V
  have h5 := pathMean_nonneg (e := e) (pathHessian he u 1 A φ V)
  set N := ‖fun i => (∫ p : ℝ × Y, ⟪clockField he (b i) (η i) p.1 p.2 -
    pathHessian he u (-1) A φ (U i) p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))) /
      pathMean e fun t y => clockField he (b i) (η i) t y - pathHessian he u (-1) A φ (U i) t y‖
    with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  set I := fun i => ∫ p : ℝ × Y, ⟪unitMode he u v κ g σ d foot (clockNormal he u v σ (b i) (η i)) ρ
    p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))
  have h6 : ‖I‖ ≤ (|K₂| * N + (pathMean e V + pathMean e (pathHessian he u 1 A φ V)) / 2) / K₁ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [le_div_iff₀' hK0]
    refine (hV i V hVt).trans (add_le_add_left (mul_le_mul (hK₂ i) ?_ (abs_nonneg _) hK3) _)
    exact norm_le_pi_norm (fun i => (∫ p : ℝ × Y, ⟪clockField he (b i) (η i) p.1 p.2 -
      pathHessian he u (-1) A φ (U i) p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))) /
        pathMean e fun t y => clockField he (b i) (η i) t y -
          pathHessian he u (-1) A φ (U i) t y) i
  rw [le_div_iff₀' hK0] at h6
  have h7 := mul_le_mul_of_nonneg_right hKK (add_nonneg h5 (norm_nonneg I))
  nlinarith [mul_nonneg hK0.le hN0, mul_nonneg hK3 h5, mul_nonneg hK0.le h5]

end SeibergWitten.VortexSurface
