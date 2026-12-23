/-
Uniform estimates for the linearised Seiberg-Witten equations from those for slow and fast parts.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Estimates
import Canon.Lemmas.SeibergWitten.VortexSurface.LocalEstimates
import Canon.Lemmas.SeibergWitten.VortexSurface.Norms
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowPart
import Canon.Lemmas.SeibergWitten.VortexSurface.Sobolev
import Canon.Lemmas.SeibergWitten.VortexSurface.WeightedEstimate

/-!
# Estimates for slow and fast parts

The estimates for slow and fast parts hold for nearby fields and tangent planes as well. Those on
the sets of a cover imply the estimates on the product, and with one more bound these are the
uniform estimates of `VortexSurface.Estimates`.

## Main results

* `SeibergWitten.VortexSurface.HasLocalEstimates.isUniformlyOnto`: the uniform estimates.
* `SeibergWitten.VortexSurface.HasLocalEstimates.of_cover`: estimates from those on a cover.
* `SeibergWitten.VortexSurface.HasSlowEstimates.exists_of_near`: nearby fields and planes.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

private theorem mul_add_le {K ρ a b x y : ℝ} (hK : 1 ≤ K) (hρ : 1 ≤ ρ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxa : x ≤ K * a) (hyb : y ≤ K * b + 4 * K * a) :
    K * (ρ * x * (x + y) + y ^ 2) ≤ 37 * K ^ 3 * (ρ * a * (a + b) + b ^ 2) := by
  have h1 : a ^ 2 ≤ ρ * a ^ 2 := le_mul_of_one_le_left (sq_nonneg a) hρ
  have h2 : 0 ≤ ρ * (a * b) := by positivity
  have h3 : ρ * a * (5 * a + b) + (b + 4 * a) ^ 2 ≤ 37 * (ρ * a * (a + b) + b ^ 2) := by
    nlinarith [sq_nonneg (b - 4 * a), sq_nonneg b]
  calc K * (ρ * x * (x + y) + y ^ 2)
      ≤ K * (ρ * (K * a) * (K * a + (K * b + 4 * K * a)) + (K * b + 4 * K * a) ^ 2) := by gcongr
    _ = K ^ 3 * (ρ * a * (5 * a + b) + (b + 4 * a) ^ 2) := by ring
    _ ≤ K ^ 3 * (37 * (ρ * a * (a + b) + b ^ 2)) := by gcongr
    _ = _ := by ring

/-- The last step for other planes: `p`, `q` are norms of a variation, with and without weight. -/
private theorem add_mul_le {K ρ a l b p q x y C₁ C₂ C₃ : ℝ} {N : ℕ} (hK : 1 ≤ K) (hρ : 1 ≤ ρ)
    (ha : 0 ≤ a) (hl : 0 ≤ l) (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h1 : ρ * b + p ≤ C₁ * K ^ N * (l + a)) (h2 : q ≤ C₂ * (l + K * ρ * a)) (h3 : x ≤ C₃ * p)
    (h4 : y ≤ C₃ * q) : K * (a + l) + K * (x + ρ⁻¹ * y) ≤
      (1 + |C₃| * |C₁| + |C₃| * |C₂|) * (K ^ (N + 2) * (a + l)) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have h5 : x ≤ |C₃| * (|C₁| * K ^ N * (l + a)) := by
    refine (h3.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hp)).trans
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    have h6 : C₁ * (K ^ N * (l + a)) ≤ |C₁| * (K ^ N * (l + a)) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    linarith [mul_nonneg hρ0.le hb]
  have h6 : ρ⁻¹ * y ≤ |C₃| * (|C₂| * (K * (l + a))) := by
    have h7 : y ≤ |C₃| * (|C₂| * (ρ * (K * (l + a)))) := by
      refine (h4.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hq)).trans
        (mul_le_mul_of_nonneg_left (h2.trans ((mul_le_mul_of_nonneg_right (le_abs_self _)
          (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)))) (abs_nonneg _))
      have h8 : l ≤ ρ * (K * l) := (le_mul_of_one_le_left hl hK).trans
        (le_mul_of_one_le_left (by positivity) hρ)
      linarith
    rw [inv_mul_le_iff₀ hρ0]
    linarith
  have h7 : K * (a + l) ≤ K ^ (N + 2) * (a + l) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simpa using pow_le_pow_right₀ hK (by omega : 1 ≤ N + 2)
  have h8 : K * (K ^ N * (l + a)) ≤ K ^ (N + 2) * (a + l) := by
    rw [← mul_assoc, ← pow_succ', add_comm l]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by omega)) (by positivity)
  have h9 : K * (K * (l + a)) ≤ K ^ (N + 2) * (a + l) := by
    rw [← mul_assoc, ← sq, add_comm l]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by omega)) (by positivity)
  have h10 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ |C₃| * |C₁|)
  have h11 := mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ |C₃| * |C₂|)
  have h12 := mul_le_mul_of_nonneg_left (add_le_add h5 h6) hK0
  linarith

/-- The last step for other planes, for the values of the linearised equations. -/
private theorem mul_le_of_le_add {K ρ a l b p x y C₁ : ℝ} {N : ℕ} (hK : 1 ≤ K) (hρ : 1 ≤ ρ)
    (ha : 0 ≤ a) (hl : 0 ≤ l) (hp : 0 ≤ p) (h1 : ρ * b + p ≤ C₁ * K ^ N * (l + a))
    (h2 : y ≤ x + K * (b + ρ⁻¹ * a)) (h3 : ρ * x ≤ K * (a + l)) :
    ρ * y ≤ (2 + |C₁|) * (K ^ (N + 2) * (a + l)) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have h4 : ρ * (x + K * (b + ρ⁻¹ * a)) = ρ * x + K * (ρ * b) + K * a := by
    field_simp
    ring
  have h5 : K * (a + l) ≤ K ^ (N + 2) * (a + l) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simpa using pow_le_pow_right₀ hK (by omega : 1 ≤ N + 2)
  have h6 : K * (K ^ N * (l + a)) ≤ K ^ (N + 2) * (a + l) := by
    rw [← mul_assoc, ← pow_succ', add_comm l]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by omega)) (by positivity)
  have h7 : ρ * b ≤ |C₁| * (K ^ N * (l + a)) := by
    have h8 : C₁ * (K ^ N * (l + a)) ≤ |C₁| * (K ^ N * (l + a)) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    linarith
  have h8 := mul_le_mul_of_nonneg_left h7 (by linarith : 0 ≤ K)
  have h9 := mul_le_mul_of_nonneg_left h6 (abs_nonneg C₁)
  have h10 := mul_nonneg (by linarith : 0 ≤ K) hl
  have h11 := mul_le_mul_of_nonneg_left h2 hρ0.le
  linarith

variable {Y : Type*} [TopologicalSpace Y] {v m : ℝ → Y → Fin 3 → ℝ}

/-- The slow parts of continuous functions with compact support. -/
theorem IsCompactPath.slowPart {n : Y → Fin 3 → ℝ} {V : ℝ → Y → SpinorPair} (hV : IsCompactPath V)
    (hv : Continuous fun p : ℝ × Y => v p.1 p.2) (hm : Continuous fun p : ℝ × Y => m p.1 p.2)
    (hn : Continuous n) : IsCompactPath (fun t y => slowPart (v t y) (m t y) (n y) (V t y)) ∧
      IsCompactPath fun t y => slowValue (v t y) (m t y) (n y) (V t y) := by
  have hn' := hn.comp (continuous_snd (X := ℝ))
  exact ⟨hV.of_eq_zero (continuous_slowPart hv hm hn' hV.1) fun t y h => by
      rw [h, (isLinearMap_slowPart _ _ _).map_zero],
    hV.of_eq_zero (continuous_slowValue hv hm hn' hV.1) fun t y h => by
      rw [h, (isLinearMap_slowValue _ _ _).map_zero]⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {K ρ θ : ℝ} {A φ : ℝ → Y → ℍ[ℝ]}

theorem hasLocalEstimates_self_iff {Ω : Set (ℝ × Y)} :
    HasLocalEstimates he u v m Ω K ρ ρ A φ ↔ HasSlowEstimates he u v m Ω K ρ A φ :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

/-- The estimates with a larger constant, for wider vortices. -/
theorem HasLocalEstimates.mono {Ω : Set (ℝ × Y)} {K' θ' : ℝ}
    (h : HasLocalEstimates he u v m Ω K ρ θ A φ) (hK : K ≤ K') (hρ : 0 ≤ ρ) (hθ : θ' ≤ θ) :
    HasLocalEstimates he u v m Ω K' ρ θ' A φ := by
  have h1 (s : ℝ) (V : ℝ → Y → SpinorPair) :
      0 ≤ pathMean e V + pathMean e (pathHessian he u s A φ V) :=
    add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)
  exact ⟨fun V hV => (h.pathFour_sq_le V hV).trans (mul_le_mul_of_nonneg_right hK
      (add_nonneg (mul_nonneg (mul_nonneg hρ (pathMean_nonneg V)) (h1 1 V)) (sq_nonneg _))),
    fun V hV => (h.pathFour_fast_le V hV).trans (mul_le_mul_of_nonneg_right hK (h1 1 V)),
    fun V hV => (mul_le_mul_of_nonneg_right hθ (pathMean_nonneg _)).trans
      ((h.pathMean_fast_le V hV).trans (mul_le_mul_of_nonneg_right hK (h1 (-1) V)))⟩

/-- The estimates with a larger constant. -/
theorem HasSlowEstimates.mono {Ω : Set (ℝ × Y)} {K' : ℝ} (h : HasSlowEstimates he u v m Ω K ρ A φ)
    (hK : K ≤ K') (hρ : 0 ≤ ρ) : HasSlowEstimates he u v m Ω K' ρ A φ :=
  hasLocalEstimates_self_iff.1 ((hasLocalEstimates_self_iff.2 h).mono hK hρ le_rfl)

variable [CompactSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : Continuous fun p : ℝ × Y => v p.1 p.2) (hm : Continuous fun p : ℝ × Y => m p.1 p.2)
  (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
  (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)

include hu hu0 hv hm

/-- **The uniform estimates** from those for slow and fast parts, and a bound for the adjoint. -/
theorem HasLocalEstimates.isUniformlyOnto (h : HasLocalEstimates he u v m Set.univ K ρ θ A φ)
    (hK : 1 ≤ K) (hρ : 1 ≤ ρ) (hθ : ρ ^ (1 / 4 : ℝ) ≤ θ) {τ : ℝ} (hτ : 2 * K ^ 2 ≤ ρ ^ τ)
    (hm1 : ∀ t y, m t y ⬝ᵥ m t y ≤ 1) (hU : ∀ U : ℝ → Y → SpinorPair, IsTestField Set.univ U →
      pathMean e U ≤ K * pathMean e (pathHessian he u (-1) A φ U)) :
    IsUniformlyOnto he u v m τ ρ (fun _ _ => 1) A φ := by
  have h0 : K ≤ ρ ^ τ := by nlinarith
  refine ⟨continuous_const, hm, fun _ _ => ⟨zero_le_one, le_rfl⟩, hm1, fun F U hF hU' => ?_,
    fun V hV => (h.pathFour_sq_le V hV).trans (mul_le_mul_of_nonneg_right h0 ?_), fun V hV => ?_⟩
  · have hn := (contMDiff_direction he u hu hu0).continuous
    have h1 := hF.isCompactPath
    have h2 := hU'.isCompactPath
    have h3 := (h1.slowPart hv hm hn).2
    have h4 := h2.sub (h2.slowPart hv hm hn).2
    have h5 (p : ℝ × Y) : ⟪F p.1 p.2, U p.1 p.2⟫ = ⟪slowValue (v p.1 p.2) (m p.1 p.2)
        (direction he u p.2) (F p.1 p.2), U p.1 p.2⟫ + ⟪F p.1 p.2, U p.1 p.2 -
          slowValue (v p.1 p.2) (m p.1 p.2) (direction he u p.2) (U p.1 p.2)⟫ := by
      rw [inner_slowValue, inner_sub_right, add_sub_cancel]
    simp only [one_smul]
    rw [integral_congr_ae (.of_forall h5), integral_add (h3.integrable_inner he h2)
      (h1.integrable_inner he h4)]
    refine (abs_add_le _ _).trans ((add_le_add (h3.abs_integral_inner_le he h2)
      (h1.abs_integral_inner_le he h4)).trans ?_)
    have h6 := h.pathMean_fast_le U hU'
    have h7 := hU U hU'
    have h8 : 1 ≤ θ * ρ ^ (-1 / 4 : ℝ) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hθ (by positivity))
      rw [← Real.rpow_add (by linarith)]
      norm_num
    have h9 := pathMean_nonneg (e := e) (pathHessian he u (-1) A φ U)
    have h10 := pathMean_nonneg (e := e) fun t y =>
      U t y - slowValue (v t y) (m t y) (direction he u y) (U t y)
    have h11 : 0 ≤ ρ ^ (-1 / 4 : ℝ) := by positivity
    generalize (pathMean e fun t y =>
      U t y - slowValue (v t y) (m t y) (direction he u y) (U t y)) = b at *
    generalize pathMean e (pathHessian he u (-1) A φ U) = c at *
    generalize ρ ^ (-1 / 4 : ℝ) = r at *
    have h12 : K * (pathMean e U + c) ≤ ρ ^ τ * c := by
      nlinarith [mul_le_mul_of_nonneg_left h7 (by linarith : 0 ≤ K),
        mul_le_mul_of_nonneg_right hτ h9, mul_nonneg (sub_nonneg.2 hK) h9]
    have h13 : b ≤ r * (ρ ^ τ * c) :=
      calc b ≤ θ * r * b := le_mul_of_one_le_left h10 h8
        _ = r * (θ * b) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (h6.trans h12) h11
    have h14 : pathMean e U ≤ ρ ^ τ * c := h7.trans (mul_le_mul_of_nonneg_right h0 h9)
    refine (add_le_add (mul_le_mul_of_nonneg_left h14 (pathMean_nonneg _))
      (mul_le_mul_of_nonneg_left h13 (pathMean_nonneg _))).trans_eq ?_
    ring
  · have h1 := pathMean_nonneg (e := e) V
    have h2 := pathMean_nonneg (e := e) (pathHessian he u 1 A φ V)
    positivity
  · have h1 : fastVariation he u v m (fun _ _ => 1) V = fun t y =>
        V t y - slowPart (v t y) (m t y) (direction he u y) (V t y) :=
      funext₂ fun t y => by rw [fastVariation, one_smul]
    rw [h1]
    exact (h.pathFour_fast_le V hV).trans (mul_le_mul_of_nonneg_right h0
      (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)))

/-- The uniform estimates for vortices of the same width everywhere. -/
theorem HasSlowEstimates.isUniformlyOnto (h : HasSlowEstimates he u v m Set.univ K ρ A φ)
    (hK : 1 ≤ K) (hρ : 1 ≤ ρ) {τ : ℝ} (hτ : 2 * K ^ 2 ≤ ρ ^ τ) (hm1 : ∀ t y, m t y ⬝ᵥ m t y ≤ 1)
    (hU : ∀ U : ℝ → Y → SpinorPair, IsTestField Set.univ U →
      pathMean e U ≤ K * pathMean e (pathHessian he u (-1) A φ U)) :
    IsUniformlyOnto he u v m τ ρ (fun _ _ => 1) A φ :=
  (hasLocalEstimates_self_iff.2 h).isUniformlyOnto hu hu0 hv hm hK hρ
    (Real.rpow_le_self_of_one_le hρ (by norm_num)) hτ hm1 hU

include hA hφ in
/-- **The estimates on the sets of a cover** imply those on the union. -/
theorem HasLocalEstimates.of_cover {ι : Type*} [Fintype ι] {Ω' : Set (ℝ × Y)}
    {Ω : ι → Set (ℝ × Y)} {χ : ι → ℝ → Y → ℝ}
    (h : ∀ i, HasLocalEstimates he u v m (Ω i) K ρ θ A φ) (hK : 1 ≤ K) (hρ : 1 ≤ ρ) (hθ : 0 ≤ θ)
    (hχ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => χ i p.1 p.2) ∧
      tsupport (fun p : ℝ × Y => χ i p.1 p.2) ∩ Ω' ⊆ Ω i ∧
        ∀ t y j, |χ i t y| ≤ K ∧ |pathDeriv e (χ i) t y (unit j)| ≤ K)
    (hχ1 : ∀ t y, ∑ i, χ i t y = 1) :
    HasLocalEstimates he u v m Ω' (37 * Fintype.card ι ^ 2 * K ^ 3) ρ θ A φ := by
  have hn := (contMDiff_direction he u hu hu0).continuous
  have h0 {V : ℝ → Y → SpinorPair} (hV : IsTestField Ω' V) (i : ι) :
      IsTestField (Ω i) fun t y => χ i t y • V t y :=
    ⟨(hχ i).1.smul hV.1, (hV.bilin (ContinuousLinearMap.lsmul ℝ ℝ).flip (hχ i).1).2.1,
      (Set.subset_inter (tsupport_smul_subset_left _ _)
        ((tsupport_smul_subset_right _ _).trans hV.2.2)).trans (hχ i).2.1⟩
  have h1 {V : ℝ → Y → SpinorPair} (hV : IsTestField Ω' V) (i : ι) :
      pathMean e (fun t y => χ i t y • V t y) ≤ K * pathMean e V :=
    hV.isCompactPath.pathMean_le_mul he (by linarith) fun t y => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((hχ i).2.2 t y 0).1 (norm_nonneg _)
  have h2 {V : ℝ → Y → SpinorPair} (hV : IsTestField Ω' V) {s : ℝ} (hs : s = 1 ∨ s = -1)
      (i : ι) := pathMean_pathHessian_smul_le (he := he) hu hu0 hs (by linarith) hA hφ (hχ i).1 hV
        fun t y _ => ⟨((hχ i).2.2 t y 0).1, fun j => ((hχ i).2.2 t y j).2⟩
  have h3 (V : ℝ → Y → SpinorPair) : V = fun t y => ∑ i, χ i t y • V t y :=
    funext₂ fun t y => by rw [← Finset.sum_smul, hχ1, one_smul]
  have h4 {V : ℝ → Y → SpinorPair} (hV : IsTestField Ω' V) (i : ι) : IsCompactPath _ :=
    (h0 hV i).isCompactPath
  have h5 {V : ℝ → Y → SpinorPair} (hV : IsTestField Ω' V) {s : ℝ} (hs : s = 1 ∨ s = -1)
      {x : ι → ℝ} (hx : ∀ i, x i ≤ K * (pathMean e (fun t y => χ i t y • V t y) +
        pathMean e (pathHessian he u s A φ fun t y => χ i t y • V t y))) :
      ∑ i, x i ≤ 37 * Fintype.card ι ^ 2 * K ^ 3 *
        (pathMean e V + pathMean e (pathHessian he u s A φ V)) := by
    have ha := pathMean_nonneg (e := e) V
    have hb := pathMean_nonneg (e := e) (pathHessian he u s A φ V)
    have hc : (Fintype.card ι : ℝ) ≤ Fintype.card ι ^ 2 := mod_cast Nat.le_self_pow two_ne_zero _
    have h6 (i : ι) : x i ≤ 37 * K ^ 3 * (pathMean e V + pathMean e (pathHessian he u s A φ V)) :=
      calc x i ≤ K * (K * pathMean e V +
            (K * pathMean e (pathHessian he u s A φ V) + 4 * K * pathMean e V)) :=
            (hx i).trans (mul_le_mul_of_nonneg_left (add_le_add (h1 hV i) (h2 hV hs i))
              (by linarith))
        _ = K ^ 2 * (5 * pathMean e V + pathMean e (pathHessian he u s A φ V)) := by ring
        _ ≤ K ^ 3 * (37 * (pathMean e V + pathMean e (pathHessian he u s A φ V))) :=
            mul_le_mul (pow_le_pow_right₀ hK (by norm_num)) (by linarith) (by positivity)
              (by positivity)
        _ = _ := by ring
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => h6 i).trans ?_
    rw [nsmul_eq_mul, Finset.card_univ]
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)
  refine ⟨fun V hV => ?_, fun V hV => ?_, fun V hV => ?_⟩
  · have h6 (i : ι) := ((h i).pathFour_sq_le _ (h0 hV i)).trans (mul_add_le hK hρ
      (pathMean_nonneg _) (pathMean_nonneg _) (pathMean_nonneg _) (pathMean_nonneg _) (h1 hV i)
      (h2 hV (.inl rfl) i))
    have h7 := IsCompactPath.pathFour_sum_le he Finset.univ fun i _ => h4 hV i
    rw [← h3 V] at h7
    refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) h7 2).trans (sq_sum_le_card_mul_sum_sq.trans ?_)
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun i _ => h6 i)
      (Nat.cast_nonneg _)).trans_eq ?_
    rw [nsmul_eq_mul, Finset.card_univ]
    ring
  · have h6 : (fun t y => V t y - slowPart (v t y) (m t y) (direction he u y) (V t y)) =
        fun t y => ∑ i, (χ i t y • V t y -
          slowPart (v t y) (m t y) (direction he u y) (χ i t y • V t y)) := by
      funext t y
      simp only [(isLinearMap_slowPart _ _ _).map_smul, ← smul_sub]
      rw [← Finset.sum_smul, hχ1, one_smul]
    rw [h6]
    exact (IsCompactPath.pathFour_sum_le he Finset.univ fun i _ =>
      (h4 hV i).sub ((h4 hV i).slowPart hv hm hn).1).trans
        (h5 hV (.inl rfl) fun i => (h i).pathFour_fast_le _ (h0 hV i))
  · have h6 : (fun t y => V t y - slowValue (v t y) (m t y) (direction he u y) (V t y)) =
        fun t y => ∑ i, (χ i t y • V t y -
          slowValue (v t y) (m t y) (direction he u y) (χ i t y • V t y)) := by
      funext t y
      simp only [(isLinearMap_slowValue _ _ _).map_smul, ← smul_sub]
      rw [← Finset.sum_smul, hχ1, one_smul]
    rw [h6]
    refine (mul_le_mul_of_nonneg_left (IsCompactPath.pathMean_sum_le he Finset.univ fun i _ =>
      (h4 hV i).sub ((h4 hV i).slowPart hv hm hn).2) hθ).trans ?_
    rw [Finset.mul_sum]
    exact h5 hV (.inr rfl) fun i => (h i).pathMean_fast_le _ (h0 hV i)

include hA hφ in
/-- The estimates on the sets of a cover, for vortices of the same width everywhere. -/
theorem HasSlowEstimates.of_cover {ι : Type*} [Fintype ι] {Ω' : Set (ℝ × Y)}
    {Ω : ι → Set (ℝ × Y)} {χ : ι → ℝ → Y → ℝ} (h : ∀ i, HasSlowEstimates he u v m (Ω i) K ρ A φ)
    (hK : 1 ≤ K) (hρ : 1 ≤ ρ) (hχ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × Y => χ i p.1 p.2) ∧ tsupport (fun p : ℝ × Y => χ i p.1 p.2) ∩ Ω' ⊆ Ω i ∧
        ∀ t y j, |χ i t y| ≤ K ∧ |pathDeriv e (χ i) t y (unit j)| ≤ K)
    (hχ1 : ∀ t y, ∑ i, χ i t y = 1) :
    HasSlowEstimates he u v m Ω' (37 * Fintype.card ι ^ 2 * K ^ 3) ρ A φ :=
  hasLocalEstimates_self_iff.1 (.of_cover hu hu0 hv hm hA hφ
    (fun i => hasLocalEstimates_self_iff.2 (h i)) hK hρ (zero_le_one.trans hρ) hχ hχ1)

omit hm in
/-- **The estimates for nearby fields and planes.** -/
theorem HasSlowEstimates.exists_of_near [T2Space Y] (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) :
    ∃ (C : ℝ) (N : ℕ), ∀ (K ρ : ℝ) (Ω : Set (ℝ × Y)) (m m' : ℝ → Y → Fin 3 → ℝ)
      (A φ A' φ' : ℝ → Y → ℍ[ℝ]) (w : ℝ → Y → ℝ), 1 ≤ K → 1 ≤ ρ →
      Continuous (fun p : ℝ × Y => m p.1 p.2) → Continuous (fun p : ℝ × Y => m' p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A' p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ' p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => w p.1 p.2) →
      (∀ t y, (t, y) ∈ Ω → ‖A t y‖ ≤ K * ρ ∧ ‖φ t y‖ ≤ K * ρ ∧ ‖A' t y - A t y‖ ≤ K ∧
        ‖φ' t y - φ t y‖ ≤ K ∧ ‖m' t y - m t y‖ ≤ K * (|w t y| + ρ⁻¹)) →
      IsMassiveWeight he u Ω K ρ A φ w → HasSlowEstimates he u v m Ω K ρ A φ →
        HasSlowEstimates he u v m' Ω (C * K ^ N) ρ A' φ' := by
  obtain ⟨C₁, N, h1⟩ := IsMassiveWeight.exists_pathMeanOne_le (he := he) hu hu0
  obtain ⟨C₂, h2⟩ := VortexSurface.exists_pathMeanOne_le (he := he) hu hu0
  obtain ⟨C₃, h3⟩ := exists_pathFour_le he SpinorPair
  refine ⟨37 + 3 * (3 + |C₁| + |C₃| * |C₁| + |C₃| * |C₂|), N + 3,
    fun K ρ Ω m m' A φ A' φ' w hK hρ hm hm' hA hφ hA' hφ' hw hΩ hwm h => ?_⟩
  have hn := (contMDiff_direction he u hu hu0).continuous
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have h0 {V : ℝ → Y → SpinorPair} (hV : IsTestField Ω V) {t : ℝ} {y : Y} (hy : V t y ≠ 0) :=
    hΩ t y (hV.2.2 (subset_tsupport _ hy))
  -- the linearised equations at the two fields
  have h4 {V : ℝ → Y → SpinorPair} (hV : IsTestField Ω V) {s : ℝ} (hs : s = 1 ∨ s = -1) :
      pathMean e (pathHessian he u s A φ V) ≤
        1 * pathMean e (pathHessian he u s A' φ' V) + 2 * K * pathMean e V := by
    refine (hV.pathHessian (he := he) hu hu0 hA' hφ' s).pathMean_le_add he hV zero_le_one
      (by linarith) fun t y => ?_
    rw [pathHessian_eq_add A' φ' A φ, one_mul]
    refine (norm_add_le _ _).trans
      (add_le_add le_rfl ((norm_fieldTerm_le hs (hn1 y) _ _ _).trans ?_))
    rcases eq_or_ne (V t y) 0 with hy | hy
    · simp [hy]
    · obtain ⟨-, -, h5, h6, -⟩ := h0 hV hy
      rw [norm_sub_rev] at h5 h6
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  -- the terms with the planes
  have h5 {V : ℝ → Y → SpinorPair} (hV : IsTestField Ω V) {F G : ℝ → Y → SpinorPair}
      (hF : IsCompactPath F) (hG : ∀ t y, ‖G t y‖ ≤ ‖F t y‖ + ‖m' t y - m t y‖ * ‖V t y‖) :
      pathMean e G ≤ pathMean e F + K * (pathMean e (fun t y => w t y • V t y) +
        ρ⁻¹ * pathMean e V) ∧ pathFour e G ≤ pathFour e F +
          K * (pathFour e (fun t y => w t y • V t y) + ρ⁻¹ * pathFour e V) := by
    have hρ0 : 0 ≤ ρ⁻¹ := inv_nonneg.2 (by linarith)
    have hwV : IsCompactPath fun t y => w t y • V t y :=
      hV.isCompactPath.of_eq_zero (hw.continuous.smul hV.1.continuous) fun t y h => by
        rw [h, smul_zero]
    have hH : IsCompactPath fun t y => ‖w t y • V t y‖ + ρ⁻¹ * ‖V t y‖ :=
      hV.isCompactPath.of_eq_zero (hwV.1.norm.add (continuous_const.mul hV.1.continuous.norm))
        fun t y h => by simp [h]
    have h6 := hF.norm_le_add he hH zero_le_one (by linarith : 0 ≤ K) (h := G) fun t y => by
      refine (hG t y).trans (add_le_add (one_mul _).ge ?_)
      rcases eq_or_ne (V t y) 0 with hy | hy
      · simp [hy]
      · rw [Real.norm_of_nonneg (by positivity), norm_smul, Real.norm_eq_abs, ← add_mul,
          ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (h0 hV hy).2.2.2.2 (norm_nonneg _)
    have h7 := hwV.norm_le_add he hV.isCompactPath zero_le_one hρ0
      (h := fun t y => ‖w t y • V t y‖ + ρ⁻¹ * ‖V t y‖) fun t y => by
        rw [Real.norm_of_nonneg (by positivity), one_mul]
    simp only [one_mul] at h6 h7
    exact ⟨h6.1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h7.1 (by linarith))),
      h6.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h7.2 (by linarith)))⟩
  -- the constants
  have hK1 : K ^ 1 ≤ K ^ (N + 2) := pow_le_pow_right₀ hK (by omega)
  have hK2 : K ^ 2 ≤ K ^ (N + 2) := pow_le_pow_right₀ hK (by omega)
  have hKN : K ^ (N + 1) ≤ K ^ (N + 2) := pow_le_pow_right₀ hK (by omega)
  have hC : 0 ≤ |C₃| * |C₁| := by positivity
  have hC' : 0 ≤ |C₃| * |C₂| := by positivity
  have h6 {a l l' B x : ℝ} (ha : 0 ≤ a) (hl' : 0 ≤ l') (hl : l ≤ 1 * l' + 2 * K * a) (hB : 0 ≤ B)
      (hB' : B ≤ 3 + |C₁| + |C₃| * |C₁| + |C₃| * |C₂|) (hx : x ≤ B * (K ^ (N + 2) * (a + l))) :
      x ≤ (37 + 3 * (3 + |C₁| + |C₃| * |C₁| + |C₃| * |C₂|)) * K ^ (N + 3) * (a + l') := by
    have h7 : a + l ≤ K * (3 * (a + l')) := by
      linarith [mul_le_mul_of_nonneg_right hK ha, mul_le_mul_of_nonneg_right hK hl']
    calc x ≤ B * (K ^ (N + 2) * (K * (3 * (a + l')))) := hx.trans (by gcongr)
      _ = 3 * B * K ^ (N + 3) * (a + l') := by ring
      _ ≤ _ := by gcongr; linarith
  have h7 (V P P' : SpinorPair) {x : ℝ} (hP : ‖P' - P‖ ≤ x) : ‖V - P'‖ ≤ ‖V - P‖ + x :=
    (norm_sub_le_norm_sub_add_norm_sub V P P').trans
      (add_le_add le_rfl ((norm_sub_rev P P').trans_le hP))
  have h8 (V : ℝ → Y → SpinorPair) : 0 ≤ pathMeanOne e V :=
    add_nonneg (pathMean_nonneg _) (Finset.sum_nonneg fun _ _ => pathMean_nonneg _)
  refine ⟨fun V hV => ?_, fun V hV => ?_, fun U hU => ?_⟩
  · have h7 := h4 hV (.inl rfl)
    have h8 := pathMean_nonneg (e := e) V
    have h9 := pathMean_nonneg (e := e) (pathHessian he u 1 A' φ' V)
    refine (h.pathFour_sq_le V hV).trans ((mul_add_le hK hρ h8 h9 h8 (pathMean_nonneg _)
      (le_mul_of_one_le_left h8 hK) ?_).trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    · linarith [mul_le_mul_of_nonneg_right hK h9, mul_nonneg (zero_le_one.trans hK) h8]
    · exact mul_le_mul (by linarith [abs_nonneg C₁]) (pow_le_pow_right₀ hK (by omega))
        (by positivity) (by positivity)
  · refine h6 (pathMean_nonneg V) (pathMean_nonneg _) (h4 hV (.inl rfl))
      (B := 1 + |C₃| * |C₁| + |C₃| * |C₂|) (by positivity) (by linarith [abs_nonneg C₁]) ?_
    refine (h5 hV (hV.isCompactPath.sub (hV.isCompactPath.slowPart hv hm hn).1)
      fun t y => h7 _ _ _ (norm_slowPart_sub_le (hv1 t y) _ _)).2.trans ?_
    exact (add_le_add (h.pathFour_fast_le V hV) le_rfl).trans (add_mul_le hK hρ
      (pathMean_nonneg _) (pathMean_nonneg _) (pathMean_nonneg _) (h8 _) (h8 _)
      (h1 K ρ 1 Ω A φ w V hK hρ (.inl rfl) hA hφ hw
        (fun t y hp => ⟨(hΩ t y hp).1, (hΩ t y hp).2.1⟩) hwm hV)
      (h2 (K * ρ) 1 Ω A φ V (one_le_mul_of_one_le_of_one_le hK hρ) (.inl rfl) hA hφ
        (fun t y hp => ⟨(hΩ t y hp).1, (hΩ t y hp).2.1⟩) hV)
      (h3 _ (IsTestField.bilin (ContinuousLinearMap.lsmul ℝ ℝ).flip
        ⟨hV.1, hV.2.1, Set.subset_univ _⟩ hw)) (h3 V ⟨hV.1, hV.2.1, Set.subset_univ _⟩))
  · refine h6 (pathMean_nonneg U) (pathMean_nonneg _) (h4 hU (.inr rfl))
      (B := 2 + |C₁|) (by positivity) (by linarith) ?_
    exact mul_le_of_le_add hK hρ (pathMean_nonneg _) (pathMean_nonneg _) (h8 _)
      (h1 K ρ (-1) Ω A φ w U hK hρ (.inr rfl) hA hφ hw
        (fun t y hp => ⟨(hΩ t y hp).1, (hΩ t y hp).2.1⟩) hwm hU)
      (h5 hU (hU.isCompactPath.sub (hU.isCompactPath.slowPart hv hm hn).2)
        fun t y => h7 _ _ _ (norm_slowValue_sub_le (hn1 y) _ _)).1 (h.pathMean_fast_le U hU)

end SeibergWitten.VortexSurface
