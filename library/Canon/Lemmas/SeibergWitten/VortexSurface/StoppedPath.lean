/-
Paths that come to rest, stopped at late times, and estimates for nearby unit fields.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ConstantField
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatParts
import Canon.Lemmas.SeibergWitten.VortexSurface.LocalMeans
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine

/-!
# Stopped paths

A path of functions that comes to rest becomes constant at late times after a small change. The
estimates for slow and fast parts and for small variations, which depend on a path of unit fields,
hold for nearby unit fields as well.

## Main results

* `SeibergWitten.VortexSurface.IsSteady.exists_stop`: stopped paths.
* `SeibergWitten.VortexSurface.HasLocalEstimates.exists_of_near_field`,
  `SeibergWitten.VortexSurface.exists_hasSmallSquares_of_near_field`: nearby unit fields.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The slow part of values for another field. -/
private theorem norm_slowValue_sub_slowValue_le {v v' n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1)
    (hv' : v' ⬝ᵥ v' = 1) (m : Fin 3 → ℝ) (V : SpinorPair) :
    ‖slowValue v' m n V - slowValue v m n V‖ ≤ 2 * ‖v' - v‖ * ‖V‖ := by
  have h1 : imQ v' - imQ v = imQ (v' - v) := (map_sub imQCLM v' v).symm
  have h2 : slowValue v' m n V - slowValue v m n V = WithLp.toLp 2
      ((1 / 2 : ℝ) • (imQ (v' - v) * V.fst * imQ v' + imQ v * V.fst * imQ (v' - v)), 0) := by
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ (sub_self _))
    change betaPart v' v' V.fst - betaPart v v V.fst = _
    rw [betaPart, betaPart, ← h1]
    noncomm_ring
    module
  have h3 := VortexLine.norm_imQ_le (a := v' - v)
  have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg V.fst)
  rw [h2, WithLp.norm_toLp_fst, norm_smul, Real.norm_of_nonneg one_half_pos.le]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) one_half_pos.le) ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_imQ hv, norm_imQ hv', mul_one, one_mul,
    mul_comm ‖V.fst‖]
  have h5 := mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ V) (norm_nonneg (v' - v))
  linarith

/-- Norms with exponent four, divided by `ρ`. -/
private theorem inv_mul_le {K ρ a b q : ℝ} (hρ : 1 ≤ ρ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : q ^ 2 ≤ K * (ρ * a * (a + b) + b ^ 2)) : ρ⁻¹ * q ≤ √|K| * (a + b) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  rw [inv_mul_le_iff₀ hρ0]
  have h1 : ρ * a * (a + b) + b ^ 2 ≤ (ρ * (a + b)) ^ 2 := by
    have h2 : ρ ≤ ρ ^ 2 := le_self_pow₀ hρ two_ne_zero
    nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ a * (a + b)),
      mul_le_mul_of_nonneg_right (one_le_pow₀ hρ : 1 ≤ ρ ^ 2) (by positivity : 0 ≤ b * (a + b)),
      mul_nonneg ha hb]
  refine (Real.le_sqrt_of_sq_le (h.trans (mul_le_mul (le_abs_self K) h1 (by positivity)
    (abs_nonneg K)))).trans_eq ?_
  rw [Real.sqrt_mul (abs_nonneg K), Real.sqrt_sq (by positivity)]
  ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- **A path that comes to rest** can be stopped at late times, with a small change. -/
theorem IsSteady.exists_stop {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℝ → Y → F} (hf : IsSteady e f) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ ρ : ℝ in atTop, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
      (∀ s ∈ ({-1, 1} : Set ℝ), ∀ t, ρ ^ τ ≤ t → ψ (s * t) = ψ (s * ρ ^ τ)) ∧
      ∀ t y, ‖f (ψ t) y - f t y‖ ≤ ρ⁻¹ := by
  obtain ⟨K, hK⟩ := exists_clock_stop hτ
  obtain ⟨δ, hδ, hb⟩ := hf.exists_velocity
  obtain ⟨C, hC⟩ := hb []
  filter_upwards [hK |C| δ hδ, eventually_ge_atTop 1, eventually_ge_atTop (2 * |C| / δ)] with ρ
    hψ hρ1 hρ2
  obtain ⟨ψ, hψ, h1, -, h2⟩ := hψ
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
  refine ⟨ψ, hψ, fun s hs t ht => ?_, fun t y => ?_⟩
  · have h3 : s = 1 ∨ s = -1 := hs.symm
    rw [h1 s h3 t ht, h1 s h3 _ le_rfl]
  · have h3 (t : ℝ) : DifferentiableAt ℝ (fun s => f s y) t :=
      (differentiableAt_and_mdifferentiableAt (hf.contMDiff.mdifferentiableAt (by simp) :
        MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) (fun p : ℝ × Y => f p.1 p.2) (t, y))).1
    refine (h2 h3 (fun t => ?_) t).1.trans ?_
    · have h4 := hC (t, y) trivial
      rw [pathDerivs, pathDeriv_unit_zero] at h4
      refine h4.trans (mul_le_mul_of_nonneg_right ((le_abs_self C).trans ?_) (Real.exp_pos _).le)
      exact le_mul_of_one_le_right (abs_nonneg C) (one_le_pow₀ hρ1)
    · rw [div_le_iff₀ (by positivity)]
      calc _ ≤ ρ := hρ2
        _ ≤ ρ ^ 2 := le_self_pow₀ hρ1 two_ne_zero
        _ = _ := by field_simp

variable [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} (hu : ContMDiff (𝓡 3)
    ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
  (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- Fast parts for a nearby unit field. -/
private theorem norm_fast_le {v v' m : ℝ → Y → Fin 3 → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hv : Continuous fun p : ℝ × Y => v p.1 p.2) (hm : Continuous fun p : ℝ × Y => m p.1 p.2)
    (h1 : ∀ t y, v t y ⬝ᵥ v t y = 1 ∧ v' t y ⬝ᵥ v' t y = 1 ∧ m t y ⬝ᵥ m t y ≤ 1)
    (h : ∀ t y, ‖v' t y - v t y‖ ≤ δ) {V : ℝ → Y → SpinorPair} (hV : IsCompactPath V) :
    pathFour e (fun t y => V t y - slowPart (v' t y) (m t y) (direction he u y) (V t y)) ≤
        pathFour e (fun t y => V t y - slowPart (v t y) (m t y) (direction he u y) (V t y)) +
          3 * δ * pathFour e V ∧
      pathMean e (fun t y => V t y - slowValue (v' t y) (m t y) (direction he u y) (V t y)) ≤
        pathMean e (fun t y => V t y - slowValue (v t y) (m t y) (direction he u y) (V t y)) +
          3 * δ * pathMean e V := by
  have hn := (contMDiff_direction he u hu hu0).continuous
  obtain ⟨h2, h3⟩ := hV.slowPart hv hm hn
  have h4 (t : ℝ) (y : Y) : ‖m t y‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one, sq]
    exact (Finset.single_le_sum (f := fun i => m t y i * m t y i) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ i)).trans (h1 t y).2.2
  have h5 := (hV.sub h2).norm_le_add he hV zero_le_one (by positivity : 0 ≤ 3 * δ)
    (h := fun t y => V t y - slowPart (v' t y) (m t y) (direction he u y) (V t y)) fun t y => by
      have h5 := norm_slowPart_sub_slowPart_le (v := v t y) (m := m t y)
        (dotProduct_direction_self he u (hu0 y)) (v' t y) (m t y) (V t y)
      rw [sub_self, norm_zero, zero_mul, zero_add] at h5
      have h6 := norm_sub_le_norm_sub_add_norm_sub (V t y)
        (slowPart (v t y) (m t y) (direction he u y) (V t y))
        (slowPart (v' t y) (m t y) (direction he u y) (V t y))
      rw [norm_sub_rev (slowPart (v t y) _ _ _)] at h6
      have h7 := mul_le_mul (h4 t y) (h t y) (norm_nonneg _) zero_le_one
      have h8 := mul_le_mul_of_nonneg_right (by linarith [h t y] :
        2 * (‖m t y‖ * ‖v' t y - v t y‖) + ‖v' t y - v t y‖ ≤ 3 * δ) (norm_nonneg (V t y))
      linarith
  have h6 := (hV.sub h3).norm_le_add he hV zero_le_one (by positivity : 0 ≤ 3 * δ)
    (h := fun t y => V t y - slowValue (v' t y) (m t y) (direction he u y) (V t y)) fun t y => by
      have h6 := norm_slowValue_sub_slowValue_le (n := direction he u y) (h1 t y).1 (h1 t y).2.1
        (m t y) (V t y)
      have h7 := norm_sub_le_norm_sub_add_norm_sub (V t y)
        (slowValue (v t y) (m t y) (direction he u y) (V t y))
        (slowValue (v' t y) (m t y) (direction he u y) (V t y))
      rw [norm_sub_rev (slowValue (v t y) _ _ _)] at h7
      have h8 := mul_le_mul_of_nonneg_right (by linarith [h t y] :
        2 * ‖v' t y - v t y‖ ≤ 3 * δ) (norm_nonneg (V t y))
      linarith
  rw [one_mul, one_mul] at h5 h6
  exact ⟨h5.2, h6.1⟩

/-- The local estimates for a nearby unit field. -/
theorem HasLocalEstimates.exists_of_near_field (K : ℝ) : ∃ C : ℝ,
    ∀ {v v' m : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)} {ρ θ : ℝ} {A φ : ℝ → Y → ℍ[ℝ]}, 1 ≤ ρ →
      0 ≤ θ → θ ≤ ρ → Continuous (fun p : ℝ × Y => v p.1 p.2) →
      Continuous (fun p : ℝ × Y => m p.1 p.2) →
      (∀ t y, v t y ⬝ᵥ v t y = 1 ∧ v' t y ⬝ᵥ v' t y = 1 ∧ m t y ⬝ᵥ m t y ≤ 1) →
      (∀ t y, ‖v' t y - v t y‖ ≤ ρ⁻¹) → HasLocalEstimates he u v m Ω K ρ θ A φ →
        HasLocalEstimates he u v' m Ω C ρ θ A φ := by
  refine ⟨|K| + 3 * √|K| + 3, fun {v v' m Ω ρ θ A φ} hρ hθ hθρ hv hm h1 h2 h => ?_⟩
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hK := (le_abs_self K).trans (by linarith [Real.sqrt_nonneg |K|] :
    |K| ≤ |K| + 3 * √|K| + 3)
  have h' := h.mono hK hρ0.le le_rfl
  refine ⟨h'.pathFour_sq_le, fun V hV => ?_, fun U hU => ?_⟩
  · have h3 := (norm_fast_le (he := he) hu hu0 (inv_nonneg.2 hρ0.le) hv hm h1 h2 hV.isCompactPath).1
    have h4 := h.pathFour_fast_le V hV
    have h5 := inv_mul_le hρ (pathMean_nonneg _) (pathMean_nonneg _) (h.pathFour_sq_le V hV)
    have h6 := add_nonneg (pathMean_nonneg (e := e) V)
      (pathMean_nonneg (e := e) (pathHessian he u 1 A φ V))
    have h7 := mul_le_mul_of_nonneg_right (le_abs_self K) h6
    linarith
  · have h3 := (norm_fast_le (he := he) hu hu0 (inv_nonneg.2 hρ0.le) hv hm h1 h2 hU.isCompactPath).2
    have h4 := h.pathMean_fast_le U hU
    have h5 := pathMean_nonneg (e := e) U
    have h6 := pathMean_nonneg (e := e) (pathHessian he u (-1) A φ U)
    have h7 := mul_le_mul_of_nonneg_right (le_abs_self K) (add_nonneg h5 h6)
    have h8 : θ * (3 * ρ⁻¹ * pathMean e U) ≤ 3 * pathMean e U := by
      have h9 : θ * ρ⁻¹ ≤ 1 := (mul_inv_le_iff₀ hρ0).2 (by rwa [one_mul])
      linarith [mul_le_mul_of_nonneg_right h9 h5]
    have h9 := mul_le_mul_of_nonneg_left h3 hθ
    have h10 := mul_nonneg (Real.sqrt_nonneg |K|) (add_nonneg h5 h6)
    linarith

/-- The estimate for small variations, for a nearby unit field. -/
theorem exists_hasSmallSquares_of_near_field [T2Space Y] : ∃ C : ℝ,
    ∀ {v v' m : ℝ → Y → Fin 3 → ℝ} {K τ ρ : ℝ} {Λ : ℝ → Y → ℝ} {A φ : ℝ → Y → ℍ[ℝ]}, 1 ≤ ρ →
      C ≤ ρ ^ τ → Continuous (fun p : ℝ × Y => v p.1 p.2) →
      Continuous (fun p : ℝ × Y => m p.1 p.2) →
      (∀ t y, v t y ⬝ᵥ v t y = 1 ∧ v' t y ⬝ᵥ v' t y = 1 ∧ m t y ⬝ᵥ m t y ≤ 1) →
      (∀ t y, ‖v' t y - v t y‖ ≤ ρ⁻¹) →
      HasSmallSquares he u v m K τ ρ (fun _ _ => 1) Λ A φ →
        HasSmallSquares he u v' m K (2 * τ) ρ (fun _ _ => 1) Λ A φ := by
  refine ⟨4, fun {v v' m K τ ρ Λ A φ} hρ hτ hv hm h1 h2 h b V δ R hb hb0 hV hδ hKδ hVΛ hR hR' hR2 =>
    ?_⟩
  obtain ⟨h3, h4, h5⟩ := h b V δ R hb hb0 hV hδ hKδ hVΛ hR hR' hR2
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hR0 : 0 ≤ R := (pathMean_nonneg _).trans hR
  have hτ0 : 0 ≤ τ := by
    by_contra hτ0
    linarith [Real.rpow_le_one_of_one_le_of_nonpos hρ (not_le.1 hτ0).le]
  have hbV := hb0.isCompactPath_smul hb.continuous hV.continuous
  refine ⟨h3.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hρ (by linarith)) hR0), ?_, h5⟩
  have h6 (v : ℝ → Y → Fin 3 → ℝ) : (fun t y => b t • fastVariation he u v m (fun _ _ => 1) V t y) =
      fun t y => b t • V t y - slowPart (v t y) (m t y) (direction he u y) (b t • V t y) := by
    funext t y
    rw [fastVariation, one_smul, smul_sub, (isLinearMap_slowPart _ _ _).map_smul]
  rw [h6] at h4 ⊢
  have h7 := (norm_fast_le (he := he) hu hu0 (inv_nonneg.2 hρ0.le) hv hm h1 h2 hbV).1
  have h8 : ρ⁻¹ * ρ ^ (1 / 2 + τ) ≤ ρ ^ τ := by
    rw [Real.rpow_add hρ0, ← mul_assoc]
    refine mul_le_of_le_one_left (by positivity) ((inv_mul_le_one₀ hρ0).2 ?_)
    exact Real.rpow_le_self_of_one_le hρ (by norm_num)
  have h9 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hρ0.le)
  have h10 := mul_le_mul_of_nonneg_right h8 hR0
  have h11 := mul_le_mul_of_nonneg_right hτ (mul_nonneg (by positivity : 0 ≤ ρ ^ τ) hR0)
  rw [two_mul, Real.rpow_add hρ0]
  linarith

end SeibergWitten.VortexSurface
