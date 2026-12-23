/-
The nearest modes of the first type on the normal discs of a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeDerivative

/-!
# The nearest modes of the first type on normal discs

On the normal discs of a holomorphic curve the linearised Seiberg-Witten equations bound the
distance of a slow variation from the modes of the first type. In coordinates the spinors of the
nearest modes are smooth along the curve, with derivatives that are bounded in terms of those of the
variation. They depend only on the discs, not on the coordinates of the curve.

## Main definition

* `SeibergWitten.VortexSurface.modeForm`: the one-form of a mode in terms of its spinor.

## Main results

* `SeibergWitten.VortexSurface.HasDiscBounds.norm_modeValue_sub_mode_le`: the modes on a disc.
* `SeibergWitten.VortexSurface.exists_mode_chart`: the nearest modes in coordinates.
-/

open Complex Filter Manifold MeasureTheory Metric MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine Set
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The one-form of a mode of the first type in terms of its spinor. -/
def modeForm (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ)
    (σ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) (w : ℍ[ℝ]) : ℍ[ℝ] :=
  star (normalVector e σ t y w) * imQ (v t y)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The normal vectors are linear in the spinors. -/
theorem isLinearMap_normalVector (σ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) :
    IsLinearMap ℝ (normalVector e σ t y) := by
  refine ⟨fun a b => ?_, fun c a => ?_⟩
  · simp only [normalVector, inner_add_right, add_smul, Finset.sum_add_distrib]
  · simp only [normalVector, real_inner_smul_right, mul_smul, ← Finset.smul_sum]

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The one-form of a mode of the first type is linear in its spinor. -/
theorem isLinearMap_modeForm (v : ℝ → Y → Fin 3 → ℝ) (σ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) :
    IsLinearMap ℝ (modeForm e v σ t y) := by
  refine ⟨fun a b => ?_, fun c a => ?_⟩
  · rw [modeForm, (isLinearMap_normalVector σ t y).map_add, star_add, add_mul, modeForm, modeForm]
  · rw [modeForm, (isLinearMap_normalVector σ t y).map_smul, Quaternion.star_smul, smul_mul_assoc,
      modeForm]

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m : ℝ → Y → Fin 3 → ℝ} {κ : ℝ} {g : ℂ → ℝ}
  {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- The spinors of the modes and their one-forms have bounded derivatives. -/
private theorem hasBoundedDerivs_modeForm [CompactSpace Y]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hv : HasBoundedDerivs e v)
    (hσ : HasBoundedDerivs e σ) (j : Fin 4) :
    HasBoundedDerivs e (fun t y => betaPart (-v t y) (direction he u y) (unit j)) ∧
    HasBoundedDerivs e
      fun t y => modeForm e v σ t y (betaPart (-v t y) (direction he u y) (unit j)) := by
  have h1 : ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) => betaPart (-q.1) q.2 (unit j) := by
    simp only [betaPart_neg]
    exact contDiff_alphaMap.clm_apply contDiff_const
  have h2 := hv.prodMk he (hasBoundedDerivs_const he hn)
  refine ⟨h2.comp he h1, ?_⟩
  have h3 : ContDiff ℝ ∞ fun q : (Fin 4 → ℍ[ℝ]) × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      star (∑ k, ⟪q.1 k, betaPart (-q.2.1) q.2.2 (unit j)⟫ • unit k) * imQ q.2.1 :=
    (starQuaternionCLM.contDiff.comp (ContDiff.sum fun k _ => (((contDiff_apply ℝ ℍ[ℝ] k).comp
      contDiff_fst).inner ℝ (h1.comp contDiff_snd)).smul contDiff_const)).mul
        (imQCLM.contDiff.comp contDiff_snd.fst)
  exact ((HasBoundedDerivs.pi he fun k => hσ.pathDeriv he k).prodMk he h2).comp he h3

/-- **The modes of the first type on a normal disc** are near those in the plane. -/
theorem HasDiscBounds.norm_modeValue_sub_mode_le {ρ C C₀ K δ : ℝ} {c w : ℍ[ℝ]} {p q : ℝ × Y}
    (hC : HasDiscBounds he u v m σ R c C p q)
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hC₀ : HasRadialBounds g C₀ δ) (hK : HasFieldBounds he u v σ P B K) (hρ : 0 ≤ ρ) (hC0 : 0 ≤ C)
    (hw : imQ (v q.1 q.2) * w = w * imQ (direction he u q.2)) :
    (1 + ρ * ‖σ p.1 p.2‖) ^ 3 * ‖modeValue κ g ρ ‖σ p.1 p.2‖ (modeForm e v σ q.1 q.2 w) w -
      mode v e κ g ρ σ (fun t y => alphaPart (v t y) (direction he u y) w) p.1 p.2‖ ≤
        (√(κ / 2) * C₀ * ((1 + 2 * K) * C) + C₀ ^ 2 * C) * ‖w‖ := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  have hC₀0 := hC₀.nonneg
  have hr : 0 ≤ ‖σ p.1 p.2‖ := norm_nonneg _
  obtain ⟨w', hw'⟩ : ∃ w', w' = alphaPart (v p.1 p.2) (direction he u p.2) w := ⟨_, rfl⟩
  have h1 : ‖w - w'‖ ≤ C * ‖σ p.1 p.2‖ * ‖w‖ := by
    have h2 : alphaPart (v q.1 q.2) (direction he u q.2) w = w := by
      rw [alphaPart, hw, mul_assoc, imQ_mul_self_of_dotProduct_self (hn1 q.2), mul_neg_one]
      module
    have h3 := (norm_betaPart_sub_le (a := v p.1 p.2) (a' := v q.1 q.2) (hn1 p.2) (hv1 q.1 q.2)
      (b' := direction he u q.2) w).2
    rw [h2, ← hw', norm_sub_rev] at h3
    have h4 := mul_le_mul_of_nonneg_right (add_le_add hC.norm_field_le hC.norm_direction_le)
      (norm_nonneg w)
    linarith
  have hx {x : ℍ[ℝ]} {M : ℝ} (hM : 0 ≤ M) (h : ⟪x, x⟫ ≤ M * ‖x‖) : ‖x‖ ≤ M := by
    rw [real_inner_self_eq_norm_mul_norm] at h
    rcases (norm_nonneg x).eq_or_lt with h5 | h5
    · rwa [← h5]
    · exact le_of_mul_le_mul_right h h5
  have h2 : ‖normalVector e σ q.1 q.2 w - normalVector e σ p.1 p.2 w‖ ≤
      C * ‖σ p.1 p.2‖ * ‖w‖ := by
    refine hx (by positivity) ?_
    generalize hX : normalVector e σ q.1 q.2 w - normalVector e σ p.1 p.2 w = x
    nth_rw 1 [← hX]
    rw [inner_sub_left, inner_normalVector, inner_normalVector, ← inner_sub_right, derivMap_apply,
      derivMap_apply]
    have h3 := hC.norm_deriv_le x
    rw [norm_sub_rev] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg w)
    linarith [real_inner_le_norm w (pathDeriv e σ q.1 q.2 x - pathDeriv e σ p.1 p.2 x)]
  have h3 (p : ℝ × Y) (w : ℍ[ℝ]) : ‖normalVector e σ p.1 p.2 w‖ ≤ K * ‖w‖ := by
    refine hx (by positivity) ?_
    rw [inner_normalVector, derivMap_apply]
    have h3 := mul_le_mul_of_nonneg_left (hK.norm_deriv_le p.1 p.2 (normalVector e σ p.1 p.2 w))
      (norm_nonneg w)
    linarith [real_inner_le_norm w (pathDeriv e σ p.1 p.2 (normalVector e σ p.1 p.2 w))]
  have h4 : ‖modeForm e v σ q.1 q.2 w - modeForm e v σ p.1 p.2 w'‖ ≤
      (1 + 2 * K) * C * ‖σ p.1 p.2‖ * ‖w‖ := by
    have h5 : modeForm e v σ q.1 q.2 w - modeForm e v σ p.1 p.2 w' =
        star (normalVector e σ q.1 q.2 w) * (imQ (v q.1 q.2) - imQ (v p.1 p.2)) +
          star (normalVector e σ q.1 q.2 w - normalVector e σ p.1 p.2 w +
            normalVector e σ p.1 p.2 (w - w')) * imQ (v p.1 p.2) := by
      have h6 := (isLinearMap_normalVector (e := e) σ p.1 p.2).map_sub w w'
      rw [modeForm, modeForm, h6, sub_add_sub_cancel, star_sub, mul_sub, sub_mul]
      abel
    have h6 := hC.norm_field_le
    rw [norm_sub_rev] at h6
    rw [h5]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_star, norm_star, norm_imQ (hv1 _ _), mul_one]
    have h7 := mul_le_mul (h3 q w) h6 (norm_nonneg _) (by positivity)
    have h8 := norm_add_le (normalVector e σ q.1 q.2 w - normalVector e σ p.1 p.2 w)
      (normalVector e σ p.1 p.2 (w - w'))
    have h9 := (h3 p (w - w')).trans (mul_le_mul_of_nonneg_left h1 hK0)
    linarith
  have h5 := norm_modeValue_sub_le (κ := κ) hC₀ hρ hr (modeForm e v σ q.1 q.2 w)
    (modeForm e v σ p.1 p.2 w') w w'
  have h6 : mode v e κ g ρ σ (fun t y => alphaPart (v t y) (direction he u y) w) p.1 p.2 =
      modeValue κ g ρ ‖σ p.1 p.2‖ (modeForm e v σ p.1 p.2 w') w' := by rw [hw']; rfl
  rw [h6]
  have h7 : 0 ≤ (√(κ / 2) * C₀ * ((1 + 2 * K) * C) + C₀ ^ 2 * C) * ‖w‖ := by positivity
  refine le_of_mul_le_mul_left ?_ (show 0 < 1 + ρ * ‖σ p.1 p.2‖ by positivity)
  rw [← mul_assoc, ← pow_succ']
  refine h5.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h4 (by positivity)) (mul_le_mul_of_nonneg_left h1 (by positivity)))
      hρ).trans ?_)
  calc ρ * (√(κ / 2) * C₀ * ((1 + 2 * K) * C * ‖σ p.1 p.2‖ * ‖w‖) +
        C₀ ^ 2 * (C * ‖σ p.1 p.2‖ * ‖w‖)) =
        ρ * ‖σ p.1 p.2‖ * ((√(κ / 2) * C₀ * ((1 + 2 * K) * C) + C₀ ^ 2 * C) * ‖w‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h7

/-- The derivative of a spinor in terms of its components. -/
private theorem norm_fderiv_sum_sq_le {f : Fin 4 → ℂ → ℝ} {b : ℂ} {N : ℝ} {M : Fin 4 → ℝ}
    (h : ∀ k, DifferentiableAt ℝ (f k) b ∧ ∀ x, fderiv ℝ (f k) b x ^ 2 ≤ M k * ‖x‖ ^ 2) :
    ‖fderiv ℝ (fun b => ∑ k, (f k b / N) • unit k) b‖ ^ 2 ≤ 4 * (∑ k, M k) / N ^ 2 := by
  have h1 : HasFDerivAt (fun b => ∑ k, (f k b / N) • unit k)
      (∑ k, (N⁻¹ • fderiv ℝ (f k) b).smulRight (unit k)) b := by
    simp only [div_eq_inv_mul]
    exact HasFDerivAt.fun_sum fun k _ => ((h k).1.hasFDerivAt.const_mul N⁻¹).smul_const (unit k)
  have hM (k : Fin 4) : 0 ≤ M k := by simpa using (sq_nonneg _).trans ((h k).2 1)
  have h2 : 0 ≤ 4 * (∑ k, M k) / N ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => hM k)) (sq_nonneg N)
  have h3 (x : ℂ) : ‖fderiv ℝ (fun b => ∑ k, (f k b / N) • unit k) b x‖ ≤
      √(4 * (∑ k, M k) / N ^ 2) * ‖x‖ := by
    have h3 : ‖fderiv ℝ (fun b => ∑ k, (f k b / N) • unit k) b x‖ ≤
        ∑ k, |N⁻¹ * fderiv ℝ (f k) b x| := by
      rw [h1.fderiv, sum_apply]
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => ?_)
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, norm_unit, mul_one]
      rfl
    have h4 : (∑ k, |N⁻¹ * fderiv ℝ (f k) b x|) ^ 2 ≤ 4 * ∑ k, |N⁻¹ * fderiv ℝ (f k) b x| ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun k => |N⁻¹ * fderiv ℝ (f k) b x|)
    refine abs_le_of_sq_le_sq' ((pow_le_pow_left₀ (norm_nonneg _) h3 2).trans (h4.trans ?_))
      (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt h2]
    simp only [sq_abs, mul_pow, ← Finset.mul_sum]
    have h5 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => (h k).2 x
    rw [← Finset.sum_mul] at h5
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 4 * N⁻¹ ^ 2 by positivity)
    rw [div_eq_mul_inv, ← inv_pow]
    linarith
  have h4 := ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) h3
  exact (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans_eq (Real.sq_sqrt h2)

variable [T2Space Y] [CompactSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B) (hg : IsProfile κ g)
  (hκ : 0 < κ) {d : ℝ} {foot : ℝ × Y → ℝ × Y} (hd : IsRetraction e σ d foot R)
  (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C * (‖R t y h‖ +
    ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
  (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω)
include hu hu0 hv hvl hv1 hσ hg hκ hd hc hΩ

/-- **The nearest modes of the first type** in coordinates on the normal discs. -/
theorem exists_mode_chart {d₁ : ℝ}
    (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => m p.1 p.2)
    (hml : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e m l t y‖ ≤ C)
    (hm1 : ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d₁ → m t y ⬝ᵥ m t y = 1)
    (hm2 : ∃ C, ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d₁ → ∀ w : ℍ[ℝ],
      imQ (v t y) * w = w * imQ (direction he u y) →
        ‖normalVector e σ t y w * imQ (m t y) - imQ (v t y) * normalVector e σ t y w‖ ≤
          C * ‖σ t y‖ * ‖w‖)
    {r s K : ℝ} (hK : 0 ≤ K) (hrd : r ≤ d) (hrd₁ : r ≤ d₁) (hs : 0 < s) (hsr : s < r) :
    ∃ C ρ₀ : ℝ, 0 ≤ C ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ U : ℝ → Y → SpinorPair,
    IsTestField (Ω ∩ {p | ‖σ p.1 p.2‖ < s}) U →
    (∀ t y, slowPart (v t y) (m t y) (direction he u y) (U t y) = U t y) →
    ∃ G : (ℂ → ℝ × Y) → ℍ[ℝ], (∀ f f', EqOn f f' (ball 0 s) → G f = G f') ∧
    ∀ {c : ℍ[ℝ]} {A : ℝ → Y → ℂ} {V : Set (ℝ × Y)} {S : Set ℂ} {Φ : ℂ × ℂ → ℝ × Y},
    IsDiscChart he u v σ foot R r K c A V S Φ →
    ∃ W : ℂ → ℍ[ℝ], (∀ b, W b = G fun z => Φ (b, z)) ∧ ContDiffOn ℝ ∞ W S ∧ ∀ b ∈ S,
      imQ (v (Φ (b, 0)).1 (Φ (b, 0)).2) * W b = W b * imQ (direction he u (Φ (b, 0)).2) ∧
      ‖W b‖ ^ 2 ≤ C * ∫ z in ball 0 s, ‖U (Φ (b, z)).1 (Φ (b, z)).2‖ ^ 2 ∧
      ‖fderiv ℝ W b‖ ^ 2 ≤ C * ∫ z in ball 0 s, (‖U (Φ (b, z)).1 (Φ (b, z)).2‖ ^ 2 +
        ∑ i, ‖planeDeriv e v m U i (Φ (b, z)).1 (Φ (b, z)).2‖ ^ 2 +
        ∑ i, ‖‖σ (Φ (b, z)).1 (Φ (b, z)).2‖ •
          pathDeriv e U (Φ (b, z)).1 (Φ (b, z)).2 (unit i)‖ ^ 2) ∧
      ∫ z in ball 0 s, ρ ^ 2 * ‖U (Φ (b, z)).1 (Φ (b, z)).2 - mode v e κ g ρ σ
          (fun t y => alphaPart (v t y) (direction he u y) (W b)) (Φ (b, z)).1 (Φ (b, z)).2‖ ^ 2 ≤
        ∫ z in ball 0 s, C * (‖pathHessian he u 1 (vortexForm he u v g ρ P σ)
            (vortexSpinor κ g ρ σ B) U (Φ (b, z)).1 (Φ (b, z)).2‖ ^ 2 +
          ∑ i, ‖‖σ (Φ (b, z)).1 (Φ (b, z)).2‖ •
            pathDeriv e U (Φ (b, z)).1 (Φ (b, z)).2 (unit i)‖ ^ 2 +
          ρ ^ 2 * ‖‖σ (Φ (b, z)).1 (Φ (b, z)).2‖ • U (Φ (b, z)).1 (Φ (b, z)).2‖ ^ 2 +
          ‖U (Φ (b, z)).1 (Φ (b, z)).2‖ ^ 2) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 := fun y => dotProduct_direction_self he u (hu0 y)
  have hr := hs.trans hsr
  have hs1 (t : ℝ) (y : Y) (V : SpinorPair) : slowHalf 1 (v t y) (m t y) (direction he u y) V =
      slowPart (v t y) (m t y) (direction he u y) V := if_pos one_pos
  obtain ⟨C, N, hC0, hN, hC⟩ := exists_mode_disc hn hn1 hv hvl hv1 hm hml hσ hd hc hg hκ hK hrd
    hsr (.inl rfl)
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_hasDiscBounds hn hn1 hv hvl hv1 hm hml hσ hd hc
  obtain ⟨C₀, δ, hC₀⟩ := hg.exists_radialBounds hκ
  obtain ⟨K₀, hK₀⟩ := hσ.exists_fieldBounds hn hn1 hv hvl
  have hF (k : Fin 4) := hasBoundedDerivs_modeForm (he := he) hn ⟨hv, hvl⟩
    ⟨hσ.contMDiff, fun l => (hσ.exists_norm_le l).imp fun _ h t y => (h t y).1⟩ k
  choose C₂ hC₂0 hC₂ using fun k => exists_sq_fderiv_integral_le hn hn1 hv hvl hv1 hσ hd hK hrd hm1
    hm2 hg hκ hm hr hsr hrd₁ (hF k).2 (hF k).1
  obtain ⟨D, hD⟩ : ∃ D, D = √(κ / 2) * C₀ * ((1 + 2 * K₀) * C₁) + C₀ ^ 2 * C₁ := ⟨_, rfl⟩
  refine ⟨C + C * D ^ 2 / N + 1 / N + 4 * (∑ k, C₂ k) / N ^ 2, 1, ?_,
    fun ρ hρ U hU hUs => ?_⟩
  · have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hC₂0 k
    positivity
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hU' : IsTestField {p | ‖σ p.1 p.2‖ < s} U := ⟨hU.1, hU.2.1, hU.2.2.trans inter_subset_right⟩
  refine ⟨fun f => nearSpinor κ g ρ N (-v (f 0).1 (f 0).2) (direction he u (f 0).2)
    (modeForm e v σ (f 0).1 (f 0).2) ((ball 0 s).indicator fun z => U (f z).1 (f z).2),
      fun f f' hf => ?_, fun {c A V S Φ} h => ?_⟩
  · have h1 : (ball (0 : ℂ) s).indicator (fun z => U (f z).1 (f z).2) =
        (ball (0 : ℂ) s).indicator fun z => U (f' z).1 (f' z).2 :=
      indicator_congr fun z hz => by rw [hf hz]
    simp only [h1, hf (mem_ball_self hs)]
  have hdisc {b : ℂ} (hb : b ∈ S) :
      (ball (0 : ℂ) s).indicator (fun z => U (Φ (b, z)).1 (Φ (b, z)).2) = discFunction Φ r U b := by
    funext z
    by_cases hz : z ∈ ball (0 : ℂ) s
    · rw [indicator_of_mem hz]
      exact (indicator_of_mem (ball_subset_ball hsr.le hz)
        fun z => U (Φ (b, z)).1 (Φ (b, z)).2).symm
    · exact (indicator_of_notMem hz _).trans (h.discFunction_eventuallyEq_zero hn1 hv1 hσ hsr hU'
        (x := (b, z)) hb (not_lt.1 fun h => hz (mem_ball_zero_iff.2 h))).self_of_nhds.symm
  obtain ⟨W, hWG, hWb⟩ : ∃ W : ℂ → ℍ[ℝ], (∀ b, W b = nearSpinor κ g ρ N
      (-v (Φ (b, 0)).1 (Φ (b, 0)).2) (direction he u (Φ (b, 0)).2)
      (modeForm e v σ (Φ (b, 0)).1 (Φ (b, 0)).2)
      ((ball 0 s).indicator fun z => U (Φ (b, z)).1 (Φ (b, z)).2)) ∧
    EqOn W (fun b => nearSpinor κ g ρ N (-v (Φ (b, 0)).1 (Φ (b, 0)).2)
      (direction he u (Φ (b, 0)).2) (modeForm e v σ (Φ (b, 0)).1 (Φ (b, 0)).2)
      (discFunction Φ r U b)) S :=
    ⟨_, fun b => rfl, fun b hb => by simp only [hdisc hb]⟩
  refine ⟨W, hWG, (h.contDiffOn_nearSpinor (m := fun t y => -v t y) hg hρ0 hn hn1 hv1 hv.neg hσ hr
    hsr (F := fun t y => modeForm e v σ t y) (fun k => (hF k).2.contMDiff) hU').congr hWb,
      fun b hb => ?_⟩
  have hC₃0 : 0 ≤ ∑ k, C₂ k := Finset.sum_nonneg fun k _ => hC₂0 k
  have hT : 0 ≤ ∫ z in ball 0 s, tangentDensity e v m σ U (Φ (b, z)) :=
    integral_nonneg fun z => tangentDensity_nonneg v m σ U _
  have hWd : ‖fderiv ℝ W b‖ ^ 2 ≤ (C + C * D ^ 2 / N + 1 / N + 4 * (∑ k, C₂ k) / N ^ 2) *
      ∫ z in ball 0 s, tangentDensity e v m σ U (Φ (b, z)) := by
    rw [(hWb.eventuallyEq_of_mem (h.isOpen_base.mem_nhds hb)).fderiv_eq]
    unfold nearSpinor
    refine (norm_fderiv_sum_sq_le fun k => hC₂ k hρ0 h hU hb fun b => rfl).trans ?_
    rw [← Finset.sum_mul, ← mul_assoc, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hT
  obtain ⟨q, hq⟩ : ∃ q, Φ (b, 0) = q := ⟨_, rfl⟩
  have hWq := hWb hb
  simp only [hq] at hWq
  rw [hq]
  have h4 : 0 ≤ ∫ z in ball 0 s, ‖U (Φ (b, z)).1 (Φ (b, z)).2‖ ^ 2 :=
    integral_nonneg fun z => sq_nonneg _
  by_cases hqΩ : q ∈ Ω
  · obtain ⟨h0, hmν, τ, hτ⟩ := h.exists_isFlatFrame hn1 hv1 hσ hr hb hq hqΩ hrd₁ hm2
    have ha := imQ_mul_cutSection (he := he) (c := c) hn1 hv1 (t := q.1) (y := q.2)
    have hmq := hm1 q.1 q.2 hqΩ (by rw [h0, norm_zero]; exact hr.trans_le hrd₁)
    have hG := h.integrableOn_slowDensity (κ := κ) (s := 1) hu hu0 hv hv1 hσ hg hρ0 hsr hU.1 hb
    obtain ⟨⟨k, hk⟩, h1, h2⟩ := hC hρ h hU' (fun t y => (hs1 t y _).trans (hUs t y)) hb hq hqΩ hmq
      hmν hG hτ (a := cutSection he u v c q.1 q.2) (n := -v q.1 q.2) hτ.norm_spinor (by simp [hv1])
      (by rw [← imQCLM_apply, map_neg, imQCLM_apply, neg_mul, ha])
      (isLinearMap_modeForm v σ q.1 q.2) (fun k z => by
        rw [(hτ.halfIsometry_apply _).1, modeForm, (isLinearMap_normalVector σ q.1 q.2).map_add,
          (isLinearMap_normalVector σ q.1 q.2).map_smul,
          (isLinearMap_normalVector σ q.1 q.2).map_smul,
          hσ.normalVector_mul_imQ hn hn1 hv hv1 h0 hqΩ ha, smul_neg, ← sub_eq_add_neg]
        exact hτ.flatMode_eq hg hρ0 k z) hWq.symm
    have hWn : imQ (v q.1 q.2) * W b = W b * imQ (direction he u q.2) := by
      rw [hk, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
        ← mul_assoc, ha]
    have h3 := h2 (D := D * ‖W b‖) (X := fun z => mode v e κ g ρ σ (fun t y => alphaPart (v t y)
      (direction he u y) (W b)) (Φ (b, z)).1 (Φ (b, z)).2) fun z hz => by
        have hzr : (b, z) ∈ S ×ˢ ball (0 : ℂ) r := ⟨hb, ball_subset_ball hsr.le hz⟩
        have h7 := (h.foot_eq hn1 hv1 hσ hd hrd hzr).trans hq
        have h8 := hC₁ c h.norm_eq_one (Φ (b, z)) ((h.bijOn.mapsTo hzr).1.trans_le hrd)
          (by rwa [h7])
        rw [h7] at h8
        have h9 := h8.norm_modeValue_sub_mode_le (κ := κ) hn1 hv1 hC₀ hK₀ hρ0.le hC₁0 hWn
        rwa [h.norm_eq hn1 hv1 hσ hzr, ← hD] at h9
    have h5 : ∫ z in ball 0 s, ‖U (Φ (b, z)).1 (Φ (b, z)).2‖ ^ 2 ≤
        ∫ z in ball 0 s, slowDensity he u v κ g 1 ρ P σ B U (Φ (b, z)) :=
      integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _) hG (.of_forall fun z =>
        le_add_of_nonneg_left (by positivity))
    rw [← le_div_iff₀' hN] at h1
    refine ⟨hWn, h1.trans ?_, hWd, h3.trans ?_⟩
    · rw [div_eq_inv_mul, ← one_div]
      refine mul_le_mul_of_nonneg_right ?_ h4
      rw [add_right_comm]
      exact le_add_of_nonneg_left (by positivity)
    · refine Eq.trans_ge (integral_const_mul _ _) ?_
      have h6 := mul_le_mul_of_nonneg_left (h1.trans (div_le_div_of_nonneg_right h5 hN.le))
        (show 0 ≤ C * D ^ 2 by positivity)
      rw [mul_pow, ← mul_assoc]
      refine (add_le_add_right h6 _).trans ?_
      rw [mul_div_assoc', ← div_mul_eq_mul_div, ← add_mul, add_assoc (C + _)]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (h4.trans h5)
  · have h1 (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : U (Φ (b, z)).1 (Φ (b, z)).2 = 0 :=
      (h.eventually_eq_zero hn1 hv1 hσ hr hb hd hrd hΩ
        ⟨hU.1, hU.2.1, hU.2.2.trans inter_subset_left⟩ (hq ▸ hqΩ) hz).self_of_nhds
    have h2 : W b = 0 := by
      have h3 : discFunction Φ r U b = fun _ => 0 :=
        funext fun z => indicator_apply_eq_zero.2 (h1 z)
      rw [hWq, h3]
      simp [nearSpinor]
    refine ⟨by rw [h2, mul_zero, zero_mul], ?_, hWd, ?_⟩
    · rw [h2, norm_zero, zero_pow two_ne_zero]
      positivity
    · refine (setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_ball
        fun z hz => ?_).trans_le ?_
      · have h3 (t : ℝ) (y : Y) : alphaPart (v t y) (direction he u y) 0 = 0 :=
          (alphaMap (v t y) (direction he u y)).map_zero
        simp [h1 z (ball_subset_ball hsr.le hz), mode, modeValue, h2, h3, normalVector]
      · rw [integral_zero]
        positivity

end SeibergWitten.VortexSurface
