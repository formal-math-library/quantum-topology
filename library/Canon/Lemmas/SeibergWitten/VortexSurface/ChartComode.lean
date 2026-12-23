/-
The nearest modes of the second type on the normal discs of a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscMode

/-!
# The nearest modes on normal discs

On the normal discs of a holomorphic curve the formal adjoint of the linearised Seiberg-Witten
equations bounds the distance of a slow value from the modes of the second type. In coordinates the
spinors of the nearest modes are smooth along the curve.

## Main results

* `SeibergWitten.VortexSurface.HasDiscBounds.norm_modeValue_sub_comode_le`: the modes on a disc.
* `SeibergWitten.VortexSurface.exists_comode_chart`: the nearest modes in coordinates.
-/

open Complex Filter Manifold MeasureTheory Metric MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine Set
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m : ℝ → Y → Fin 3 → ℝ} {κ : ℝ} {g : ℂ → ℝ}
  {σ P B : ℝ → Y → ℍ[ℝ]} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- **The modes of the second type on a normal disc** are near those in the plane. -/
theorem HasDiscBounds.norm_modeValue_sub_comode_le {ρ C C₀ K δ : ℝ} {c : ℍ[ℝ]} {p q : ℝ × Y}
    (hC : HasDiscBounds he u v m σ R c C p q)
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hC₀ : HasRadialBounds g C₀ δ)
    (hK : HasFieldBounds he u v σ P B K) (hρ : 0 ≤ ρ) (hC0 : 0 ≤ C) (w : ℍ[ℝ]) :
    (1 + ρ * ‖σ p.1 p.2‖) ^ 3 * ‖modeValue κ g ρ ‖σ p.1 p.2‖ (comodeForm e (direction he u q.2) σ
      q.1 q.2 w) w - comode he u κ g ρ σ (fun _ _ => w) p.1 p.2‖ ≤
        √(κ / 2) * C₀ * (2 * (K + 1) * C) * ‖w‖ := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  have hC₀0 := hC₀.nonneg
  have h1 : ‖comodeForm e (direction he u q.2) σ q.1 q.2 w -
      comodeForm e (direction he u p.2) σ p.1 p.2 w‖ ≤ 2 * (K + 1) * (C * ‖σ p.1 p.2‖) * ‖w‖ := by
    have h2 := norm_sum_unit_mul_sub_le (hn1 q.2) (a := direction he u p.2)
      (D := fun k => pathDeriv e σ p.1 p.2 (unit k)) (D' := fun k => pathDeriv e σ q.1 q.2 (unit k))
      (M := K) hC.norm_direction_le
      (fun k => (hK.norm_deriv_le p.1 p.2 (unit k)).trans_eq (by rw [norm_unit, mul_one]))
      (fun k => (hC.norm_deriv_le (unit k)).trans_eq (by rw [norm_unit, mul_one])) w
    rw [comodeForm, comodeForm, ← smul_sub, norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num),
      norm_sub_rev]
    linarith
  have h2 := norm_modeValue_sub_le (κ := κ) hC₀ hρ (norm_nonneg (σ p.1 p.2))
    (comodeForm e (direction he u q.2) σ q.1 q.2 w)
    (comodeForm e (direction he u p.2) σ p.1 p.2 w) w w
  rw [sub_self, norm_zero, mul_zero, add_zero] at h2
  have h3 : comode he u κ g ρ σ (fun _ _ => w) p.1 p.2 = modeValue κ g ρ ‖σ p.1 p.2‖
      (comodeForm e (direction he u p.2) σ p.1 p.2 w) w := rfl
  rw [h3]
  have hr : 0 ≤ ‖σ p.1 p.2‖ := norm_nonneg _
  have h4 : 0 ≤ √(κ / 2) * C₀ * (2 * (K + 1) * C) * ‖w‖ := by positivity
  refine le_of_mul_le_mul_left ?_ (show 0 < 1 + ρ * ‖σ p.1 p.2‖ by positivity)
  rw [← mul_assoc, ← pow_succ']
  refine h2.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
    hρ).trans ?_)
  calc ρ * (√(κ / 2) * C₀ * (2 * (K + 1) * (C * ‖σ p.1 p.2‖) * ‖w‖)) =
        ρ * ‖σ p.1 p.2‖ * (√(κ / 2) * C₀ * (2 * (K + 1) * C) * ‖w‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h4

variable [T2Space Y] [CompactSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {d r K : ℝ} {Ω : Set (ℝ × Y)} {foot : ℝ × Y → ℝ × Y}
  (hσ : IsNormalSection he u v Ω σ P B) (hd : IsRetraction e σ d foot R)
  (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C * (‖R t y h‖ +
    ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
  (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω)
  (hg : IsProfile κ g) (hκ : 0 < κ) {d₁ : ℝ}
  (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => m p.1 p.2)
  (hml : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e m l t y‖ ≤ C)
  (hm1 : ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d₁ → m t y ⬝ᵥ m t y = 1)
  (hm2 : ∃ C, ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d₁ → ∀ w : ℍ[ℝ],
    imQ (v t y) * w = w * imQ (direction he u y) →
      ‖normalVector e σ t y w * imQ (m t y) - imQ (v t y) * normalVector e σ t y w‖ ≤
        C * ‖σ t y‖ * ‖w‖)

include hu hu0 hv hvl hv1 hσ hd hc hΩ hg hκ hm hml hm1 hm2

/-- **The nearest modes of the second type** in coordinates on the normal discs. -/
theorem exists_comode_chart (hK : 0 ≤ K) (hrd : r ≤ d) (hrd₁ : r ≤ d₁) {s : ℝ} (hs : 0 < s)
    (hsr : s < r) : ∃ C ρ₀ : ℝ, 0 ≤ C ∧ ∀ ρ, ρ₀ ≤ ρ →
    ∀ {c : ℍ[ℝ]} {A : ℝ → Y → ℂ} {V : Set (ℝ × Y)} {S : Set ℂ} {Φ : ℂ × ℂ → ℝ × Y},
    IsDiscChart he u v σ foot R r K c A V S Φ → ∀ U : ℝ → Y → SpinorPair,
    IsTestField (Ω ∩ {p | ‖σ p.1 p.2‖ < s}) U →
    (∀ t y, slowValue (v t y) (m t y) (direction he u y) (U t y) = U t y) →
    ∃ W : ℂ → ℍ[ℝ], ContDiffOn ℝ ∞ W S ∧ ∀ b ∈ S,
      (∀ a a' : ℍ[ℝ],
        imQ (v (Φ (b, 0)).1 (Φ (b, 0)).2) * a = a * imQ (direction he u (Φ (b, 0)).2) →
        imQ (v (Φ (b, 0)).1 (Φ (b, 0)).2) * a' = a' * imQ (direction he u (Φ (b, 0)).2) →
          ⟪W b, star (normalVector e σ (Φ (b, 0)).1 (Φ (b, 0)).2 a) * a'⟫ = 0) ∧
      ‖W b‖ ^ 2 ≤ C * ∫ z in Metric.ball 0 s, ‖U (Φ (b, z)).1 (Φ (b, z)).2‖ ^ 2 ∧
      ∫ z in Metric.ball 0 s, ρ ^ 2 * ‖U (Φ (b, z)).1 (Φ (b, z)).2 -
          comode he u κ g ρ σ (fun _ _ => W b) (Φ (b, z)).1 (Φ (b, z)).2‖ ^ 2 ≤
        ∫ z in Metric.ball 0 s, C * (‖pathHessian he u (-1) (vortexForm he u v g ρ P σ)
            (vortexSpinor κ g ρ σ B) U (Φ (b, z)).1 (Φ (b, z)).2‖ ^ 2 +
          ∑ i, ‖‖σ (Φ (b, z)).1 (Φ (b, z)).2‖ •
            pathDeriv e U (Φ (b, z)).1 (Φ (b, z)).2 (unit i)‖ ^ 2 +
          ρ ^ 2 * ‖‖σ (Φ (b, z)).1 (Φ (b, z)).2‖ • U (Φ (b, z)).1 (Φ (b, z)).2‖ ^ 2 +
          ‖U (Φ (b, z)).1 (Φ (b, z)).2‖ ^ 2) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 := fun y => dotProduct_direction_self he u (hu0 y)
  have hs1 (t : ℝ) (y : Y) (V : SpinorPair) : slowHalf (-1) (v t y) (m t y) (direction he u y) V =
      slowValue (v t y) (m t y) (direction he u y) V := if_neg (by norm_num)
  obtain ⟨C, N, hC0, hN, hC⟩ := exists_mode_disc hn hn1 hv hvl hv1 hm hml hσ hd hc hg hκ hK hrd
    hsr (.inr rfl)
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_hasDiscBounds hn hn1 hv hvl hv1 hm hml hσ hd hc
  obtain ⟨C₀, δ, hC₀⟩ := hg.exists_radialBounds hκ
  obtain ⟨K₀, hK₀⟩ := hσ.exists_fieldBounds hn hn1 hv hvl
  obtain ⟨D, hD⟩ : ∃ D, D = √(κ / 2) * C₀ * (2 * (K₀ + 1) * C₁) := ⟨_, rfl⟩
  refine ⟨C + C * D ^ 2 / N + 1 / N, 1, by positivity, fun ρ hρ {c A V S Φ} h U hU hUs => ?_⟩
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hU' : IsTestField {p | ‖σ p.1 p.2‖ < s} U := ⟨hU.1, hU.2.1, hU.2.2.trans inter_subset_right⟩
  obtain ⟨W, hWb, hW⟩ : ∃ W : ℂ → ℍ[ℝ], (∀ b q, Φ (b, 0) = q → nearSpinor κ g ρ N (m q.1 q.2)
      (direction he u q.2) (comodeForm e (direction he u q.2) σ q.1 q.2) (discFunction Φ r U b) =
        W b) ∧ ContDiffOn ℝ ∞ W S :=
    ⟨_, by rintro b _ rfl; rfl, h.contDiffOn_nearSpinor (N := N) hg hρ0 hn hn1 hv1 hm hσ
      (hs.trans hsr) hsr (F := fun t y => comodeForm e (direction he u y) σ t y)
        (fun k => contMDiff_comodeForm hn hσ.contMDiff
          (w := fun t y => betaPart (m t y) (direction he u y) (unit k))
            (contMDiff_betaPart (e := e) hm (m := fun _ => direction he u)
              (hn.comp contMDiff_snd) (unit k)).1) hU'⟩
  refine ⟨W, hW, fun b hb => ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, Φ (b, 0) = q := ⟨_, rfl⟩
  rw [hq]
  by_cases hqΩ : q ∈ Ω
  · obtain ⟨h0, hmν, τ, hτ⟩ := h.exists_isFlatFrame hn1 hv1 hσ (hs.trans hsr) hb hq hqΩ hrd₁ hm2
    have ha := imQ_mul_cutSection (he := he) (c := c) hn1 hv1 (t := q.1) (y := q.2)
    have hmq := hm1 q.1 q.2 hqΩ (by rw [h0, norm_zero]; exact (hs.trans hsr).trans_le hrd₁)
    have hG := h.integrableOn_slowDensity (κ := κ) (s := -1) hu hu0 hv hv1 hσ hg hρ0 hsr hU.1 hb
    obtain ⟨⟨k, hk⟩, h1, h2⟩ := hC hρ h hU' (fun t y => (hs1 t y _).trans (hUs t y)) hb hq hqΩ hmq
      hmν hG hτ (a := star τ * cutSection he u v c q.1 q.2)
      (by rw [norm_mul, norm_star, hτ.norm_base, hτ.norm_spinor, one_mul]) hmq
      (by rw [hτ.plane_mul_star hmν, ha, mul_assoc]) (isLinearMap_comodeForm _ _ _)
      (fun k z => by
        rw [hσ.comodeForm_eq hn hn1 hv hv1 h0 hqΩ ha hτ.norm_spinor hτ.norm_base hτ.inner_eq
          hτ.inner_mul_eq, (hτ.halfIsometry_apply _).2]
        exact hτ.flatComode_eq hg hρ0 k z) (hWb b q hq)
    have h3 := h2 (D := D * ‖W b‖)
      (X := fun z => comode he u κ g ρ σ (fun _ _ => W b) (Φ (b, z)).1 (Φ (b, z)).2) fun z hz => by
        have hzr : (b, z) ∈ S ×ˢ ball (0 : ℂ) r := ⟨hb, ball_subset_ball hsr.le hz⟩
        have h7 := (h.foot_eq hn1 hv1 hσ hd hrd hzr).trans hq
        have h8 := hC₁ c h.norm_eq_one (Φ (b, z)) ((h.bijOn.mapsTo hzr).1.trans_le hrd)
          (by rwa [h7])
        rw [h7] at h8
        have h9 := h8.norm_modeValue_sub_comode_le (κ := κ) hn1 hC₀ hK₀ hρ0.le hC₁0 (W b)
        rwa [h.norm_eq hn1 hv1 hσ hzr, ← hD] at h9
    have h4 : ∫ z in ball 0 s, ‖U (Φ (b, z)).1 (Φ (b, z)).2‖ ^ 2 ≤
        ∫ z in ball 0 s, slowDensity he u v κ g (-1) ρ P σ B U (Φ (b, z)) :=
      integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _) hG (.of_forall fun z =>
        le_add_of_nonneg_left (by positivity))
    have h5 : 0 ≤ ∫ z in ball 0 s, ‖U (Φ (b, z)).1 (Φ (b, z)).2‖ ^ 2 :=
      integral_nonneg fun z => sq_nonneg _
    rw [← le_div_iff₀' hN] at h1
    refine ⟨fun a a' ha1 ha2 => ?_, h1.trans ?_, h3.trans ?_⟩
    · have h6 : W b = star τ * (k.re • cutSection he u v c q.1 q.2 +
          k.im • (cutSection he u v c q.1 q.2 * imQ (direction he u q.2))) := by
        rw [hk, mul_add, mul_smul_comm, mul_smul_comm, mul_assoc]
      rw [h6]
      refine hσ.inner_star_normalVector_mul hn hn1 hv hv1 h0 hqΩ ha hτ.norm_spinor hτ.norm_base
        hτ.inner_eq hτ.inner_mul_eq ?_ ha1 ha2
      rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
        ← mul_assoc, ha]
    · rw [div_eq_inv_mul, ← one_div]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) h5
    · refine Eq.trans_ge (integral_const_mul (C + C * D ^ 2 / N + 1 / N) _) ?_
      have h6 := mul_le_mul_of_nonneg_left (h1.trans (div_le_div_of_nonneg_right h4 hN.le))
        (show 0 ≤ C * D ^ 2 by positivity)
      rw [mul_pow, ← mul_assoc]
      refine (add_le_add_right h6 _).trans ?_
      rw [add_mul, add_mul, mul_div_assoc', div_mul_eq_mul_div]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (h5.trans h4))
  · have h1 (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : U (Φ (b, z)).1 (Φ (b, z)).2 = 0 :=
      (h.eventually_eq_zero hn1 hv1 hσ (hs.trans hsr) hb hd hrd hΩ
        ⟨hU.1, hU.2.1, hU.2.2.trans inter_subset_left⟩ (hq ▸ hqΩ) hz).self_of_nhds
    have h2 : W b = 0 := by
      have h3 : discFunction Φ r U b = fun _ => 0 :=
        funext fun z => indicator_apply_eq_zero.2 (h1 z)
      rw [← hWb b q hq, h3]
      simp [nearSpinor]
    rw [h2]
    refine ⟨fun a a' _ _ => inner_zero_left _, ?_, ?_⟩
    · rw [norm_zero, zero_pow two_ne_zero]
      positivity
    · refine (setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_ball
        fun z hz => ?_).trans_le ?_
      · simp [h1 z (ball_subset_ball hsr.le hz), comode, modeValue]
      · rw [integral_zero]
        positivity

end SeibergWitten.VortexSurface
