/-
Slow values near a holomorphic curve and the modes of the second type.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartComode
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscCover
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeMap

/-!
# Slow values near modes of the second type

Near a holomorphic curve the formal adjoint of the linearised Seiberg-Witten equations bounds the
distance of a slow value from the modes of the second type. On the normal discs of a chart this is a
theorem of `VortexSurface.ChartComode`. With a partition of unity on the curve we get one mode for
the whole curve. Far from the curve it is exponentially small.

## Main results

* `SeibergWitten.VortexSurface.exists_norm_comode_sq_le`: the decay of the modes.
* `SeibergWitten.VortexSurface.exists_norm_sub_comode_le_of_slow`: the nearest mode.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m : ℝ → Y → Fin 3 → ℝ} {κ d : ℝ} {g : ℂ → ℝ}
  {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- The modes of the second type depend linearly on the spinor. -/
theorem isLinearMap_comode {ρ : ℝ} (t : ℝ) (y : Y) :
    IsLinearMap ℝ fun w => comode he u κ g ρ σ (fun _ _ => w) t y := by
  have h1 := isLinearMap_comodeForm (e := e) (σ := σ) (direction he u y) t y
  refine ⟨fun w w' => ?_, fun c w => ?_⟩
  · exact (congrArg (modeValue κ g ρ _ · _) (h1.map_add w w')).trans (modeValue_add _ _ _ _ _)
  · exact (congrArg (modeValue κ g ρ _ · _) (h1.map_smul c w)).trans (modeValue_smul _ _ _ _)

/-- The one-forms of the modes of the second type are bounded. -/
private theorem exists_norm_comodeForm_le (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hσ : IsNormalSection he u v Ω σ P B) :
    ∃ C, ∀ t y w, ‖comodeForm e (direction he u y) σ t y w‖ ≤ C * ‖w‖ ∧ ‖w‖ ≤ C * ‖w‖ := by
  choose M hM using fun k : Fin 4 => hσ.exists_norm_le [k]
  refine ⟨∑ k, M k + 1, fun t y w => ?_⟩
  have h0 : 0 ≤ ∑ k, M k := Finset.sum_nonneg fun k _ => (norm_nonneg _).trans (hM k t y).1
  have h1 : ‖∑ k, unit k * w * imQ (direction he u y) * star (pathDeriv e σ t y (unit k))‖ ≤
      (∑ k, M k) * ‖w‖ := by
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun k _ => ?_
    rw [norm_mul, norm_mul, norm_mul, norm_unit, one_mul, norm_imQ (hn1 y), mul_one, norm_star,
      mul_comm]
    exact mul_le_mul_of_nonneg_right (hM k t y).1 (norm_nonneg _)
  refine ⟨?_, le_mul_of_one_le_left (norm_nonneg w) (by linarith)⟩
  have h2 := (norm_im_le _).trans h1
  have h3 := norm_nonneg (∑ k, unit k * w * imQ (direction he u y) *
    star (pathDeriv e σ t y (unit k))).im
  rw [comodeForm, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos one_half_pos, add_mul]
  linarith [norm_nonneg w]

/-- **The modes of the second type decay exponentially.** -/
theorem exists_norm_comode_sq_le (hg : IsProfile κ g) (hκ : 0 < κ)
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hσ : IsNormalSection he u v Ω σ P B) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (ρ : ℝ) (w : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y), 0 ≤ ρ →
      ‖comode he u κ g ρ σ w t y‖ ^ 2 ≤
        C * ρ ^ 2 * Real.exp (-(c * (ρ * ‖σ t y‖))) * ‖w t y‖ ^ 2 := by
  obtain ⟨M, hM⟩ := exists_norm_comodeForm_le hn1 hσ
  obtain ⟨c, C, hc, hC, h⟩ := exists_norm_modeValue_sq_le hg hκ
  refine ⟨c, C * M ^ 2, hc, by positivity, fun ρ w t y hρ => ?_⟩
  refine (h hρ (norm_nonneg (σ t y)) (hM t y (w t y)).1 (hM t y (w t y)).2).trans_eq ?_
  ring

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **The nearest mode of the second type.** Near a holomorphic curve the formal adjoint bounds the
distance of a slow value from the modes of the second type. -/
theorem exists_norm_sub_comode_le_of_slow
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
    (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C *
      (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
    (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω)
    (hg : IsProfile κ g) (hκ : 0 < κ) {d₁ : ℝ} (hd₁ : 0 < d₁) (hd₁d : d₁ ≤ d)
    (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => m p.1 p.2)
    (hml : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e m l t y‖ ≤ C)
    (hm1 : ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d₁ → m t y ⬝ᵥ m t y = 1)
    (hm2 : ∃ C, ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d₁ → ∀ w : ℍ[ℝ],
      imQ (v t y) * w = w * imQ (direction he u y) →
        ‖normalVector e σ t y w * imQ (m t y) - imQ (v t y) * normalVector e σ t y w‖ ≤
          C * ‖σ t y‖ * ‖w‖) :
    ∃ C ρ₀ d₂ : ℝ, 0 < d₂ ∧ d₂ ≤ d₁ ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ V : ℝ → Y → SpinorPair,
      IsTestField (Ω ∩ {p | ‖σ p.1 p.2‖ < d₂}) V →
      (∀ t y, slowValue (v t y) (m t y) (direction he u y) (V t y) = V t y) →
      ∃ w : ℝ → Y → ℍ[ℝ], IsTestField univ w ∧ IsTestField Ω (spread σ d foot w) ∧
        IsConormal he u v σ w ∧
        ρ * pathMean e (fun t y => V t y - comode he u κ g ρ σ (spread σ d foot w) t y) ≤
          C * (pathMean e (pathHessian he u (-1) (vortexForm he u v g ρ P σ)
              (vortexSpinor κ g ρ σ B) V) +
            (∑ i, pathMean e fun t y => ‖σ t y‖ • pathDeriv e V t y (unit i)) +
            ρ * pathMean e (fun t y => ‖σ t y‖ • V t y) + pathMean e V) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hd0 := hd.pos
  obtain ⟨C₀, hC₀, h0⟩ := exists_norm_le_discMap hc
  obtain ⟨r, K, hr, hrd₁, hK, hchart⟩ := exists_isDiscChart hn hn1 hv hv1 (hd.mono hd₁ hd₁d) hC₀
    (fun p hp => h0 p (hp.trans_le hd₁d)) hvl hσ
  have hrd := hrd₁.trans hd₁d
  obtain ⟨s, hs, hsr, hsd⟩ : ∃ s, 0 < s ∧ s < r ∧ s ≤ d / 3 :=
    ⟨min (r / 2) (d / 3), by positivity, (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
  obtain ⟨C₁, ρ₁, hC₁, h1⟩ := exists_comode_chart hu hu0 hv hvl hv1 hσ hd hc hΩ hg hκ hm hml hm1
    hm2 hK hrd hrd₁ hs hsr
  obtain ⟨M, hM⟩ := exists_norm_comodeForm_le hn1 hσ
  obtain ⟨C₂, hC₂, h2⟩ := exists_modeMap hg hκ hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul
    (P := fun _ _ w => w)
    (fun t y => isLinearMap_comodeForm (e := e) (σ := σ) (direction he u y) t y)
    (fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
    (fun w => contMDiff_comodeForm (w := fun _ _ => w) hn hσ.contMDiff contMDiff_const)
    (fun w => contMDiff_const) hM hs
  obtain ⟨C₃, hC₃, h3⟩ := exists_pathMean_sub_le_of_isDiscCover (K := K) hn hn1 hv hvl hv1 hσ hd hc
    hΩ hrd hs hsr hsd hC₂ hC₁
  refine ⟨C₃, max 1 ρ₁, s, hs, hsr.le.trans hrd₁, fun ρ hρ V hV hVs => ?_⟩
  have hρ0 : 0 < ρ := zero_lt_one.trans_le ((le_max_left _ _).trans hρ)
  obtain ⟨T, hT, hTm, hTs⟩ := h2 ρ hρ0
  have hTw (w : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : comode he u κ g ρ σ w t y = T t y (w t y) := by
    rw [hTm]
    rfl
  obtain ⟨hA, hφ⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) hg hρ0 hn hn1 hv hv1 hσ.contMDiff
    hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul
  have hL := IsTestField.pathHessian (he := he) hu hu0 hA hφ hV (-1)
  -- charts
  obtain ⟨hZ, hZ0⟩ := hV.isCompact_foot hd hΩ (hsr.le.trans hrd)
  choose c hc1 hcv using fun q : ℝ × Y => exists_norm_eq_one_and_imQ_mul_eq (hv1 q.1 q.2) (hn1 q.2)
  obtain ⟨t, A, O, S, Φ, β, hβ, hβ1⟩ := exists_isDiscCover hn1 hv1 hσ hd hrd hr hZ hZ0 c fun q hq =>
    hchart q (hZ0 q hq).1 (hZ0 q hq).2 (c q) (hc1 q) (by
      rw [show alphaPart (v q.1 q.2) (direction he u q.2) (c q) = c q from
        (isProj_alphaMap (hv1 _ _) (hn1 _)).map_id _ (hcv q), sub_self, norm_zero]
      norm_num)
  choose W hW hWb using fun i => h1 ρ ((le_max_right _ _).trans hρ) (hβ.isDiscChart i) V hV hVs
  obtain ⟨h5, h6, h7⟩ := h3 hβ (T := T) (W := W) hρ0.le hV hL.isCompactPath hβ1 hT hTs hW
    fun i b hb => ⟨(hWb i b hb).2.1, by
      have h5 := (hWb i b hb).2.2
      simp only [hTw fun _ _ => W i b] at h5
      exact h5⟩
  refine ⟨_, hβ.isTestField_sum hW, h5, fun t' y h0 a b ha hb => ?_, ?_⟩
  · rw [sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [real_inner_smul_left]
    by_cases h8 : β i (t', y) = 0
    · rw [h8, zero_mul]
    · obtain ⟨h9, h10⟩ := (hβ.isDiscChart i).chart_eq hn1 hv1 hσ hd hrd hr
        (hβ.tsupport_subset i (subset_tsupport _ h8)).1 h0
      have h11 := (hWb i _ h9).1 a b
      rw [h10] at h11
      rw [h11 ha hb, mul_zero]
  · simp only [hTw]
    exact h7

end SeibergWitten.VortexSurface
