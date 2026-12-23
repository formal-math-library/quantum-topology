/-
Gauge transformations between static solutions near the same explicit pair.
-/
import Canon.Lemmas.SeibergWitten.LargeField.FrameEstimates
import Canon.Lemmas.SeibergWitten.VortexSurface.NearExplicit
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyMeans
import Canon.Lemmas.SeibergWitten.VortexSurface.StartPhases

/-!
# Phases between static solutions

Two static solutions with narrow vortices may be gauge equivalent, and over a part of the manifold
they may be near the same explicit pair. Then the gauge transformation is one over this part, up to
a small phase. The fractions of this phase change the solution by a field that is not large.

## Main results

* `SeibergWitten.VortexSurface.IsNearExplicit.exists_phase_of_isNearbyMean`,
  `SeibergWitten.VortexSurface.IsNearExplicit.exists_phase`: the phase.
-/

open Complex Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open FarTopology.InstantonClosed (contMDiff_frameDeriv')
open scoped ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **The phase between two static solutions.** The gauge transformation `w` carries the solution
`x₀ ρ` to another one, which is near an explicit pair in the mean. Over the open set `N` this is the
explicit pair of `x₀ ρ`. Then `w` is
the product of a small phase `ξ` and a gauge transformation that is one where `c` is not zero. The
same holds if `w` is multiplied by a gauge transformation `γ` of this kind. -/
theorem IsNearExplicit.exists_phase_of_isNearbyMean {w₀ : Y → Fin 3 → ℝ} {A₀ φ₀ : ℝ → Y → ℍ[ℝ]}
    {x₀ : ℝ → MonopoleFloer.Field Y} (h₀ : IsNearExplicit he u w₀ A₀ φ₀ x₀)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {c : Y → ℝ} {N : Set Y}
    (hN : IsOpen N) (hc : tsupport c ⊆ N) : ∃ C, ∀ᶠ ρ in atTop,
      ∀ {A φ : Y → ℍ[ℝ]} {V V₀ : Y → SpinorPair} {w γ : Y → ℂ} {δ : ℝ}, w ∈ gaugeGroup Y →
        γ ∈ gaugeGroup Y → (∀ y, c y ≠ 0 → γ y = 1) → (∀ y ∈ N, A y = A₀ ρ y ∧ φ y = φ₀ ρ y) →
        IsNearbyMean e (1 / 64) δ ρ A φ V (gaugeField he u w (x₀ ρ)) →
        IsNearbyEnd e (1 / 64) ρ (A₀ ρ) (φ₀ ρ) V₀ (x₀ ρ) →
        windowFour e (fun _ => V₀) 0 ≤ ρ ^ (1 / 64 - 1 / 2 : ℝ) →
      ∃ (k : Y → ℂ) (ξ : Y → ℝ), k ∈ gaugeGroup Y ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ ∧
        (∀ y, γ y * w y = exp (ξ y * I) * k y) ∧ (∀ y, c y ≠ 0 → k y = 1) ∧
        (∀ y, |ξ y| ≤ ρ ^ (-1 / 4 : ℝ)) ∧ ∀ z ∈ Icc (0 : ℝ) 1, ∃ W : Y → SpinorPair,
          ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ W ∧ (∀ y, ‖W y‖ ≤ C * (1 + ‖V y‖ + ‖V₀ y‖)) ∧
          let x := gaugeField he u (fun y => exp ((z * ξ y : ℝ) * I)) (x₀ ρ)
          (∀ y, A₀ ρ y - 2 * star (V₀ y + W y).fst = imQ (x.1 y)) ∧
            ∀ y, φ₀ ρ y + (V₀ y + W y).snd = x.2 y := by
  obtain ⟨K, τ₀, τ, -, -, -, h₀⟩ := h₀
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨C, ρ₀, H⟩ := exists_exp_mul_eq_of_isMovingStart he hn1 K (isClosed_tsupport c) hN hc
    (τ := 1 / 64) (τ' := 1 / 8) (by norm_num) (by norm_num) le_rfl
  refine ⟨3 * |C| + 1, ?_⟩
  filter_upwards [h₀, eventually_ge_atTop ρ₀, eventually_ge_atTop 1] with ρ h₀ hρ₀ hρ1
  obtain ⟨v, m, -, hS, -, -⟩ := h₀
  intro A φ V V₀ w γ δ hw hγ hγ1 hA hV hV₀ hV₀4
  obtain ⟨ξ, k, hξ, hk, hwk, hk1, hb⟩ := H (V₀ := V₀) (V₁ := V) (z₀ := x₀ ρ)
    (z₁ := gaugeField he u w (x₀ ρ)) hρ₀ hS (fun V' z' h => by
      rcases h with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      · exact ⟨hV₀.contMDiff.continuous, hV₀4, fun y _ => ⟨hV₀.form_eq y, hV₀.spinor_eq y⟩⟩
      · exact ⟨hV.contMDiff.continuous, hV.windowFour_le 0, fun y hy => by
          rw [← (hA y hy).1, ← (hA y hy).2]
          exact ⟨hV.form_eq y, hV.spinor_eq y⟩⟩) hw fun _ _ => ⟨rfl, rfl⟩
  have hξ1 (y : Y) : |ξ y| ≤ ρ ^ (-1 / 4 : ℝ) :=
    (hb y).1.trans (Real.rpow_le_rpow_of_exponent_le hρ1 (by norm_num))
  refine ⟨fun y => γ y * k y, ξ, mul_mem_gaugeGroup hγ hk, hξ, fun y => by rw [hwk, mul_left_comm],
    fun y hy => ?_, hξ1, fun z hz => ?_⟩
  · dsimp only
    rw [hγ1 y hy, hk1 y (subset_tsupport c hy), one_mul]
  -- the change of the solution
  have hzξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => z * ξ y := contMDiff_const.mul hξ
  have hz1 (y : Y) : |z * ξ y| ≤ |ξ y| := by
    rw [abs_mul, abs_of_nonneg hz.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hz.2
  have hx (y : Y) : (x₀ ρ).2 y = φ₀ ρ y + (V₀ y).snd := (hV₀.spinor_eq y).symm
  have hφ₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (φ₀ ρ) :=
    hS.contMDiff_spinor.comp (contMDiff_const.prodMk contMDiff_id :
      ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => ((0 : ℝ), y))
  have hx2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (x₀ ρ).2 :=
    (hφ₀.add ((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV₀.contMDiff)).congr hx
  refine ⟨fun y => WithLp.toLp 2 (-imQCLM fun k => frameDeriv e k (fun y => z * ξ y) y,
    spinorSMul (direction he u y) (exp ((z * ξ y : ℝ) * I)) ((x₀ ρ).2 y) - (x₀ ρ).2 y), ?_,
    fun y => ?_, fun y => ?_, fun y => ?_⟩
  · exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.comp_contMDiff
      ((imQCLM.contMDiff.comp (contMDiff_pi_space.2 fun k =>
        contMDiff_frameDeriv' he k hzξ)).neg.prodMk_space
          ((contMDiff_spinorSMul hn (exp_mem_gaugeGroup hξ z).1 hx2).sub hx2))
  · obtain ⟨-, h1, h2⟩ := hb y
    have h3 (k : Fin 3) : |frameDeriv e k (fun y => z * ξ y) y| ≤ |C| * (1 + ‖V₀ y‖ + ‖V y‖) := by
      rw [frameDeriv_fun_mul e k mdifferentiableAt_const (hξ.mdifferentiableAt (by simp)),
        frameDeriv_fun_const, zero_mul, add_zero, abs_mul, abs_of_nonneg hz.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hz.2).trans ((h2 k).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
    have h4 := LargeField.norm_imQ_le_of_abs_le h3
    have h5 : ‖spinorSMul (direction he u y) (exp ((z * ξ y : ℝ) * I)) ((x₀ ρ).2 y) - (x₀ ρ).2 y‖ ≤
        |C| * (1 + ‖V₀ y‖ + ‖V y‖) + ‖V₀ y‖ := by
      have h6 : spinorSMul (direction he u y) 1 ((x₀ ρ).2 y) = (x₀ ρ).2 y := by simp [spinorSMul]
      have h7 : direction he u y 0 ^ 2 + direction he u y 1 ^ 2 + direction he u y 2 ^ 2 = 1 := by
        simpa [dotProduct, Fin.sum_univ_three, sq] using hn1 y
      have h8 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := z * ξ y)
      rw [Real.norm_eq_abs, mul_comm I] at h8
      have h9 := norm_add_le (φ₀ ρ y) (V₀ y).snd
      nth_rw 2 [← h6]
      rw [← Cylinder.spinorSMul_sub_left, Cylinder.norm_spinorSMul_eq h7, hx]
      have h10 : |ξ y| ≤ 1 :=
        (hb y).1.trans (Real.rpow_le_one_of_one_le_of_nonpos hρ1 (by norm_num))
      calc _ ≤ |ξ y| * (‖φ₀ ρ y‖ + ‖(V₀ y).snd‖) :=
            mul_le_mul (h8.trans (hz1 y)) h9 (norm_nonneg _) (abs_nonneg _)
        _ = ‖φ₀ ρ y‖ * |ξ y| + |ξ y| * ‖(V₀ y).snd‖ := by ring
        _ ≤ _ := add_le_add (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
            ((mul_le_of_le_one_left (norm_nonneg _) h10).trans (WithLp.norm_snd_le _ _))
    have h6 := norm_add_le (WithLp.toLp 2 (-imQCLM fun k => frameDeriv e k (fun y => z * ξ y) y, 0))
      (WithLp.toLp 2 ((0 : ℍ[ℝ]), spinorSMul (direction he u y) (exp ((z * ξ y : ℝ) * I))
        ((x₀ ρ).2 y) - (x₀ ρ).2 y))
    rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd, norm_neg, ← WithLp.toLp_add, Prod.mk_add_mk,
      add_zero, zero_add] at h6
    refine h6.trans ((add_le_add h4 h5).trans ?_)
    have := norm_nonneg (V y)
    have := norm_nonneg (V₀ y)
    linarith
  · have h1 : (gaugeField he u (fun y => exp ((z * ξ y : ℝ) * I)) (x₀ ρ)).1 y =
        fun k => (x₀ ρ).1 y k - 2 * frameDeriv e k (fun y => z * ξ y) y :=
      congrFun (gaugeField_exp_fst hzξ (x₀ ρ)) y
    have h2 : A₀ ρ y - 2 * star (V₀ y).fst = imQCLM ((x₀ ρ).1 y) := hV₀.form_eq y
    have h3 : imQCLM (fun k => (x₀ ρ).1 y k - 2 * frameDeriv e k (fun y => z * ξ y) y) =
        imQCLM ((x₀ ρ).1 y) - 2 • imQCLM fun k => frameDeriv e k (fun y => z * ξ y) y := by
      rw [← map_nsmul, ← map_sub]
      congr 1
      funext k
      simp
    rw [show imQ = imQCLM from rfl, h1, h3, ← h2]
    change _ - 2 * star ((V₀ y).fst + -imQCLM _) = _
    have h4 (r : Fin 3 → ℝ) : star (-imQCLM r) = imQCLM r := by
      change star (-imQ r) = imQ r
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    rw [star_add, h4, mul_add, sub_sub, nsmul_eq_mul, Nat.cast_ofNat]
  · change φ₀ ρ y + ((V₀ y).snd + (_ - _)) = _
    rw [← add_assoc, ← hx, add_sub_cancel]
    rfl

/-- **The phase between two static solutions** that are near explicit pairs at all points. -/
theorem IsNearExplicit.exists_phase {w₀ : Y → Fin 3 → ℝ} {A₀ φ₀ : ℝ → Y → ℍ[ℝ]}
    {x₀ : ℝ → MonopoleFloer.Field Y} (h₀ : IsNearExplicit he u w₀ A₀ φ₀ x₀)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {c : Y → ℝ} {N : Set Y}
    (hN : IsOpen N) (hc : tsupport c ⊆ N) : ∃ C, ∀ᶠ ρ in atTop,
      ∀ {A φ : Y → ℍ[ℝ]} {V V₀ : Y → SpinorPair} {w γ : Y → ℂ}, w ∈ gaugeGroup Y →
        γ ∈ gaugeGroup Y → (∀ y, c y ≠ 0 → γ y = 1) → (∀ y ∈ N, A y = A₀ ρ y ∧ φ y = φ₀ ρ y) →
        IsNearbyEnd e (1 / 64) ρ A φ V (gaugeField he u w (x₀ ρ)) →
        windowFour e (fun _ => V) 0 ≤ ρ ^ (1 / 64 - 1 / 2 : ℝ) →
        IsNearbyEnd e (1 / 64) ρ (A₀ ρ) (φ₀ ρ) V₀ (x₀ ρ) →
        windowFour e (fun _ => V₀) 0 ≤ ρ ^ (1 / 64 - 1 / 2 : ℝ) →
      ∃ (k : Y → ℂ) (ξ : Y → ℝ), k ∈ gaugeGroup Y ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ ∧
        (∀ y, γ y * w y = exp (ξ y * I) * k y) ∧ (∀ y, c y ≠ 0 → k y = 1) ∧
        (∀ y, |ξ y| ≤ ρ ^ (-1 / 4 : ℝ)) ∧ ∀ z ∈ Icc (0 : ℝ) 1, ∃ W : Y → SpinorPair,
          ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ W ∧ (∀ y, ‖W y‖ ≤ C * (1 + ‖V y‖ + ‖V₀ y‖)) ∧
          let x := gaugeField he u (fun y => exp ((z * ξ y : ℝ) * I)) (x₀ ρ)
          (∀ y, A₀ ρ y - 2 * star (V₀ y + W y).fst = imQ (x.1 y)) ∧
            ∀ y, φ₀ ρ y + (V₀ y + W y).snd = x.2 y := by
  obtain ⟨C, h⟩ := h₀.exists_phase_of_isNearbyMean hu hu0 hN hc
  refine ⟨C, ?_⟩
  filter_upwards [h, eventually_isNearbyMean (e := e) (τ := 1 / 64) (by norm_num) one_pos]
    with ρ h h1
  intro A φ V V₀ w γ hw hγ hγ1 hA hV hV4 hV₀ hV₀4
  refine h hw hγ hγ1 hA (h1 hV fun s => ?_) hV₀ hV₀4
  rwa [windowFour_const he hV.contMDiff.continuous] at hV4 ⊢

end SeibergWitten.VortexSurface
