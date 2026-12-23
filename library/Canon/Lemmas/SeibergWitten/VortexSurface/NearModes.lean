/-
Fields near the modes of the first type.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Plane
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowMode
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowReduction
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowSobolev

/-!
# Fields near the modes of the first type

Near a holomorphic curve the linearised vortex equations with the scale `ρ`, together with the mean
of a field, bound `ρ` times the distance of the field from the modes of the first type. They also
bound the normal field of the nearest mode and its derivatives.

## Main result

* `SeibergWitten.VortexSurface.exists_norm_sub_mode_le`
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The sum of the bounds. -/
private theorem mul_add_le_of_bounds {ρ x D M η l S T b p s q C C₄ K B : ℝ} (hρ : 0 ≤ ρ)
    (hD : 0 ≤ D) (hl : 0 ≤ l) (hS : 0 ≤ S) (hT : 0 ≤ T) (hb : 0 ≤ b) (hC₄ : 0 ≤ C₄) (hK : 0 ≤ K)
    (hx : x ≤ D + M) (hM : ρ * M ≤ C * (l + S + ρ * T + b)) (hη : η ≤ C * (b + p + S))
    (hp : p ≤ 4 * (C₄ * (s + S + b))) (hp0 : 0 ≤ p) (hs : s ≤ l + 2 * K * b)
    (hq : l + S + ρ * T + b + ρ * D ≤ B * q) :
    ρ * x + η ≤ (1 + |C| * (2 + 4 * C₄ * (2 * K + 1))) * B * q := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = l + S + ρ * T + b + ρ * D := ⟨_, rfl⟩
  have hρT := mul_nonneg hρ hT
  have hρD := mul_nonneg hρ hD
  have h1 : C * (l + S + ρ * T + b) ≤ |C| * Q :=
    mul_le_mul (le_abs_self C) (by linarith) (by positivity) (abs_nonneg C)
  have h2 : s + S + b ≤ (2 * K + 1) * Q := by
    rw [hQ]
    linarith [mul_nonneg hK hl, mul_nonneg hK hS, mul_nonneg hK hρT, mul_nonneg hK hρD]
  have h3 : C * (b + p + S) ≤ |C| * (Q + 4 * (C₄ * ((2 * K + 1) * Q))) :=
    mul_le_mul (le_abs_self C) (by linarith [mul_le_mul_of_nonneg_left h2 hC₄]) (by positivity)
      (abs_nonneg C)
  have h4 := mul_le_mul_of_nonneg_left (hQ.trans_le hq)
    (by positivity : 0 ≤ 1 + |C| * (2 + 4 * C₄ * (2 * K + 1)))
  linarith [mul_le_mul_of_nonneg_left hx hρ]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {v : ℝ → Y → Fin 3 → ℝ}
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  {κ d : ℝ} {g : ℂ → ℝ} {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hσ : IsNormalSection he u v Ω σ P B) (hg : IsProfile κ g) (hκ : 0 < κ)
  (hd : IsRetraction e σ d foot R)
  (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C * (‖R t y h‖ +
    ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
  (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω)

include hu hu0 hv hvl hv1 hσ hg hκ hd hc hΩ

/-- **Fields near the modes of the first type.** -/
theorem exists_norm_sub_mode_le : ∃ C ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∀ V : ℝ → Y → SpinorPair,
    IsTestField Ω V → ∃ η : ℝ → Y → ℍ[ℝ], IsTestField Set.univ η ∧
      IsTestField Ω (spread σ d foot η) ∧
      (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) ∧
      ρ * pathMean e (fun t y => V t y - mode v e κ g ρ σ (normalField he u v σ d foot η) t y) +
        curveMeanOne e σ d foot η ≤
        C * (pathMean e (pathHessian he u 1 (vortexForm he u v g ρ P σ)
          (vortexSpinor κ g ρ σ B) V) + pathMean e V) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨m, d₁, hm, hml, -, hd₁, hd₁d, hm1, C₀, hm2⟩ := hσ.exists_plane hn hn1 hv hvl hv1 hd.pos
  obtain ⟨C₁, ρ₁, d₂, hd₂, hd₂₁, h1⟩ := exists_norm_sub_mode_le_of_slow hu hu0 hv hvl hv1 hσ hg hκ
    hd hc hΩ hd₁ hd₁d hm hml hm1 ⟨C₀, hm2⟩
  have hm1' (t : ℝ) (y : Y) (hp : (t, y) ∈ Ω) (h : ‖σ t y‖ < d₂) := hm1 t y hp (h.trans_le hd₂₁)
  have hm2' : ∃ C, ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d₂ → ∀ w : ℍ[ℝ],
      imQ (v t y) * w = w * imQ (direction he u y) →
        ‖normalVector e σ t y w * imQ (m t y) - imQ (v t y) * normalVector e σ t y w‖ ≤
          C * ‖σ t y‖ * ‖w‖ := ⟨C₀, fun t y hp h => hm2 t y hp (h.trans_le hd₂₁)⟩
  have hd₂d := hd₂₁.trans hd₁d
  obtain ⟨C₂, ρ₂, h2⟩ := exists_slowHalf_near hu hu0 hv hvl hv1 hσ hg hκ hd₂ hm hml hm1' hm2'
    (.inl rfl)
  obtain ⟨K, ρ₃, h3⟩ := exists_isSlowAlong hu hu0 hv hvl hv1 hσ hg hκ hml hm1' hm2'
  obtain ⟨C₄, hC₄, h4⟩ := exists_pathMean_planeDeriv_le_of_slow hu hu0 hv hvl hv1 hσ
    (hd.mono hd₂ hd₂d) (hc.imp fun C h t y hy => h t y (hy.trans_le hd₂d))
    (fun p q hp hq => hΩ p q (hp.trans_le hd₂d) (hq.trans_le hd₂d)) hm hml hm1' hm2'
  refine ⟨(1 + |C₁| * (2 + 4 * C₄ * (2 * |K| + 1))) * C₂, max (max 1 ρ₁) (max ρ₂ ρ₃),
    fun ρ hρ U hU => ?_⟩
  obtain ⟨⟨hρ1, hρ2⟩, hρ3, hρ4⟩ := (max_le_iff.trans (and_congr max_le_iff max_le_iff)).1 hρ
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
  obtain ⟨V, hV, hVs, h5⟩ := h2 ρ hρ3 U hU
  simp only [slowHalf, if_pos one_pos] at hVs
  obtain ⟨η, hη, hηΩ, hηv, h6, h7⟩ := h1 ρ hρ2 V hV hVs
  refine ⟨η, hη, hηΩ, hηv, ?_⟩
  obtain ⟨hA, hφ⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) hg hρ0 hn hn1 hv hv1 hσ.contMDiff
    hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul
  have h8 := pathMean_slowValue_le hu hu0 hv1 (abs_nonneg K) hA hφ
    ((h3 ρ hρ4).1.mono subset_rfl (le_abs_self K) hρ0.le) hV hVs
  have h9 := isTestField_mode (κ := κ) (ρ := ρ) (he := he) hg hρ0 hn hn1 hv hv1 hσ.contMDiff
    hσ.imQ_mul (isTestField_normalField (he := he) (u := u) hn hv hηΩ)
  have h10 := (hU.isCompactPath.sub hV.isCompactPath).pathMean_add_le he
    (hV.isCompactPath.sub h9.isCompactPath)
  simp only [sub_add_sub_cancel] at h10
  have h11 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h4 V hV hVs i
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h11
  exact mul_add_le_of_bounds hρ0.le (pathMean_nonneg _) (pathMean_nonneg _)
    (Finset.sum_nonneg fun i _ => pathMean_nonneg _) (pathMean_nonneg _) (pathMean_nonneg _) hC₄
    (abs_nonneg K) h10 h6 h7 h11 (Finset.sum_nonneg fun i _ => pathMean_nonneg _) h8 h5

end SeibergWitten.VortexSurface
