/-
Slow and thin pieces near the zeros of a normal section.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveRegion
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionRules
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowCover
import Canon.Lemmas.SeibergWitten.VortexSurface.ThinPiece
import Canon.Lemmas.SeibergWitten.VortexSurface.WindowMean

/-!
# Pieces near the zeros of a section

Near the zeros of a normal section a vortex along the zeros changes slowly along them, and its
spinor is small on a narrow tube only. So functions with support near the zeros are slow and thin
pieces, for all fields near the vortex.

## Main result

* `SeibergWitten.VortexSurface.exists_isSlowPiece_of_near`: the pieces.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
  {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {d κ m₀ : ℝ} {g : ℂ → ℝ} {foot : ℝ × Y → ℝ × Y}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- **Near the zeros of a normal section** approximate solutions change slowly along the zeros, and
the spinor is small on thin sets only. -/
theorem exists_isSlowPiece_of_near
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hv : HasBoundedDerivs e v) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hσ : IsNormalSection he u v Ω σ P B) (hg : IsProfile κ g) (hκ : 0 < κ)
    (hμ : HasBoundedDerivs e μ) (hm₀ : 0 < m₀) (hμm : ∀ t y, m₀ ≤ μ t y)
    (hm : HasBoundedDerivs e m)
    (hm1 : ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d → m t y ⬝ᵥ m t y = 1)
    (hm2 : ∃ C, ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d → ∀ w : ℍ[ℝ],
      imQ (v t y) * w = w * imQ (direction he u y) →
        ‖normalVector e σ t y w * imQ (m t y) - imQ (v t y) * normalVector e σ t y w‖ ≤
          C * ‖σ t y‖ * ‖w‖) (hd : IsRetraction e σ d foot R)
    (hr : ∀ p : ℝ × Y, σ p.1 p.2 = 0 → p ∈ regularSet e σ) {χ : ℝ → Y → ℝ}
    (hχ : HasBoundedDerivs e χ) (hχΩ : ∀ p : ℝ × Y, 0 < χ p.1 p.2 → p ∈ Ω) :
    ∃ d' > 0, d' ≤ d ∧ ∀ C : ℝ, ∃ K ρ₀ : ℝ, ∀ {ρ : ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {n : ℝ → Y → Fin 3 → ℝ}
      {ξ : ℝ → Y → ℝ}, ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => ξ p.1 p.2) →
      (∀ t y j, |ξ t y| ≤ 1 ∧ |pathDeriv e ξ t y (unit j)| ≤ C) →
      tsupport (fun p : ℝ × Y => ξ p.1 p.2) ⊆ {p | 1 ≤ χ p.1 p.2 ∧ ‖σ p.1 p.2‖ < d'} →
      (∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d' →
        ‖A t y - (vortexForm he u v g ρ P σ t y + strengthForm e v μ t y)‖ ≤ C ∧
        ‖φ t y - √(μ t y) • vortexSpinor κ g ρ σ B t y‖ ≤ C ∧
        ‖n t y - m t y‖ ≤ C * (‖σ t y‖ + ρ⁻¹)) →
        IsSlowPiece he u v n K ρ A φ ξ ∧ IsThinPiece he u K ρ A φ ξ := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨D, -, hD⟩ := exists_norm_pathDeriv_le_of_forall hχ.exists_norm_le
  obtain ⟨d', hdd, hd', hc, h1⟩ := hσ.exists_tube hn hn1 hv.contMDiff hv.exists_norm_le hv1 hd hr
    hχ.contMDiff ⟨D, hD⟩
  refine ⟨d', hd'.pos, hdd, fun C => ?_⟩
  obtain ⟨Ω', hΩ'⟩ : ∃ Ω' : Set (ℝ × Y), Ω' =
    {p | ‖σ p.1 p.2‖ < d' ∧ 1 / 2 < χ (foot p).1 (foot p).2} := ⟨_, rfl⟩
  have hΩχ {p : ℝ × Y} (hp : p ∈ Ω') : 1 ≤ 4 * χ p.1 p.2 := by
    rw [hΩ'] at hp
    linarith [abs_le.1 (h1 p hp.1).2, hp.2]
  have hΩ : Ω' ⊆ Ω := fun p hp => hχΩ p (by linarith [hΩχ hp])
  obtain ⟨K₁, ρ₁, h2⟩ := exists_isSlowRegion_of_strength hu hu0 hv hv1 (hσ.mono hΩ) hg hκ hμ hm₀ hμm
    hm (fun t y hp h => hm1 t y (hΩ hp) (h.trans_le hdd))
    (hm2.imp fun C hC t y hp h => hC t y (hΩ hp) (h.trans_le hdd)) hd' hc fun p q hp hq hpq h => by
      rw [hΩ'] at h ⊢
      exact ⟨hq, hpq ▸ h.2⟩
  have hχ4 : HasBoundedDerivs e fun t y => 4 * χ t y :=
    hχ.comp he (Φ := fun x => 4 * x) (contDiff_const.mul contDiff_id)
  obtain ⟨D', -, hD'⟩ := exists_norm_pathDeriv_le_of_forall hχ4.exists_norm_le
  obtain ⟨M, hM0, hM⟩ := hσ.exists_measureReal_le hn hn1 hv.contMDiff hv.exists_norm_le hv1 hd hr
    hχ4.contMDiff ⟨D', hD'⟩ fun p hp => hχΩ p (by linarith)
  obtain ⟨K, hK⟩ := Finset.exists_le ({C, K₁, M} : Finset ℝ)
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hK
  obtain ⟨hK1, hK2, hK3⟩ := hK
  refine ⟨K, max 1 ρ₁, fun {ρ A φ n ξ} hρ hξ hξC hξΩ h => ?_⟩
  obtain ⟨hρ1, hρ2⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
  have h3 := (h2 ρ hρ2).mono (Ω' := Ω') (fun p hp => ⟨hp, (hΩ' ▸ hp).1⟩) hK2 hρ0.le
  have hξΩ' : tsupport (fun p : ℝ × Y => ξ p.1 p.2) ⊆ Ω' := fun p hp => by
    obtain ⟨h4, h5⟩ := hξΩ hp
    rw [hΩ']
    exact ⟨h5, by linarith [abs_le.1 (h1 p h5).2]⟩
  have h4 {p : ℝ × Y} (hp : p ∈ Ω') := h p.1 p.2 (hΩ hp) (hΩ' ▸ hp).1
  have hσw (t : ℝ) (y : Y) : ‖σ t y‖ ≤ |√(‖σ t y‖ ^ 2 + (ρ ^ 2)⁻¹)| :=
    (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))).trans (le_abs_self _)
  constructor
  · refine isSlowPiece_of_near h3 hξ hξΩ' (fun t y j => (hξC t y j).2.trans hK1) fun t y hp => ?_
    obtain ⟨h5, h6, h7⟩ := h4 hp
    exact ⟨h5.trans hK1, h6.trans hK1, h7.trans (mul_le_mul hK1 (add_le_add_left (hσw t y) _)
      (by positivity) (hM0.trans hK3))⟩
  · refine ⟨fun _ _ => 0, _, Ω', _, _, hξ, contMDiff_const, h3.contMDiff_weight, h3.contMDiff_form,
      h3.contMDiff_spinor, hξΩ', fun t y j => (hξC t y j).imp_right hK1.trans', h3.isMassiveWeight,
      fun t s hs => ?_, fun t y hp => ?_⟩
    · refine (hM t (s / ρ) _ (by positivity) fun p hp => ⟨hp.2.1, hΩχ hp.1, ?_⟩).trans
        (mul_le_mul_of_nonneg_right hK3 (sq_nonneg _))
      rw [le_div_iff₀' hρ0]
      exact (mul_le_mul_of_nonneg_left (hσw p.1 p.2) hρ0.le).trans hp.2.2
    · obtain ⟨h5, h6, -⟩ := h4 hp
      obtain ⟨h7, h8⟩ := h3.isSlowAlong.norm_le t y hp
      refine ⟨h7, h8, ?_, ?_⟩
      · simpa [pathGradient, pathDeriv_const] using h5.trans hK1
      · simpa [spinorSMul] using h6.trans hK1

end SeibergWitten.VortexSurface
