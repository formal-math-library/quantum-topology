/-
The data along horns that non-collapsing asks.
-/
import Canon.Lemmas.Riemannian.Surgery.Entropy.HornCoordinate
import Canon.Lemmas.Riemannian.Surgery.Entropy.HornGain
import Canon.Lemmas.Riemannian.Surgery.Entropy.Noncollapsing

/-!
# The data along horns

Every surgery at fine parameters has a coordinate along its horns with the gain of entropy beyond
its levels, whose constant depends on `ε` only.

* `Riemannian.Surgery.exists_hornData_caps`: the data, with the levels of the old points of
  bounded curvature and of the balls of the caps.
* `Riemannian.Surgery.exists_hornData`: the data in the form non-collapsing takes.

Route: `exists_hornCoordinate` gives the coordinate with necks and caps beyond its levels;
`exists_gain_beyond_levels` gives the gain there.
-/

open scoped Manifold ContDiff
open Bundle Set MeasureTheory Metric

noncomputable section

namespace Riemannian.Surgery

universe u

open Coord (Space)

/-- **The data along horns, with the levels of caps and old points.** The constant of the gain
depends on `ε` only, so it is chosen before `C` and `r`. -/
theorem exists_hornData_caps :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∃ Cg : ℝ, ∀ C : ℝ, ∀ r > (0 : ℝ),
      ∃ Λ ρ R₀ δ₀ h₀ : ℝ, 1 ≤ ρ ∧ ρ ^ 3 ≤ 2 ∧ 0 ≤ R₀ ∧ 0 < δ₀ ∧ 0 < h₀ ∧
      ∀ P : SurgeryParams, P.ε = ε → P.C = C → P.r = r → 0 < P.δ → P.δ ≤ δ₀ →
        0 < P.h → P.h ≤ h₀ →
      ∀ (A B : Stage.{u}) (old : OpenPartialHomeomorph B.space.carrier A.space.carrier),
        IsSurgery P A B old → HasCanonicalNeighbourhoods (B.metric B.start) P.ε P.C P.r →
        ∃ (N : ℕ) (s : B.space.carrier → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s ∧
          {x | s x ≤ 2 * N + 1} ⊆ old.source ∧ (P.h ^ 2)⁻¹ ≤ Λ * (R₀ * ρ ^ N) ∧
          (∀ j ≤ N, ∀ x, 2 * (j : ℝ) < s x → s x < 2 * j + 1 →
            32 * angleSpeed * Global.gradInner (B.metric B.start) s s x ≤ R₀ * ρ ^ j) ∧
          (∀ x, Global.scal (B.metric B.start) x < R₀ * ρ ^ N → s x ≤ 2 * N + 1) ∧
          (∀ (Q : ℝ) (ψ : Space 3 → B.space.carrier), (P.h ^ 2)⁻¹ / 2 ≤ Q →
            IsSurgeryCap (B.metric B.start) P.δ Q ψ →
              ∀ z ∈ Metric.ball (0 : Space 3) (Real.exp P.δ⁻¹), 2 * (N : ℝ) + 1 < s (ψ z)) ∧
          ∀ τ > (0 : ℝ), ∀ [MeasurableSpace B.space.carrier] [BorelSpace B.space.carrier],
            ∀ j ≤ N, ∀ v : B.space.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v →
              (∀ x, s x ≤ 2 * (j : ℝ) → v x = 0) →
              (τ * R₀ * ρ ^ j / 2 - Cg) *
                  (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure (B.metric B.start))) +
                Real.negMulLog (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure (B.metric B.start))) ≤
                  Global.entropySq (B.metric B.start) τ v := by
  obtain ⟨e₁, he₁, Λ, hΛ, hcoord⟩ := exists_hornCoordinate.{u}
  obtain ⟨e₂, he₂, hgain⟩ := exists_gain_beyond_levels.{u}
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun ε hε => ?_⟩
  obtain ⟨d, hd, Cg, -, hgain⟩ := hgain (Real.exp ε⁻¹)
  refine ⟨Cg, fun C r hr => ?_⟩
  obtain ⟨δ₀, hδ₀, hcoord⟩ := hcoord ε hε.1 (hε.2.trans (min_le_left _ _)) C
  set R₀ := 16 * max C Λ ^ 3 * (r ^ 2)⁻¹
  have hR₀ : 0 < R₀ := by
    have : 0 < max C Λ := (one_pos.trans_le hΛ).trans_le (le_max_right _ _)
    positivity
  refine ⟨Λ, 5 / 4, R₀, min δ₀ d, min 1 (Λ * R₀)⁻¹, by norm_num, by norm_num, hR₀.le,
    lt_min hδ₀ hd, lt_min one_pos (by positivity),
    fun P hPε hPC hPr hδ hδle hh hhle A B old hs hCN => ?_⟩
  have hsmall : Λ * R₀ * P.h ^ 2 ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ((pow_le_of_le_one hh.le
      (hhle.trans (min_le_left _ _)) two_ne_zero).trans (hhle.trans (min_le_right _ _)))
      (by positivity)) (le_of_eq ?_)
    exact mul_inv_cancel₀ (by positivity)
  subst hPε hPC hPr
  obtain ⟨N, s, hsm, htop, hcap, -, hgrad, hlev⟩ := hcoord (B.metric B.start) hδ
    (hδle.trans (min_le_left _ _)) hh hr le_rfl hsmall hCN hs.exists_scal_le
  have hlev' : ∀ j : ℕ, ∀ x, 2 * (j : ℝ) < s x →
      R₀ * (5 / 4) ^ j ≤ Global.scal (B.metric B.start) x ∧
        (IsNeckCentre (B.metric B.start) P.ε x ∨
          ∃ (Q : ℝ) (ψ : Space 3 → B.space.carrier) (z : Space 3),
            IsSurgeryCap (B.metric B.start) P.δ Q ψ ∧ 0 < Q ∧ ‖z‖ ≤ Real.exp P.ε⁻¹ ∧ ψ z = x) := by
    intro j x hx
    obtain ⟨h1, h2⟩ := hlev j x (subset_closure hx)
    refine ⟨h1, h2.imp_right ?_⟩
    rintro ⟨Q, ψ, z, hQ, hψ, hz, rfl⟩
    exact ⟨Q, ψ, z, hψ, hQ, hz, rfl⟩
  refine ⟨N, s, hsm, fun x (hx : s x ≤ 2 * N + 1) => by_contra fun hxo => ?_, htop, hgrad,
    fun x hx => not_lt.1 fun h => hx.not_ge (hlev' N x ((lt_add_one _).trans h)).1, hcap,
    fun τ hτ {_} _ j hj v hv hv0 => ?_⟩
  · obtain ⟨Q, ψ, φ, hQ, -, hψ, ⟨z, hz, rfl⟩, -⟩ := hs.exists_cap x hxo
    exact (hcap Q ψ hQ hψ z (Metric.closedBall_subset_ball
      (Real.one_lt_exp_iff.2 (inv_pos.2 hδ)) hz)).not_ge hx
  · exact hgain _ (B.metric B.start) P.ε P.δ τ R₀ (5 / 4) N s
      (hε.2.trans (min_le_right _ _)) ⟨hδ, hδle.trans (min_le_right _ _)⟩ hτ
      (fun j _ x hx => hlev' j x hx) j hj v hv hv0

/-- **The data along horns.** -/
theorem exists_hornData :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∃ Cg : ℝ, ∀ C > (0 : ℝ), ∀ r > (0 : ℝ),
      ∃ Λ ρ R₀ δ₀ h₀ : ℝ, 1 ≤ ρ ∧ ρ ^ 3 ≤ 2 ∧ 0 ≤ R₀ ∧ 0 < δ₀ ∧ 0 < h₀ ∧
      ∀ P : SurgeryParams, P.ε = ε → P.C = C → P.r = r → 0 < P.δ → P.δ ≤ δ₀ →
        0 < P.h → P.h ≤ h₀ →
      ∀ (A B : Stage.{u}) (old : OpenPartialHomeomorph B.space.carrier A.space.carrier),
        IsSurgery P A B old → A.IsValid P → B.IsValid P →
        HasCanonicalNeighbourhoods (A.metric A.finish) P.ε P.C P.r →
        HasCanonicalNeighbourhoods (B.metric B.start) P.ε P.C P.r → ∀ τ > (0 : ℝ),
        ∃ (N : ℕ) (s : B.space.carrier → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s ∧
          {x | s x ≤ 2 * N + 1} ⊆ old.source ∧ (P.h ^ 2)⁻¹ ≤ Λ * (R₀ * ρ ^ N) ∧
          (∀ j ≤ N, ∀ x, 2 * (j : ℝ) < s x → s x < 2 * j + 1 →
            32 * angleSpeed * Global.gradInner (B.metric B.start) s s x ≤ R₀ * ρ ^ j) ∧
          ∀ [MeasurableSpace B.space.carrier] [BorelSpace B.space.carrier], ∀ j ≤ N,
            ∀ v : B.space.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v →
              (∀ x, s x ≤ 2 * (j : ℝ) → v x = 0) →
              (τ * R₀ * ρ ^ j / 2 - Cg) *
                  (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure (B.metric B.start))) +
                Real.negMulLog (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure (B.metric B.start))) ≤
                  Global.entropySq (B.metric B.start) τ v := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_hornData_caps.{u}
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨Cg, h⟩ := h ε hε
  refine ⟨Cg, fun C _ r hr => ?_⟩
  obtain ⟨Λ, ρ, R₀, δ₀, h₀, hρ, hρ3, hR₀, hδ₀, hh₀, hP⟩ := h C r hr
  refine ⟨Λ, ρ, R₀, δ₀, h₀, hρ, hρ3, hR₀, hδ₀, hh₀,
    fun P hPε hPC hPr hδ hδle hh hhle A B old hs _ _ _ hCN τ hτ => ?_⟩
  obtain ⟨N, s, hsm, hsub, htop, hgrad, -, -, hgain⟩ :=
    hP P hPε hPC hPr hδ hδle hh hhle A B old hs hCN
  exact ⟨N, s, hsm, hsub, htop, hgrad, fun {_} _ j hj v hv hv0 => hgain τ hτ j hj v hv hv0⟩

end Riemannian.Surgery
