/-
The solutions at the times of a compact set are near vacua.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.MonopoleFloer.Levels.SolutionValue
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.Solutions.IsVacuumDensity

/-!
# The solutions at the times of a compact set are near vacua
-/

open scoped ContDiff Manifold Matrix Quaternion
open Set Manifold MonopoleFloer MeasureTheory SeibergWitten SeibergWitten.FlowAsymptotics
open SeibergWitten.LargeField FarTopology.InstantonClosed

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

private theorem isVacuumDensity_mono {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {K L r : ℝ} {x : MonopoleFloer.Field Y} {f : Y → ℝ}
    (h : IsVacuumDensity he u K r x f) (hr : 0 ≤ r) (hKL : K ≤ L) :
    IsVacuumDensity he u L r x f := by
  have h0 (y : Y) : 0 ≤ r * f y + 1 := by have := mul_nonneg hr (h.nonneg y); linarith
  exact { h with
    le := fun y => (h.le y).trans hKL
    abs_frameDeriv_le := fun k y => (h.abs_frameDeriv_le k y).trans (by gcongr)
    abs_frameCurl_le := fun k y => (h.abs_frameCurl_le k y).trans
      (mul_le_mul_of_nonneg_right hKL (h0 y))
    norm_twistedDeriv_sq_le := fun k y => (h.norm_twistedDeriv_sq_le k y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKL hr) (h0 y)) }

variable [CompactSpace Y] [T2Space Y]

variable [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The solutions at the times of a compact set are near vacua. -/
private theorem exists_density (P : DataPath Y) {M : Set ℝ} (hM : IsCompact M)
    {v b : ℝ → Y → Fin 3 → ℝ} (hv : IsSmoothFunctionFamily v) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hb : IsSmoothFunctionFamily b) :
    ∃ K > 0, ∀ t ∈ M, ∀ r ≥ K, ∀ (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (y : Y) → TangentSpace (𝓡 3) y), e = P.frame t → u = (P.datum t).field →
      ∀ x : MonopoleFloer.Field Y, IsPath he u (v t) (b t) r (fun _ => (x.1, (√r)⁻¹ • x.2)) →
        (∀ y, ‖((√r)⁻¹ • x.2) y‖ ^ 2 ≤ 2) ∧ ∃ f, IsVacuumDensity he u K r x f ∧
          r * ∫ y, f y ∂frameVolume e ≤
            K - ∫ y, v t y ⬝ᵥ starCurvature he u x.1 y ∂frameVolume e := by
  have hE : IsFrameFamily P.frame := ⟨_, P.isLocalFrameOn 0, P.contMDiff_frameMatrix 0⟩
  have hn (t : ℝ) := SeibergWitten.contMDiff_direction (P.isLocalFrameOn t) (P.datum t).field
    (P.datum t).contMDiff_field (P.datum t).field_ne_zero
  have hn1 (t : ℝ) (y : Y) := dotProduct_direction_self (P.isLocalFrameOn t) (P.datum t).field
    ((P.datum t).field_ne_zero y)
  have hn' : IsSmoothFunctionFamily fun t =>
      SeibergWitten.direction (P.isLocalFrameOn t) (P.datum t).field := by
    have h0 := hn 0
    simp_rw [funext (direction_datum (P := P) _)] at h0 ⊢
    exact isSmoothFunctionFamily_const h0
  obtain ⟨κ, hκ, h₀⟩ := exists_norm_sq_spinor_le_family hE hn hn1 hM hv hv1 hb
  obtain ⟨K, h₁⟩ := exists_isVacuumDensity_family hE hn' hn1 hM hv hv1 hb
  refine ⟨κ + |K|, by positivity, fun t ht r hr e he u h1 h2 x hx => ?_⟩
  subst h1 h2
  have hr0 : 0 < r := (by positivity : 0 < κ + |K|).trans_le hr
  obtain ⟨B, hB, -⟩ := exists_slice_le (hn t) hx
  obtain ⟨f, hf, hf'⟩ := h₁ t ht r ((le_add_of_nonneg_of_le hκ.le (le_abs_self K)).trans hr) _ hx
  rw [smul_inv_smul₀ (Real.sqrt_pos.2 hr0).ne'] at hf
  have hK : K ≤ κ + |K| := le_add_of_nonneg_of_le hκ.le (le_abs_self K)
  refine ⟨fun y => (h₀ t ht r hr0 _ B hx (fun _ => hB) 0 y).trans ?_, f,
    isVacuumDensity_mono hf hr0.le hK, hf'.trans (sub_le_sub_right hK _)⟩
  linarith [(div_le_one hr0).2 ((le_add_of_nonneg_right (abs_nonneg K)).trans hr : κ ≤ r)]

end FurtherProofs.MonopoleKnot.DataPath
