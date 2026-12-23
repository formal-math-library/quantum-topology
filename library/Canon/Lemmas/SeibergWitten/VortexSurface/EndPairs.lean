/-
Approximate solutions near a holomorphic curve at early and at late times.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.LatePairs
import Canon.Lemmas.SeibergWitten.VortexSurface.StripSizes

/-!
# The ends of approximate solutions

Approximate solutions near a holomorphic curve do not move at early and at late times. There they
are near the vortices along the limits of the curve.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.HasLine.eventually_isNear`: the vortices along the curve.
* `SeibergWitten.VortexSurface.WideCurve.HasLine.eventually_isNear_end`: **the vortices along the
  limits of the curve.**
-/

open Filter Manifold FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set
open scoped ContDiff Quaternion

namespace SeibergWitten.VortexSurface.WideCurve.HasLine

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g m n : ℕ} {Z : StripSize g} {f : ℂ → ℝ} {θ : ℝ → Y → ℝ}
  {G : Fin m → ℝ → ℝ → Y → SpinorPair} {W : ℝ → Fin n → ℝ → Y → SpinorPair}
  {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {z : ℝ → ℝ → MonopoleFloer.Field Y} {X : WideCurve Y g}
  (h : X.HasLine he u Z f θ G W A φ z) {δ : ℝ} (hδ : 0 < δ)
include h

/-- Approximate solutions do not move at the ends. -/
theorem eventually_exists_eq : ∀ᶠ ρ in atTop, ∀ s ∈ ({-1, 1} : Set ℝ), ∃ T, ∀ t, T ≤ t →
    A ρ (s * t) = A ρ (s * T) ∧ φ ρ (s * t) = φ ρ (s * T) := by
  obtain ⟨K, τ₀, τ₁, -, -, -, h1⟩ := h.exists_near
  filter_upwards [h1] with ρ ⟨_, _, _, _, h2, _⟩ s hs
  exact ⟨_, fun t ht => ⟨(h2.eq_end s hs t ht).2.2.2.2.1, (h2.eq_end s hs t ht).2.2.2.2.2⟩⟩

include hδ

/-- Approximate solutions are near the vortices along the curve. -/
theorem eventually_isNear : ∀ᶠ ρ in atTop, X.IsNear he u (1 / 2) f δ ρ (A ρ) (φ ρ) := by
  obtain ⟨_, _, Start, C, h1, -, -, h2⟩ := h.exists_start
  filter_upwards [h2, (tendsto_const_nhds.div_atTop tendsto_id).eventually_le_const hδ] with ρ h3 h4
  exact h1.isNear (h1.mono h3 h4)

/-- **The ends of approximate solutions** are near the vortices along the limits of the curve. -/
theorem eventually_isNear_end (hf : IsProfile (1 / 2) f) {X' : WideCurve Y g} {ς : ℝ}
    (hς : ς ∈ ({-1, 1} : Set ℝ)) (hX : X.IsEnd he u Z ς X') :
    ∀ᶠ ρ in atTop, ∀ᶠ T in atTop, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (A ρ (ς * T)) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (φ ρ (ς * T)) ∧
        X'.IsNear he u (1 / 2) f δ ρ (fun _ => A ρ (ς * T)) fun _ => φ ρ (ς * T) := by
  filter_upwards [h.eventually_isNear hδ, h.eventually_exists_eq, eventually_gt_atTop 0]
    with ρ h1 h2 hρ
  obtain ⟨T₀, h3⟩ := h2 ς hς
  have hς' : |ς| = 1 := by rcases hς with rfl | rfl <;> simp
  filter_upwards [eventually_ge_atTop T₀] with T hT
  have h4 : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => (ς * T, y) :=
    contMDiff_const.prodMk contMDiff_id
  refine ⟨h1.contMDiff_form.comp h4, h1.contMDiff_spinor.comp h4,
    hX.isNear h.isWide hς' hf one_half_pos hρ h1 ?_⟩
  filter_upwards [eventually_ge_atTop T₀] with t ht
  exact ⟨(h3 t ht).1.trans (h3 T hT).1.symm, (h3 t ht).2.trans (h3 T hT).2.symm⟩

end SeibergWitten.VortexSurface.WideCurve.HasLine
