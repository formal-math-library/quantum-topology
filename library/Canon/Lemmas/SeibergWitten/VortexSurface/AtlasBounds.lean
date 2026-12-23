/-
The pages and the sheets of a holomorphic curve with larger bounds.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.EdgeSheets

/-!
# Bounds for pages and sheets

The pages and the sheets of a holomorphic curve over a wide strip come with a bound and with a
domain. The bound and the domain may be larger.

## Main result

* `SeibergWitten.VortexSurface.EdgeSheets.IsAtlas.of_le`: **pages and sheets with a larger bound**.
-/

open MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω Ω' : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {K K' : ℝ}

/-- The bound of the pages and the sheets of a curve and their domain may be larger. -/
theorem EdgeSheets.IsAtlas.of_le {g : ℕ} {r ℓ : ℝ} {Z : Set ℂ} {p q : Fin g → Bool → ℝ}
    {π₀ : ℝ × Y → ℂ} {L₀ L₀' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
    {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    {m c : Fin g → ℝ × ℝ →ᵇ ℝ} {X : EdgeSheets Y g}
    (h : X.IsAtlas he u v Ω σ P B d foot K r ℓ Z p q π₀ L₀ L₀' S m c) (hΩ : Ω ⊆ Ω') (hK : 0 < K)
    (hK' : K ≤ K') : X.IsAtlas he u v Ω' σ P B d foot K' r ℓ Z p q π₀ L₀ L₀' S m c :=
  { h with
    exists_isStripLift := h.exists_isStripLift.imp fun _ hl =>
      { hl with
        mem_interior := fun i t y h0 h1 => interior_mono hΩ (hl.mem_interior i t y h0 h1) }
    integral_le := fun {a} ha => by
      obtain ⟨h1, h2⟩ := h.integral_le ha
      have h3 : 0 ≤ ∫ z, ‖a z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
      exact ⟨h1.trans (mul_le_mul_of_nonneg_right hK'
        (nonneg_of_mul_nonneg_right (h3.trans h1) hK)),
          h2.trans (mul_le_mul_of_nonneg_right hK' h3)⟩
    exists_isCurveChart := fun i s =>
      (h.exists_isCurveChart i s).imp fun _ hU => ⟨hU.1, hU.2.of_le hK hK'⟩
    mem_interior := fun i s z hz =>
      ⟨interior_mono hΩ (h.mem_interior i s z hz).1, (h.mem_interior i s z hz).2⟩
    norm_sub_le := fun i s z hz h0 => ⟨(h.norm_sub_le i s z hz h0).1, fun b =>
      ⟨((h.norm_sub_le i s z hz h0).2 b).1.trans
        (mul_le_mul_of_nonneg_right hK' (norm_nonneg _)), ((h.norm_sub_le i s z hz h0).2 b).2⟩⟩ }

end SeibergWitten.VortexSurface
