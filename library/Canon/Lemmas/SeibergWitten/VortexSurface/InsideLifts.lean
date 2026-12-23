/-
Functions on a strip along a curve, in frames that agree near the curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.InsideCurve
import Canon.Lemmas.SeibergWitten.VortexSurface.NarrowModes
import Canon.Lemmas.SeibergWitten.VortexSurface.SameFrames

/-!
# Functions on a strip in other frames

Functions on a wide strip are normal fields along a holomorphic curve. If the frames of the manifold
change, but not near the curve, then they are the same fields.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.IsWide.isWideLift_inside`: functions on a wide strip.
-/

open Manifold Set SeibergWitten.LargeField
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e e₁ : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  {he₁ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₁ univ}
  {u₁ : (y : Y) → TangentSpace (𝓡 3) y} {U : Set Y} {g : ℕ}

/-- Functions on a strip as fields along a curve, if the frames change away from the curve. -/
private theorem IsStripLift.inside {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
    {d : ℝ} {foot : ℝ × Y → ℝ × Y} {K : ℝ} {W : Fin g → Set ℂ} {π : ℝ × Y → ℂ}
    {L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
    {A A' C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C) (hU : IsSameOn he he₁ u u₁ 0 0 U)
    (hn : ∀ y, direction he₁ u₁ y = direction he u y) (hd : 0 < d)
    (hσ : ∀ t y, ‖σ t y‖ < d → y ∈ U) :
    IsStripLift he₁ u₁ v (Ω ∩ univ ×ˢ U) σ P B d foot K W π L L' A A' C := by
  have h0 {t : ℝ} {y : Y} (h1 : σ t y = 0) : y ∈ U := hσ t y (by rwa [h1, norm_zero])
  have h1 (η : ℝ → Y → ℍ[ℝ]) : normalField he₁ u₁ v σ d foot η = normalField he u v σ d foot η :=
    funext₂ fun t y => by rw [normalField, normalField, hn]
  refine { h with
    mem_interior := fun i t y h2 h3 => ?_
    exists_field := fun a ha => ?_
    exists_conormal := fun a ha => ?_
    curveIntegral_le := fun φ hφ a ha h2 => ?_ }
  · rw [interior_inter, (isOpen_univ.prod hU.isOpen).interior_eq]
    exact ⟨h.mem_interior i t y h2 h3, mem_univ t, h0 h2⟩
  · obtain ⟨η, w, h2, h3, h4, h5, h6⟩ := h.exists_field a ha
    refine ⟨η, w, h2, h3, fun t y => by rw [hn, h4], fun t y h7 => ⟨(h5 t y h7).1, (h5 t y h7).2.1,
      (h5 t y h7).2.2.trans ?_⟩, h6⟩
    rw [h1, hU.curveOperator_eq (h0 h7)]
  · obtain ⟨w, h2, h3, h4⟩ := h.exists_conormal a ha
    refine ⟨w, h2, fun t y h5 a b ha hb => ?_, h4⟩
    rw [← hU.normalVector_eq (h0 h5)]
    exact h3 t y h5 a b (hn y ▸ ha) (hn y ▸ hb)
  · rw [← hU.curveIntegral_eq hd hσ]
    exact h.curveIntegral_le φ hφ a ha h2

/-- **Functions on a wide strip** are the same fields along a curve if the frames change, but not
near the curve. -/
theorem WideCurve.IsWide.isWideLift_inside {X : WideCurve Y g} {K κ A r ℓ α β k : ℝ}
    {p q q' : Fin g → Bool → ℝ} (hX : X.IsWide he u K κ A r ℓ α β k p q q')
    (hU : IsSameOn he he₁ u u₁ 0 0 U) (hn : ∀ y, direction he₁ u₁ y = direction he u y) {d : ℝ}
    (hd : 0 < d) (hd' : 2 * d ≤ X.d) (hσ : ∀ t y, ‖X.σ t y‖ ≤ d → y ∈ U) :
    let X₁ := X.inside U d
    IsWideLift r ℓ X₁.Z p q' he₁ u₁ X₁.v X₁.Ω X₁.σ X₁.P X₁.B X₁.d X₁.foot K X₁.π X₁.L X₁.L' X₁.S
      X₁.m X₁.c X₁.A X₁.C := by
  have h := (hX.narrow hd hd').isWideLift
  have h1 := hU.curveIntegral_eq hd (fun t y h => hσ t y h.le) X.foot
  refine { h with
    exists_isStripLift := h.exists_isStripLift.imp fun _ h =>
      h.inside hU hn hd fun t y h => hσ t y h.le
    integral_le := fun ha hac h2 => (h.integral_le ha hac h2).trans_eq ?_
    curveIntegral_value_le := fun ha hac h2 => ?_
    curveIntegral_edge_le := fun ha hac h2 h3 => ?_ }
  · exact congrArg (K * ·) (h1 _)
  · exact (h1 _).symm.trans_le (h.curveIntegral_value_le ha hac h2)
  · exact (h1 _).symm.trans_le (h.curveIntegral_edge_le ha hac h2 h3)

end SeibergWitten.VortexSurface
