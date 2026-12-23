/-
Products on a holomorphic curve in coordinates on its parts.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.Basic
import Canon.Lemmas.SeibergWitten.VortexSurface.Solvable

/-!
# Products in coordinates on a curve

In coordinates on an open part of a holomorphic curve normal fields and conormal spinors are
functions on the plane. The product of two of them over the curve is an integral over the plane. To
find the adjoint of the linearised equation in the coordinates we need the normal fields and
conormal spinors that act on others as a given function acts on their coordinates.

## Main definition

* `SeibergWitten.VortexSurface.IsDualChart`
-/

open Complex Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface
open SeibergWitten.LargeField Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} [MeasurableSpace Y]
  [BorelSpace Y]

/-- The map `F` from the open set `U` parametrises a part of the zeros of `σ`, with the normal
vectors `k b` and the conormal spinors `k' b`, and `a` is the density of the area. Normal fields
have smooth coordinates on `U`, and functions on `U` belong to normal fields and conormal spinors
with given products. Norms in mean square agree up to the factor `K`. -/
structure IsDualChart (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (σ : ℝ → Y → ℍ[ℝ]) (d : ℝ)
    (foot : ℝ × Y → ℝ × Y) (Ω : Set (ℝ × Y)) (K : ℝ) (U : Set ℂ) (F : ℂ → ℝ × Y)
    (k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (a : ℂ → ℝ) : Prop where
  isOpen : IsOpen U
  injOn : InjOn F U
  eq_zero (z : ℂ) (hz : z ∈ U) : σ (F z).1 (F z).2 = 0
  density_eq (z : ℂ) (hz : z ∈ U) (h h' : ℍ[ℝ])
    (h1 : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z (1 : ℂ) = tangentVector e (F z) h)
    (h2 : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z I = tangentVector e (F z) h') :
    a z = √(‖h‖ ^ 2 * ‖h'‖ ^ 2 - ⟪h, h'⟫ ^ 2)
  curveIntegral_eq (φ : ℝ → Y → ℝ) (hφ : Continuous fun p : ℝ × Y => φ p.1 p.2) (Q : Set ℂ)
    (hQ : IsCompact Q) (hQU : Q ⊆ U) (h : ∀ t y, σ t y = 0 → φ t y ≠ 0 → (t, y) ∈ F '' Q) :
    curveIntegral e σ foot φ = ∫ z in Q, φ (F z).1 (F z).2 * a z
  exists_coordinates (η : ℝ → Y → ℍ[ℝ]) (hη : IsTestField univ η)
    (hηv : ∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) (hηΩ : closure
      ({p : ℝ × Y | σ p.1 p.2 = 0} ∩ Function.support fun p : ℝ × Y => η p.1 p.2) ⊆ Ω) :
    ∃ f : ℂ → ℂ, ContDiffOn ℝ ∞ f U ∧ (∀ z ∈ U, η (F z).1 (F z).2 = k z (f z)) ∧
      ∀ Q ⊆ U, IsCompact Q →
        ∫ z in Q, ‖f z‖ ^ 2 ≤ K * curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2
  exists_function (η : ℝ → Y → ℍ[ℝ]) (hη : IsTestField univ η) (Q : Set ℂ) (hQ : IsCompact Q)
    (hQU : Q ⊆ U) (h : ∀ t y, σ t y = 0 → η t y ≠ 0 → (t, y) ∈ F '' Q) :
    ∃ g, IsPlaneTest U g ∧ (∀ z ∈ U, ∀ b, ⟪η (F z).1 (F z).2, k z b⟫ * a z = ⟪g z, b⟫) ∧
      ∫ z, ‖g z‖ ^ 2 ≤ K * curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2
  exists_normal (g : ℂ → ℂ) (hg : IsPlaneTest U g) : ∃ s : ℝ → Y → ℍ[ℝ], IsTestField univ s ∧
    (∀ t y, imQ (v t y) * s t y = s t y * imQ (direction he u y)) ∧
    (∀ t y, σ t y = 0 → (t, y) ∉ F '' tsupport g → s t y = 0) ∧
    ∀ z ∈ U, ∀ b, ⟪s (F z).1 (F z).2, k z b⟫ * a z = ⟪g z, b⟫
  exists_conormal (g : ℂ → ℂ) (hg : IsPlaneTest U g) : ∃ w : ℝ → Y → ℍ[ℝ], IsTestField univ w ∧
    IsConormal he u v σ w ∧ (∀ t y, σ t y = 0 → (t, y) ∉ F '' tsupport g → w t y = 0) ∧
    (∀ z ∈ U, ∀ b, ⟪w (F z).1 (F z).2, k' z b⟫ * a z = ⟪g z, b⟫) ∧
    (∀ Ω : Set (ℝ × Y), (∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → foot p ∈ F '' tsupport g → p ∈ Ω) →
      IsTestField Ω (spread σ d foot w)) ∧
    curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2) ≤ K * ∫ z, ‖g z‖ ^ 2

end SeibergWitten.VortexSurface
