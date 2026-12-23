/-
Solutions of the Seiberg-Witten equations near rigid surfaces.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelSection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceClocks
import Canon.Lemmas.SeibergWitten.VortexEnd.ExactLines

/-!
# Solutions near rigid surfaces

We look for solutions of the Seiberg-Witten equations near a rigid surface. The perturbation is a
large multiple of the moving field that follows the surface. It rests at early and late times. In a
tube about the short orbit it does not move.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.tube`: the tube.
* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.perturbation`: the perturbation.
* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.AreLines`: the solutions.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η δ₁ η₁ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o}
  {q : ℂ → SymmetricProductSpace S g} {x : SymmetricProductSpace S g} {k m n : ℕ} {σ₀ : Option ℂ}
  (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀)

/-- The tube about the short orbit. -/
def AlignedField.RigidSurface.tube : VortexLine.LinearTube N.frame :=
  (F.short.congr R.frame_eq).shrink R.radius_pos R.radius_le

/-- The moving field as a perturbation of the strength `r`. In both directions it moves up to the
time `log r ^ 2` and then comes to rest. -/
def AlignedField.RigidSurface.perturbation (r t : ℝ) : M → Fin 3 → ℝ :=
  r • stoppedField R.field G₁ G₂ (Real.log r ^ 2) t

/-- For large `r` the path `z r` is an exact solution near the surface, for the perturbation of the
strength `r`. Its ends `x₁ r` and `x₂ r` are near the generators `[x, k]` and `[y, m]`, and the
integrals of their curvature are bounded. -/
structure AlignedField.RigidSurface.AreLines [T2Space M] [CompactSpace M]
    (y : SymmetricProductSpace S g) (ε₀ : ℝ) (x₁ x₂ : ℝ → MonopoleFloer.Field M)
    (z : ℝ → ℝ → MonopoleFloer.Field M) : Prop
    extends R.still.AreLines R.unit (fun _ : Unit => R.tube) R.ends (N.surfaceWith q R.curve σ₀)
      R.zeros R.weight R.test R.perturbation x₁ x₂ z where
  eventually_hasLabel : ∀ᶠ r in atTop,
    F.HasLabel (direction N.isFrame u) ε₀ x k ((x₁ r).1, (√r)⁻¹ • (x₁ r).2) ∧
      F.HasLabel (direction N.isFrame u) ε₀ y m ((x₂ r).1, (√r)⁻¹ • (x₂ r).2)
  exists_integral_le : ∃ D, ∀ᶠ r in atTop, ∀ p ∈ ({x₁ r, x₂ r} : Set (MonopoleFloer.Field M)),
    ∫ q, ‖starCurvature N.isFrame u p.1 q‖ ∂frameVolume N.frame ≤ D

end SeibergWitten.HeegaardPlug
