/-
Normal sections of the surface of a holomorphic disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedField
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting

/-!
# Normal sections of the surface of a disc

A moving field that follows a holomorphic disc has a holomorphic surface, which runs into the zeros
of the field. Except near these zeros and near the closed orbits the surface has a normal section
for the direction of the field.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.IsDiscSection`: these sections.
-/

open Complex HeegaardFloer Manifold Metric SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The moving field `G` follows the disc `q`, whose points near the edges have the coordinates `X`
in the collars. Except in the balls of radius `r` about the zeros the unit field `v` is the
direction of `G` near the surface of the disc. In the set `Ω` the section `σ` is a normal section of
this surface, with the retraction `foot`. Other zeros are on the short orbit. -/
structure AlignedField.IsDiscSection (N : AlignedField F A H P ν ε δ μ B) (K κ ℓ η r : ℝ)
    (q : ℂ → SymmetricProductSpace S g) (X : Fin g ⊕ Fin g → ℂ → ℂ) (G : ℝ → ExactField o)
    (ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) (V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ)
    (u : (y : M) → TangentSpace (𝓡 3) y) (v : ℝ → M → Fin 3 → ℝ) (Ω : Set (ℝ × M))
    (σ P' B' : ℝ → M → ℍ[ℝ]) (d' : ℝ) (foot : ℝ × M → ℝ × M) (R : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) :
    Prop where
  isGuided : N.IsGuided K κ ℓ η q G ξ V
  curve_eq (j : Fin g ⊕ Fin g) (s t : ℝ) (ht : t ∈ Ioc (-ℓ) 0) :
    ξ j (s, t) = X j ((μ - t + s * I) / (1 - 2 * ε + 2 * μ : ℝ))
  isCurveSetting : IsCurveSetting N.isFrame u v Ω σ P' B' d' foot R
  eventually_field_eq (p : ℝ × M) (hp : p ∈ N.surface q ξ)
    (hr : ∀ i, p.2 ∉ N.handle i '' closedBall 0 r) :
    ∀ᶠ x in 𝓝 p, ∃ k : ℝ, 0 < k ∧ (G x.1).field x.2 = k • v x.1 x.2
  eq_zero_iff (p : ℝ × M) (hp : p ∈ interior Ω) (h0 : F.winding p.2 ≠ 0) :
    σ p.1 p.2 = 0 ↔ p ∈ N.surface q ξ

end SeibergWitten.HeegaardPlug
