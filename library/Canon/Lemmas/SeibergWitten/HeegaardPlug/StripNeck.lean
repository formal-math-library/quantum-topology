/-
Strips of lines that do not move, between the pages and the axes of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeWall
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillStrip

/-!
# Strips of lines at rest

A line between a page and the axis of a handle that does not move gives a strip. Its normal vectors
and its wall depend only on the line and on the density of the lines near it.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.FollowsNeck`: strips in the neck of a handle.
* `SeibergWitten.HeegaardPlug.AlignedField.FollowsLine`: strips between a page and an axis.
-/

open Complex HeegaardFloer Manifold SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- At the place `z` in the neck of the handle `k` a strip follows a line that does not move. At the
time `t` of the neck the line is at the point `x t`, and it has the density `f t` and the speed
`l t`. The number `u` turns the normal vectors. -/
structure AlignedField.FollowsNeck (N : AlignedField F A H P ν ε δ μ B)
    (e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y) (k : Fin g ⊕ Fin g) (u : ℂ) (x f l : ℝ → ℝ)
    (F₁ : ℂ → ℝ × M) (E : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (m c' : ℂ → ℝ) (A₁ A₁' Q : ℂ → ℂ →L[ℝ] ℂ) (z : ℂ) :
    Prop where
  eq : F₁ z = ((1 - 2 * ε) * z.im, N.neck k (x (N.neckTime k z), N.neckTime k z))
  mass : m z = (1 - 2 * ε) / μ * logDeriv f (N.neckTime k z)
  shear : c' z = 0
  frame (b : ℂ) : let t := N.neckTime k z
    tangentVector e (F₁ z) (E z b) = ((0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck k) ((x t : ℂ), t)
      (((u * b).re / (μ * f t) + zeroSign k * (u * b).im / μ * I : ℂ), (0 : ℝ))) :
        ℝ × EuclideanSpace ℝ (Fin 3))
  lead (b : ℂ) : A₁ z b = I * b
  turn (b : ℂ) : A₁' z b = -(l (N.neckTime k z) * b)
  term (b : ℂ) : Q z b = zeroSign k * m z * I * (conj (u * b) / u)

/-- At the place `z` between the page and the axis of the handle `k` a strip follows a line that
does not move. At the time `t` the line has the real place `ξ t`, and the number `f t` scales the
frame of its normal plane. The number `u` turns the normal vectors. -/
structure AlignedField.FollowsLine (N : AlignedField F A H P ν ε δ μ B)
    (e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y) (k : Fin g ⊕ Fin g) (u : ℂ) (ξ f : ℝ → ℝ)
    (F₁ : ℂ → ℝ × M) (E : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (m c' : ℂ → ℝ) (z : ℂ) : Prop where
  eq : let t := -(1 - 2 * ε) * (edgeCoord (zeroSign k) z).re
    F₁ z = ((1 - 2 * ε) * z.im, N.line k (ξ t, t))
  mass : m z = edgeMass (1 - 2 * ε) d μ (N.delay k) (N.turn k) (fun q => ξ q.2)
    (fun q => (0, f q.2.2)) (edgeCoord (zeroSign k) z)
  shear : c' z = -zeroSign k * edgeShear (1 - 2 * ε) (N.turn k) (fun q => ξ q.2)
    (edgeCoord (zeroSign k) z)
  frame (b : ℂ) : let t := -(1 - 2 * ε) * (edgeCoord (zeroSign k) z).re
    tangentVector e (F₁ z) (E z b) = ((0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line k) ((ξ t : ℂ), t)
      (turnFrame (N.turn k (ξ t, t)) ((u * b).re / f t + (u * b).im * I), (0 : ℝ))) :
        ℝ × EuclideanSpace ℝ (Fin 3))

end SeibergWitten.HeegaardPlug
