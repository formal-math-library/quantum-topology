/-
The strips of lines that do not move.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckWall
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Slide
import Canon.Lemmas.SeibergWitten.VortexSurface.WalledStrip

/-!
# Still strips

The surface of a constant disc consists of strips between two handles. They do not move, and behind
the pages they follow the lines of a still field.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.neckTime`: the coordinate along the neck of a handle.
* `SeibergWitten.HeegaardPlug.AlignedField.IsStillStrip`: the strips of lines that do not move.
-/

open Complex HeegaardFloer Manifold Metric Set SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

namespace AlignedField

/-- The time in the neck of the handle `j` at the place `z` of a strip. -/
def neckTime (N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g) (z : ℂ) : ℝ :=
  (N.delay j + (1 - 2 * ε) * (edgeCoord (zeroSign j) z).re) / μ

/-- The strip of lines that do not move, between the handles `.inl i` and `.inr j`. The lines begin
at the points `x` of the curves, and they are straight in the first and in the last part of the
necks. On the axes of the handles the equation is that of the walls. -/
structure IsStillStrip (N : AlignedField F A H P ν ε δ μ B) (v : M → Fin 3 → ℝ)
    (y : SymmetricProductSpace S g) (x : Fin g ⊕ Fin g → ℝ) (a₀ b₁ : ℝ) (i j : Fin g) (K κ α : ℝ)
    (u : ℂ) (F₁ : ℂ → ℝ × M) (E : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (R : Set ℝ) (m c' : ℂ → ℝ)
    (A₁ A₁' Q : ℂ → ℂ →L[ℝ] ℂ) (y₀ y₁ y₂ y₃ : ℝ) : Prop
    extends IsWalledStrip N.isFrame (fun _ => v) K κ α (4 * μ) (conj u / u) F₁ E R m c' A₁ A₁' Q
      y₀ y₁ y₂ y₃ where
  norm_le : ‖u‖ ≤ K ∧ ‖u‖⁻¹ ≤ K
  lt_delay : (1 - 2 * ε) * y₀ < -N.delay (.inr j) ∧ (1 - 2 * ε) * y₃ < -N.delay (.inl i)
  add_eq (z : ℂ) (s : ℝ) : F₁ (z + s * I) = ((F₁ z).1 + (1 - 2 * ε) * s, (F₁ z).2) ∧
    E (z + s * I) = E z ∧ m (z + s * I) = m z ∧ c' (z + s * I) = c' z ∧ A₁ (z + s * I) = A₁ z ∧
    A₁' (z + s * I) = A₁' z ∧ Q (z + s * I) = Q z
  page (z : ℂ) (hz : z.re ∈ Icc 0 1) :
    F₁ z = F.pageMap (ε + (1 - 2 * ε : ℝ) * z, P (.inl i) (x (.inl i)))
  term (z : ℂ) (hz : z.re ∈ Icc 0 1) : Q z = 0
  frame (k : Fin g ⊕ Fin g) (hk : k = .inl i ∨ k = .inr j) (z : ℂ) (hz : z.re ∈ Ioo 0 1) (b : ℂ) :
    let u' : ℂ := k.elim (fun _ => u) fun _ => 1
    tangentVector N.frame (F₁ z) (E z b) = mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun y => F.pageMap (ε + (1 - 2 * ε : ℝ) * z, P k y)) (x k) (collarFrame (ν k) (x k) (u' * b))
  line (k : Fin g ⊕ Fin g) (hk : k = .inl i ∨ k = .inr j) (z : ℂ)
    (h : (edgeCoord (zeroSign k) z).re ≤ 0) (h' : 0 < N.neckTime k z) :
    let t : ℝ := -(1 - 2 * ε) * (edgeCoord (zeroSign k) z).re
    F₁ z = ((1 - 2 * ε) * z.im, N.line k ((N.guide k fun _ => x k).curve (0, t), t))
  wall (k : Fin g ⊕ Fin g) (hk : k = .inl i ∨ k = .inr j) (z : ℂ)
    (h : (edgeCoord (zeroSign k) z).re ≤ 0) (h' : 0 < N.neckTime k z) :
    let u' : ℂ := k.elim (fun _ => u) fun _ => 1
    let p := edgeCoord (zeroSign k) z
    let t : ℝ := -(1 - 2 * ε) * p.re
    let ξ (t : ℝ) : ℝ := neckCurve d (x k) ((N.delay k - t) / μ)
    let f (t : ℝ) : ℝ := neckDensity d (x k) ((N.delay k - t) / μ)
    F₁ z = ((1 - 2 * ε) * z.im, N.line k (ξ t, t)) ∧
      m z = edgeMass (1 - 2 * ε) d μ (N.delay k) (N.turn k) (fun q => ξ q.2)
        (fun q => (0, f q.2.2)) p ∧
      c' z = -zeroSign k * edgeShear (1 - 2 * ε) (N.turn k) (fun q => ξ q.2) p ∧ ∀ b : ℂ,
        tangentVector N.frame (F₁ z) (E z b) =
          ((0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line k) ((ξ t : ℂ), t)
            (turnFrame (N.turn k (ξ t, t)) ((u' * b).re / f t + (u' * b).im * I), (0 : ℝ))) :
              ℝ × EuclideanSpace ℝ (Fin 3))
  neck (k : Fin g ⊕ Fin g) (hk : k = .inl i ∨ k = .inr j) (z : ℂ)
    (h : N.neckTime k z ∈ Ioo 0 1 ∪ Ioo (d - 1) d) (b : ℂ) :
    let u' : ℂ := k.elim (fun _ => u) fun _ => 1
    let x' : ℝ := if N.neckTime k z < 1 then 0 else x k
    m z = 0 ∧ c' z = 0 ∧ tangentVector N.frame (F₁ z) (E z b) =
      ((0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck k) ((x' : ℂ), N.neckTime k z)
        (((u' * b).re / μ + zeroSign k * (u' * b).im / μ * I : ℂ), (0 : ℝ))) :
          ℝ × EuclideanSpace ℝ (Fin 3))
  abs_le (k : Fin g ⊕ Fin g) (hk : k = .inl i ∨ k = .inr j) (z : ℂ)
    (h : (edgeCoord (zeroSign k) z).re ≤ 0) (h' : 0 < N.neckTime k z) :
    |m z| ≤ K / (4 * μ) ∧ |c' z| ≤ K / (4 * μ)
  integral_neck (k : Fin g ⊕ Fin g) (hk : k = .inl i ∨ k = .inr j) (s : ℝ) :
    ∫ t in 0..d, m (edgeCoord (zeroSign k) ((μ * t - N.delay k) / (1 - 2 * ε) + s * I)) = 0
  axis (k : Fin g ⊕ Fin g) (hk : k = .inl i ∨ k = .inr j) (z : ℂ)
    (hz : z.re ∈ Ioo (y₁ - 8 * μ) (1 - y₂ + 8 * μ)) (h : N.neckTime k z ≤ 0) :
    let u' : ℂ := k.elim (fun _ => u) fun _ => 1
    (∃ r ∈ Ioc a₀ (H.radius 0), F₁ z = ((1 - 2 * ε) * z.im, N.handle k (spacePoint (r, 0)))) ∧
      ∀ b, A₁ z b = I * b ∧ A₁' z b = -b ∧ Q z b = c' z * (b - conj (u' * b) / u') +
        zeroSign k * m z * I * (conj (u' * b) / u')
  exists_axis (k : Fin g ⊕ Fin g) (hk : k = .inl i ∨ k = .inr j) (s r : ℝ)
    (hr : r ∈ Ioc b₁ (H.radius 0)) :
    ∃ z : ℂ, z.re ∈ Ioo y₀ (1 - y₃) ∧ F₁ z = (s, N.handle k (spacePoint (r, 0)))
  mem_stillLines (z : ℂ) (hz : z.re ∈ Ioo (y₁ - 8 * μ) (1 - y₂ + 8 * μ)) :
    (F₁ z).1 = (1 - 2 * ε) * z.im ∧ (F₁ z).2 ∈ N.stillLines y x ∧ ‖F.winding (F₁ z).2‖ = 1 ∧
      ∀ k, (F₁ z).2 ∉ N.handle k '' closedBall 0 a₀

end AlignedField

end SeibergWitten.HeegaardPlug
