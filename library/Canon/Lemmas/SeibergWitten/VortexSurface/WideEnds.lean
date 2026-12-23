/-
The ends of the wide strip of a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.WideSize

/-!
# The ends of a wide strip

Behind the barriers the wide strip of a holomorphic curve ends. There the curve goes on to zeros of
the field. Near these zeros variations are bounded by the linearised equations, up to their size in
a region before the end of the strip, where they are seen by functions on the strip.

## Main definitions

* `SeibergWitten.VortexSurface.WideCurve.HasEnds`: the curve near the ends of the strip.
* `SeibergWitten.VortexSurface.WideCurve.HasEndBound`: variations near these ends are bounded.
-/

open Manifold MeasureTheory
open FurtherProofs.MonopoleKnot Set
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.WideCurve

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] {g n : ℕ}
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The ends of the wide strip, behind the numbers `p j`. There the walls are at least `r⁻¹`, and
they do not depend on the time. The function `b` is one near the numbers `q' j`, and there
variations are bounded by the linearised equations, up to `η` times their size where `ψ` is not
zero. At these places they are seen by functions on the strip. -/
structure HasEnds (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (K η Λ r : ℝ) (p q' : Fin g → Bool → ℝ)
    (b ψ : ℝ → Y → ℝ) (Start : ℝ → ℝ → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → Prop)
    (X : WideCurve Y g) : Prop where
  left {j : Fin g} {s : ℝ} (hs : s ∈ Icc (q' j false) (p j false)) (t : ℝ) :
    X.m j (s, t) = X.m j (s, 0) ∧ r⁻¹ ≤ X.m j (s, t) ∧ X.c j (s, t) = 0
  right {j : Fin g} {s : ℝ} (hs : s ∈ Icc (p j true) (q' j true)) (t : ℝ) :
    X.m j (s, t) = X.m j (s, 0) ∧ r⁻¹ ≤ -X.m j (s, t) ∧ X.c j (s, t) = 0
  hasBoundedDerivs : HasBoundedDerivs e b
  mem_Icc (t : ℝ) (y : Y) : b t y ∈ Icc (0 : ℝ) 1
  apply_eq_zero {t : ℝ} {y : Y} (h : ‖X.σ t y‖ < X.d) (hb : b t y ≠ 1)
    {c : EuclideanSpace ℂ (Fin g)} (hc : ∀ j,
      (X.π (X.foot (t, y))).re ∈ Icc (q' j false + r) (q' j true - r) → c j = 0) :
    X.L' (X.foot (t, y)) c = 0
  isInner : X.IsInner he u Λ (fun j => {z : ℂ | z.re ∈
    Icc (q' j false + r) (p j false - r) ∪ Icc (p j true + r) (q' j true - r)}) ψ
  curveIntegral_le {c : ℂ → EuclideanSpace ℂ (Fin g)} (hc : Continuous c)
    (hcs : HasCompactSupport c) (h : ∀ j, tsupport (fun z => c z j) ⊆
      stripPart r X.Z q' j \ {z : ℂ | z.re ∈ Ioo (q' j false + r) (q' j true - r)}) :
    curveIntegral e X.σ X.foot (fun t y => ‖X.L' (t, y) (c (X.π (t, y)))‖ ^ 2) ≤
      K / Λ * ∫ z, ‖c z‖ ^ 2
  exists_pathMean_le {ε : ℝ} (hε : 0 < ε) : ∃ δ ρ₀ : ℝ, 0 < δ ∧
    ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair), ρ₀ ≤ ρ → Start δ ρ A φ →
      IsTestField univ V → pathMean e (fun t y => b t y • V t y) ≤
        K * (r * pathMean e (fun t y => b t y • pathHessian he u (-1) A φ V t y) +
          η * pathMean e fun t y => ψ t y • V t y) +
            ε * (pathMean e V + pathMean e (pathHessian he u (-1) A φ V))

/-- Near the ends `q' j` of the wide strip variations are bounded by the linearised equations at the
scale `r`, and by their products with functions between the numbers `p j`. The function `b` is one
near these ends. -/
structure HasEndBound (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (κ : ℝ) (f : ℂ → ℝ) (C r : ℝ) (p q' : Fin g → Bool → ℝ)
    (b : ℝ → Y → ℝ) (G : Fin n → ℝ → ℝ → Y → SpinorPair)
    (Start : ℝ → ℝ → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → Prop) (X : WideCurve Y g) : Prop where
  hasBoundedDerivs : HasBoundedDerivs e b
  mem_Icc (t : ℝ) (y : Y) : b t y ∈ Icc (0 : ℝ) 1
  apply_eq_zero {t : ℝ} {y : Y} (h : ‖X.σ t y‖ < X.d) (hb : b t y ≠ 1)
    {c : EuclideanSpace ℂ (Fin g)}
    (hc : ∀ j, (X.π (X.foot (t, y))).re ∈ Icc (q' j false) (q' j true) → c j = 0) :
    X.L' (X.foot (t, y)) c = 0
  exists_pathMean_le {ε : ℝ} (hε : 0 < ε) : ∃ δ ρ₀ : ℝ, 0 < δ ∧
    ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ → Start δ ρ A φ →
      ∀ (V : ℝ → Y → SpinorPair) (v : Fin n → ℝ), IsTestField univ V →
        ∃ c : ℂ → EuclideanSpace ℂ (Fin g), ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧
          (∀ j z, c z j ≠ 0 → z.re ∈ Icc (p j false) (p j true) \ Icc 0 1) ∧ ∫ z, ‖c z‖ ^ 2 ≤ 1 ∧
          let ℓ := borderedHessian he u A φ (fun i => G i ρ) V v
          pathMean e (fun t y => b t y • V t y) ≤ C * (r * pathMean e ℓ + ∫ p : ℝ × Y,
            ⟪V p.1 p.2, X.comode he u κ f ρ c p.1 p.2⟫ ∂(volume.prod (frameVolume e))) +
              ε * (pathMean e V + pathMean e ℓ)

end SeibergWitten.VortexSurface.WideCurve
