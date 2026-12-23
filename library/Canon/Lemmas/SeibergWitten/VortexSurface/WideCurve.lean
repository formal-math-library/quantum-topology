/-
Holomorphic curves with functions on a wide strip.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.EdgeCutoffs
import Canon.Lemmas.FloerAnalysis.SquareStrip.HighWalls
import Canon.Lemmas.SeibergWitten.VortexSurface.ConcentratedField
import Canon.Lemmas.SeibergWitten.VortexSurface.CoupledModes
import Canon.Lemmas.SeibergWitten.VortexSurface.WideLift

/-!
# Curves with wide strips

We collect the data of a holomorphic curve in a product and its functions on a wide strip, together
with the approximate solutions of the monopole equations near it.

## Main definitions

* `SeibergWitten.VortexSurface.WideCurve`: the data.
* `SeibergWitten.VortexSurface.WideCurve.IsWide`: the conditions for the curve and its functions.
* `SeibergWitten.VortexSurface.WideCurve.mode`, `SeibergWitten.VortexSurface.WideCurve.comode`: the
  modes of functions on the strip.
* `SeibergWitten.VortexSurface.WideCurve.IsStartClass`: approximate solutions near the curve.
-/

open Complex FloerAnalysis Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface SeibergWitten.LargeField
open SeibergWitten.VortexLine Set
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- The data of a holomorphic curve and of its functions on a wide strip: the letters of
`IsCurveSetting` and `IsWideLift`, the strength `μ` of the vortices along the curve, and a weight
`w` that is positive only in the region `Ω`. -/
structure WideCurve (Y : Type*) (g : ℕ) where
  /-- The moving unit field. -/
  v : ℝ → Y → Fin 3 → ℝ
  /-- The region of the curve. -/
  Ω : Set (ℝ × Y)
  /-- The section that vanishes on the curve. -/
  σ : ℝ → Y → ℍ[ℝ]
  /-- The connection of the section. -/
  P : ℝ → Y → ℍ[ℝ]
  /-- The spinor of the section. -/
  B : ℝ → Y → ℍ[ℝ]
  /-- The width of a tube about the curve. -/
  d : ℝ
  /-- The retraction of the tube. -/
  foot : ℝ × Y → ℝ × Y
  /-- The differential of the retraction. -/
  R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]
  /-- The strength of the vortices. -/
  μ : ℝ → Y → ℝ
  /-- The weight of the region. -/
  w : ℝ → Y → ℝ
  /-- The places of the strip that are left out. -/
  Z : Set ℂ
  /-- The projection to the strip. -/
  π : ℝ × Y → ℂ
  /-- The normal fields of functions on the strip. -/
  L : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]
  /-- The values of the linearised equation. -/
  L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]
  /-- The potential on the strip. -/
  S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)
  /-- The walls behind the edges. -/
  m : Fin g → ℝ × ℝ →ᵇ ℝ
  /-- The shear of the walls. -/
  c : Fin g → ℝ × ℝ →ᵇ ℝ
  /-- The coefficient of the derivative in the time. -/
  A : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)
  /-- The term of order zero. -/
  C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g n : ℕ}

namespace WideCurve

/-- The curve is as in `IsCurveSetting`, and its functions are those on the wide strip
`[α, β] × ℝ`. The walls have the scale `r`. They grow slowly, with the constant `κ`, and have
barriers of height `h`, with a margin `r` behind them. The potential on `[0, 1] × ℝ` is bounded by
`A`. -/
structure IsWide (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (K κ A r ℓ α β h : ℝ) (p q q' : Fin g → Bool → ℝ)
    (Q : WideCurve Y g) : Prop where
  isCurveSetting : IsCurveSetting he u Q.v Q.Ω Q.σ Q.P Q.B Q.d Q.foot Q.R
  isTransverseSection : IsTransverseSection he u Q.v Q.σ
  isWideLift : IsWideLift r ℓ Q.Z p q' he u Q.v Q.Ω Q.σ Q.P Q.B Q.d Q.foot K Q.π Q.L Q.L' Q.S Q.m
    Q.c Q.A Q.C
  exists_isSlowWall : ∃ (D : Fin g → Set ℝ) (m' c' : Fin g → ℝ × ℝ →ᵇ ℝ), ∀ j,
    IsSlowWall K κ r α β (D j) (Q.m j) (m' j) (Q.c j) (c' j) ∧
      IsHighWall r α β (D j) (Q.m j) (q j) (q' j)
  hasBarriers : HasBarriers r α β h Q.m Q.c p q q'
  norm_le : ‖Q.S‖ ≤ A
  strength : HasBoundedDerivs e Q.μ
  exists_le_strength : ∃ m₀ > 0, ∀ t y, m₀ ≤ Q.μ t y
  exists_strength_sub_le : ∃ M, ∀ p ∈ Q.Ω, |Q.μ p.1 p.2 - 1| ≤ M * ‖Q.σ p.1 p.2‖ ^ 2
  weight : HasBoundedDerivs e Q.w
  mem_of_weight_pos (t : ℝ) (y : Y) (h : 0 < Q.w t y) : (t, y) ∈ Q.Ω
  le_weight (t : ℝ) (y : Y) (h0 : Q.σ t y = 0) (j : Fin g)
    (h : Q.π (t, y) ∈ stripPart r Q.Z q' j) : 5 ≤ Q.w t y

/-- The mode of the first type of a function on the strip, at the scale `ρ`. -/
def mode (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (κ : ℝ) (f : ℂ → ℝ) (ρ : ℝ) (Q : WideCurve Y g)
    (a : ℂ → EuclideanSpace ℂ (Fin g)) : ℝ → Y → SpinorPair :=
  unitMode he u Q.v κ f Q.σ Q.d Q.foot (fun t y => Q.L (t, y) (a (Q.π (t, y)))) ρ

/-- The mode of the second type of a function on the strip, at the scale `ρ`. -/
def comode (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (κ : ℝ) (f : ℂ → ℝ) (ρ : ℝ) (Q : WideCurve Y g)
    (a : ℂ → EuclideanSpace ℂ (Fin g)) : ℝ → Y → SpinorPair :=
  unitComode he u κ f Q.σ Q.d Q.foot (fun t y => Q.L' (t, y) (a (Q.π (t, y)))) ρ

/-- The linearised equation of the curve, for functions on the strip. -/
def operator (Q : WideCurve Y g) (a : ℂ → EuclideanSpace ℂ (Fin g)) :
    ℂ → EuclideanSpace ℂ (Fin g) :=
  planeOperator (fun _ => -(I • .id ℝ (EuclideanSpace ℂ (Fin g)))) Q.A Q.C a

/-- The difference between the linearised equation of the curve and the operator on the wide strip,
between the edges and the numbers `p j`. -/
def rest (p : Fin g → Bool → ℝ) (Q : WideCurve Y g) (a : ℂ → EuclideanSpace ℂ (Fin g)) (z : ℂ) :
    EuclideanSpace ℂ (Fin g) :=
  .toLp 2 fun j => {z : ℂ | z.re ∈ Icc (p j false) (p j true) \ Icc 0 1}.indicator
    (fun z => Q.operator a z j - wideOperator Q.S Q.m Q.c a z j) z

/-- The fields `A` and `φ` are smooth, and within `δ` of the vortices of the scale `ρ` along the
curve. -/
structure IsNear (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (κ : ℝ) (f : ℂ → ℝ) (δ ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ])
    (Q : WideCurve Y g) : Prop where
  contMDiff_form : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2
  contMDiff_spinor : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2
  norm_sub_le (p : ℝ × Y) (hp : p ∈ Q.Ω) :
    ‖A p.1 p.2 - (vortexForm he u Q.v f ρ Q.P Q.σ p.1 p.2 + strengthForm e Q.v Q.μ p.1 p.2)‖ ≤ δ ∧
      ‖φ p.1 p.2 - √(Q.μ p.1 p.2) • vortexSpinor κ f ρ Q.σ Q.B p.1 p.2‖ ≤ δ

end WideCurve

/-- The formal adjoint of the linearised equations at `(A, φ)`, with the multiples `c i` of the
further fields `G i`. -/
def borderedHessian (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (A φ : ℝ → Y → ℍ[ℝ]) (G : Fin n → ℝ → Y → SpinorPair)
    (V : ℝ → Y → SpinorPair) (c : Fin n → ℝ) (t : ℝ) (y : Y) : SpinorPair :=
  pathHessian he u (-1) A φ V t y + ∑ i, c i • G i t y

/-- The pairs of fields `A`, `φ` with `Start δ ρ A φ` are near the vortices along the curve. There
are more of them for larger `δ`. The formal adjoint of the linearised equations at them, with the
further fields `G i ρ`, is bounded below, also beside a field that is concentrated on the part `Z₀`
of the curve. Functions on the strip that vanish on `Z` and behind the numbers `q j` are fields on
this part, and the fields `G i ρ` are zero near the strip. -/
structure WideCurve.IsStartClass (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (κ : ℝ) (f : ℂ → ℝ) (K r : ℝ) (q q' : Fin g → Bool → ℝ)
    (Z₀ : Set (ℝ × Y)) (G : Fin n → ℝ → ℝ → Y → SpinorPair)
    (Start : ℝ → ℝ → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → Prop) (Q : WideCurve Y g) : Prop where
  mono {δ δ' ρ : ℝ} {A φ : ℝ → Y → ℍ[ℝ]} (h : Start δ ρ A φ) (hδ : δ ≤ δ') : Start δ' ρ A φ
  isNear {δ ρ : ℝ} {A φ : ℝ → Y → ℍ[ℝ]} (h : Start δ ρ A φ) : Q.IsNear he u κ f δ ρ A φ
  apply_eq_zero {t : ℝ} {y : Y} (h0 : Q.σ t y = 0) (h : (t, y) ∉ Z₀)
    {b : EuclideanSpace ℂ (Fin g)}
    (hb : ∀ j, Q.π (t, y) ∈ Q.Z ∨ (Q.π (t, y)).re ∉ Ioo (q j false) (q j true) → b j = 0) :
    Q.L (t, y) b = 0
  isTestField (i : Fin n) (ρ : ℝ) : IsTestField univ (G i ρ)
  exists_pathMean_column_le (i : Fin n) : ∃ C, ∀ ρ, 1 ≤ ρ → pathMean e (G i ρ) ≤ C
  column_eq_zero {t : ℝ} {y : Y} (h : ‖Q.σ t y‖ < Q.d) {j : Fin g}
    (hj : Q.π (Q.foot (t, y)) ∈ stripPart r Q.Z q' j) (i : Fin n) (ρ : ℝ) : G i ρ t y = 0
  exists_pathMean_le (γ : ℝ) (D : (ℝ → Y → ℝ) → ℝ) (hγ : 0 < γ) : ∃ K' δ ρ₀ : ℝ, 0 < δ ∧
    ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ → Start δ ρ A φ →
      ∀ (V F : ℝ → Y → SpinorPair) (c : Fin n → ℝ) (s : ℝ), IsTestField univ V →
        IsConcentratedField e Q.σ Z₀ D ρ s F → pathMean e V + ‖c‖ ≤
          K' * pathMean e (fun t y => borderedHessian he u A φ (fun i => G i ρ) V c t y + F t y) +
            K * pathMean e F + γ * s

end SeibergWitten.VortexSurface
