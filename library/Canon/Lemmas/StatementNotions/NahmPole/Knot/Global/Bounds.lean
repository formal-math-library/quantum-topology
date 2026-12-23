/-
The bounds that a window of a chart provides for the conjugated linearisation.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Global.Shift
import Canon.Lemmas.Gauge.NahmPole.LocalModel.BlockSystem
import Canon.Lemmas.Analysis.DiracSystem.OpenSet

/-!
# Windows for the conjugated linearisation

Let `f` be smooth on the interior and differ from `κ log ρ` by a bounded function, `ρ` a distance
to a link.  A window is an open bounded set of coordinates in an oriented chart with a gauge and
an orthonormal coframe in which the system of `exp (-f) L exp f` bounds test fields in the
weights `y^ν` and its adjoint bounds them in the dual weights, up to one power of `y`.  A finite
cover of the manifold by windows gives the Fredholm property.

## Main definitions

* `KapustinWitten.IsLogWeight ρ κ f`: the function `f` stands for `κ log ρ`.
* `KapustinWitten.shiftedZero`: the term of order zero of the conjugated system.
* `KapustinWitten.HasForwardBound`, `KapustinWitten.HasAdjointBound`: the two bounds.
* `KapustinWitten.IsWindow`: a window.
-/

open Set MeasureTheory Filter Topology NahmPole
open scoped Manifold ContDiff Bundle RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]

/-- The function `f` stands for `κ log ρ`: it is smooth on the interior and differs from it by a
bounded function, `y df` is bounded in charts and `df` itself away from the zeros of `ρ`. -/
structure IsLogWeight (ρ : W → ℝ) (κ : ℝ) (f : W → ℝ) : Prop where
  /-- It is smooth on the interior. -/
  isInteriorSmooth : IsInteriorSmooth f
  /-- The product of `y` and its derivatives is bounded on compact sets of coordinates. -/
  exists_bound : ∀ φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W, ∀ L : Set Coord, IsCompact L →
    L ∩ {z | 0 ≤ z 3} ⊆ domain φ →
      ∃ B, ∀ z ∈ L, 0 < z 3 → ∀ μ, z 3 * |chartGrad φ f z μ| ≤ B
  /-- Its derivatives are bounded on compact sets of coordinates away from the zeros of `ρ`. -/
  exists_bound_off : ∀ φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W, ∀ L : Set Coord, IsCompact L →
    L ∩ {z | 0 ≤ z 3} ⊆ domain φ → (∀ z ∈ L, 0 ≤ z 3 → ρ (param φ z) ≠ 0) →
      ∃ B, ∀ z ∈ L, 0 < z 3 → ∀ μ, |chartGrad φ f z μ| ≤ B
  /-- It differs from `κ log ρ` by a bounded function. -/
  exists_sub_log : ∃ C, ∀ φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W, ∀ z ∈ domain φ, 0 < z 3 →
    |f (param φ z) - κ * Real.log (ρ (param φ z))| ≤ C

section Bounds

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The system `∑ a ∂ + β` on a field. -/
def firstOrder (a : Fin 4 → Coord → X →L[ℝ] X) (β : Coord → X →L[ℝ] X) (φ : Coord → X)
    (z : Coord) : X :=
  (∑ μ, a μ z (fderiv ℝ φ z (Pi.single μ 1))) + β z (φ z)

/-- The system bounds test fields on `O` above `y = 0` in the weight `y^ν`, up to one power
of `y`. -/
def HasForwardBound (O : Set Coord) (a : Fin 4 → Coord → X →L[ℝ] X) (β : Coord → X →L[ℝ] X)
    (ν : ℝ) : Prop :=
  ∃ C : ℝ, ∀ φ : Coord → X, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ O ∩ {z | 0 < z 3} →
      (∫ z, (z 3 ^ (-ν) * ‖φ z‖) ^ 2) +
          ∑ μ, ∫ z, (z 3 ^ (1 - ν) * ‖fderiv ℝ φ z (Pi.single μ 1)‖) ^ 2 ≤
        C * ((∫ z, (z 3 ^ (1 - ν) * ‖firstOrder a β φ z‖) ^ 2) +
          ∫ z, (z 3 ^ (1 - ν) * ‖φ z‖) ^ 2)

variable [FiniteDimensional ℝ X]

/-- The formal adjoint `β† - ∑ ∂ a†` of the system on a field. -/
def firstOrderAdj (a : Fin 4 → Coord → X →L[ℝ] X) (β : Coord → X →L[ℝ] X) (φ : Coord → X)
    (z : Coord) : X :=
  DiracSystem.adjointMap X (β z) (φ z) -
    ∑ μ, fderiv ℝ (fun x => DiracSystem.adjointMap X (a μ x) (φ x)) z (Pi.single μ 1)

/-- The adjoint bounds test fields on `O` above `y = 0` in the dual weight, up to one power
of `y`. -/
def HasAdjointBound (O : Set Coord) (a : Fin 4 → Coord → X →L[ℝ] X) (β : Coord → X →L[ℝ] X)
    (ν : ℝ) : Prop :=
  ∃ C : ℝ, ∀ φ : Coord → X, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ O ∩ {z | 0 < z 3} →
      (∫ z, (z 3 ^ (ν - 1) * ‖φ z‖) ^ 2) ≤
        C * ((∫ z, (z 3 ^ ν * ‖firstOrderAdj a β φ z‖) ^ 2) + ∫ z, (z 3 ^ ν * ‖φ z‖) ^ 2)

end Bounds

variable [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The term of order zero of the system of `exp (-f) L exp f`. -/
def shiftedZero (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (F : Fields P) (f : W → ℝ) (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι)
    (e : Coord → Matrix (Fin 4) (Fin 4) ℝ) (u v : Coord → 𝔸) (inc : V →ₗ[ℝ] 𝔸)
    (proj : 𝔸 →ₗ[ℝ] V) (z : Coord) : Blocks V →L[ℝ] Blocks V :=
  frameZero g F φ i e u v inc proj z + ∑ μ, chartGrad φ f z μ • frameSymbol e μ z

/-- The open set `O` is a **window** of the oriented chart `φ` for the conjugated linearisation
and the weight `ν`. -/
def IsWindow (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (o : Manifold.Orientation (𝓡∂ 4) W) (F : Fields P) (f : W → ℝ) (inc : V →ₗ[ℝ] 𝔸)
    (proj : 𝔸 →ₗ[ℝ] V) (ν : ℝ) (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι)
    (O : Set Coord) : Prop :=
  (IsOrientedChart o φ ∧ φ.source ⊆ P.baseSet i ∧ IsOpen O) ∧
    ∃ L : Set Coord, IsCompact L ∧ O ⊆ L ∧ L ∩ {z | 0 ≤ z 3} ⊆ domain φ ∧
    ∃ (e : Coord → Matrix (Fin 4) (Fin 4) ℝ) (u v : Coord → 𝔸), IsGaugedCoframe g φ G e u v ∧
      (∃ B, ∀ z ∈ O, 0 < z 3 → z 3 * ‖shiftedZero g F f φ i e u v inc proj z‖ ≤ B) ∧
      HasForwardBound O (frameSymbol (V := V) e) (shiftedZero g F f φ i e u v inc proj) ν ∧
      HasAdjointBound O (frameSymbol (V := V) e) (shiftedZero g F f φ i e u v inc proj) ν

end KapustinWitten

end
