/-
The setting of Gromov's compactness theorem for holomorphic curves with boundary.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Setting
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.Concentration
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Holomorphic curves on the plane and the half plane

All local work in Gromov's compactness theorem takes place on one of two parts `S` of the plane
with coordinates `(s, t)`: the whole plane and the right half plane `0 ≤ s`, whose edge goes into
the boundary set `L`.  The target is embedded by `e` in a normed space `W`, and the taming form
is given there by a continuous field `Ω` of bilinear forms, so that energies depend on first
derivatives of `e ∘ v` alone.  The structures form one sequence with its limit, indexed by
`Option ℕ`, the limit being `none`.

## Main definitions

* `Symplectic.GromovCompactness.halfPlane`, `IsCurveSide`: the parts of the plane.
* `Symplectic.GromovCompactness.IsHolomorphicOn L J S D v`: holomorphic on the part of `S` in `D`.
* `Symplectic.GromovCompactness.IsCurveSetting L e Ω J`: the hypotheses on target and structures.
* `Symplectic.GromovCompactness.energyOn Ω e S v A`: the energy on the part of `S` in `A`.
* `Symplectic.GromovCompactness.TendstoSmoothlyOn`, `HasMassAt`, `IsBubbleSeq`: convergence,
  the energy that concentrates at a point, and a sequence with one point of concentration.
-/

open Set Filter Metric MeasureTheory FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

/-- The closed right half of the plane. -/
def halfPlane : Set (ℝ × ℝ) := Ici 0 ×ˢ univ

/-- The part `S` is the whole plane or the closed right half plane. -/
def IsCurveSide (S : Set (ℝ × ℝ)) : Prop := S = univ ∨ S = halfPlane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The map `v` solves `∂v/∂s + J ∂v/∂t = 0` on the interior of `S` inside the open set `D`, is
smooth up to the edge of `S` there, and sends that edge into `L`. -/
structure IsHolomorphicOn (L : Set X)
    (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (S D : Set (ℝ × ℝ)) (v : ℝ × ℝ → X) : Prop where
  /-- The domain is open in the plane. -/
  isOpen : IsOpen D
  /-- The map is smooth up to the edge. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ v (D ∩ S)
  /-- The Cauchy-Riemann equation holds inside. -/
  equation : ∀ z ∈ D ∩ interior S,
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z (1, 0) +
      J (v z) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z (0, 1)) = 0
  /-- The edge goes into the boundary set. -/
  edge : ∀ z ∈ D ∩ S, z ∉ interior S → v z ∈ L

/-- The tangent vector `ξ` at `x`, pushed into the space of the embedding. -/
def pushTangent (e : X → W) (x : X) (ξ : TangentSpace 𝓘(ℝ, E) x) : W :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) e x ξ

/-- The hypotheses on target and structures: `e` embeds the compact manifold and straightens `L`;
the structures form a family for compactness, converge in charts to `J none`, and are tamed by
the continuous alternating field `Ω` with one constant. -/
structure IsCurveSetting [IsManifold 𝓘(ℝ, E) ∞ X] (L : Set X) (e : X → W)
    (Ω : X → W →L[ℝ] W →L[ℝ] ℝ)
    (J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) : Prop where
  /-- The manifold is compact. -/
  compact : IsCompact (univ : Set X)
  /-- The target, with no second boundary set. -/
  target : IsStripTarget (E := E) L (∅ : Set X) e
  /-- The structures are a family for compactness. -/
  family : IsStructureFamily L (∅ : Set X) fun i _ => J i
  /-- The coefficients converge to those of the limit, locally uniformly in each chart. -/
  tendsto : ∀ (x : X), ∀ y ∈ (chartAt E x).target,
    Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (fun _ => J (some p.1)) (0, p.2))
      (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (fun _ => J none) (0, y)))
  /-- The taming field is continuous. -/
  continuous_form : Continuous Ω
  /-- The taming field is alternating. -/
  form_self : ∀ x w, Ω x w w = 0
  /-- It tames all the structures with one constant. -/
  tamed : ∃ c > 0, ∀ i (x : X) (ξ : TangentSpace 𝓘(ℝ, E) x),
    c * (‖pushTangent e x ξ‖ ^ 2 + ‖pushTangent e x (J i x ξ)‖ ^ 2) ≤
      Ω x (pushTangent e x ξ) (pushTangent e x (J i x ξ))

/-- The density of the energy of `v` at a point of `S`. -/
def energyDensity (Ω : X → W →L[ℝ] W →L[ℝ] ℝ) (e : X → W) (S : Set (ℝ × ℝ)) (v : ℝ × ℝ → X)
    (z : ℝ × ℝ) : ℝ :=
  Ω (v z) (fderivWithin ℝ (e ∘ v) S z (1, 0)) (fderivWithin ℝ (e ∘ v) S z (0, 1))

/-- The energy of `v` on the part of `S` in `A`. -/
def energyOn (Ω : X → W →L[ℝ] W →L[ℝ] ℝ) (e : X → W) (S : Set (ℝ × ℝ)) (v : ℝ × ℝ → X)
    (A : Set (ℝ × ℝ)) : ℝ≥0∞ :=
  ∫⁻ z in S ∩ A, ENNReal.ofReal (energyDensity Ω e S v z)

/-- The maps `v n` converge to `w` with all derivatives, locally uniformly on the part of `S`
in `U`, read in the space of the embedding. -/
def TendstoSmoothlyOn (e : X → W) (S U : Set (ℝ × ℝ)) (v : ℕ → ℝ × ℝ → X) (w : ℝ × ℝ → X) :
    Prop :=
  ∀ k : ℕ, TendstoLocallyUniformlyOn (fun n => iteratedFDerivWithin ℝ k (e ∘ v n) S)
    (iteratedFDerivWithin ℝ k (e ∘ w) S) atTop (U ∩ S)

/-- The amount `m` of energy concentrates at `z`: squares about `z` eventually carry nearly
`m`, the better the smaller they are. -/
def HasMassAt (Ω : X → W →L[ℝ] W →L[ℝ] ℝ) (e : X → W) (S : Set (ℝ × ℝ)) (v : ℕ → ℝ × ℝ → X)
    (z : ℝ × ℝ) (m : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Ioc (0 : ℝ) δ, ∀ᶠ n in atTop,
    |(energyOn Ω e S (v n) (closedBall z r)).toReal - m| ≤ ε

/-- A sequence with one point of concentration at the origin: on the square of half side `ρ` the
maps `v n` are holomorphic for `J (some n)`, of finite energy, converge off the origin to the
holomorphic map `w` of the whole square, and the amount `m > 0` concentrates at the origin. -/
structure IsBubbleSeq [IsManifold 𝓘(ℝ, E) ∞ X] (L : Set X) (e : X → W)
    (Ω : X → W →L[ℝ] W →L[ℝ] ℝ)
    (J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (S : Set (ℝ × ℝ)) (ρ : ℝ) (v : ℕ → ℝ × ℝ → X) (w : ℝ × ℝ → X) (m : ℝ) : Prop where
  /-- The side is the plane or the half plane. -/
  side : IsCurveSide S
  /-- The square is not empty. -/
  pos : 0 < ρ
  /-- The maps are holomorphic. -/
  holomorphic : ∀ n, IsHolomorphicOn L (J (some n)) S (ball 0 ρ) (v n)
  /-- Their energies on the square are finite. -/
  finite : ∀ n, energyOn Ω e S (v n) (ball 0 ρ) ≠ ⊤
  /-- The limit is holomorphic on the whole square. -/
  limit : IsHolomorphicOn L (J none) S (ball 0 ρ) w
  /-- Off the origin the maps converge with all derivatives. -/
  tendsto : TendstoSmoothlyOn e S (ball 0 ρ \ {0}) v w
  /-- Some energy concentrates. -/
  mass_pos : 0 < m
  /-- It is `m`. -/
  mass : HasMassAt Ω e S v 0 m

end Symplectic.GromovCompactness
