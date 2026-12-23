/-
Lemmas only: families of curves with weights, as they occur along a path of a perturbation scheme.
-/
import Canon.Geometry.SkeinCount.Crossing
import Canon.Geometry.SkeinCount.CurveSpace

/-!
# Weighted schemes

The count of curves is compared along paths of parameters.  What the comparison needs of the curves
of a path is collected in `SkeinsOnBranes.WeightedScheme`: an almost complex structure at each
parameter, for which the curves are holomorphic along their boundary, and their weights, of which
only sums over small open sets matter.

This file contains auxiliary definitions only.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

/-- The map **goes to `(X, L_s)`**: its boundary goes to the Lagrangian, that of its nodal domain
included, so that elliptic nodes go there too. -/
def NodalMap.IsMapTo (u : NodalMap E X) (B : BraneFamily σ IM M) (s : ℝ) : Prop :=
  MapsTo u.toFun ((𝓡∂ 2).boundary u.carrier) (range (B.map s)) ∧
    ∀ p, s(p, p) ∈ u.nodes → u.toFun p ∈ range (B.map s)

/-- A **weighted scheme** for a family of branes: a space of parameters, each with a time, a tame
almost complex structure compatible with the brane of that time and a set of weighted curves with
boundary on the brane, holomorphic along it. -/
structure WeightedScheme (B : BraneFamily σ IM M) where
  /-- The parameters. -/
  Param : Type
  [paramTopology : TopologicalSpace Param]
  /-- The time of a parameter. -/
  time : Param → ℝ
  continuous_time : Continuous time
  /-- The almost complex structure of a parameter. -/
  almostComplex : Param → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x
  isAlmostComplex : ∀ l, IsAlmostComplexStructure (almostComplex l)
  isTamed : ∀ l, (σ (time l)).IsTamed (almostComplex l)
  isCompatible : ∀ l, B.IsCompatible (time l) (almostComplex l)
  /-- The space of curves. -/
  Point : Type*
  [pointTopology : TopologicalSpace Point]
  [pointT2 : T2Space Point]
  /-- The curve that a point names. -/
  curve : Point → NodalMap E X
  curve_injective : ∀ c c', (curve c).Isomorphic (curve c') → c = c'
  hasCurveTopology : HasCurveTopology curve
  /-- The curves of a parameter. -/
  moduli : Param → Set Point
  isMapTo : ∀ l, ∀ c ∈ moduli l, (curve c).IsMapTo B (time l)
  isHolomorphicAlongBoundary :
    ∀ l, ∀ c ∈ moduli l, (curve c).IsHolomorphicOn (almostComplex l) ((𝓡∂ 2).boundary _)
  /-- The weights. -/
  weight : Param → Point → ℤ

namespace WeightedScheme

variable {B : BraneFamily σ IM M} (S : WeightedScheme B)

instance : TopologicalSpace S.Param := S.paramTopology

instance : TopologicalSpace S.Point := S.pointTopology

instance : T2Space S.Point := S.pointT2

/-- The curves over a path with smoothed Euler characteristic `n`. -/
def moduliOver (γ : ℝ → S.Param) (n : ℤ) : Set (ℝ × S.Point) :=
  {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ S.moduli (γ q.1) ∧ (S.curve q.2).smoothedEuler = n}

/-- Every neighbourhood of `c` contains an open one which has no other curve at the time `t`
itself and in which, at the times in `T` near `t`, the curves are finite in number with weights
summing to `w`. -/
def HasLocalWeight (γ : ℝ → S.Param) (T : Set ℝ) (t : ℝ) (c : S.Point) (w : ℤ) : Prop :=
  ∀ V ∈ 𝓝 c, ∃ U, IsOpen U ∧ c ∈ U ∧ U ⊆ V ∧ U ∩ S.moduli (γ t) ⊆ {c} ∧ ∀ᶠ t' in 𝓝[T] t,
    (U ∩ S.moduli (γ t')).Finite ∧ ∑ᶠ c' ∈ U ∩ S.moduli (γ t'), S.weight (γ t') c' = w

/-- The curve `c` at time `t` of a path is regular: it is an embedding transverse to the brane,
and the weights of the nearby curves at nearby times sum to its weight. -/
def IsRegularPoint (γ : ℝ → S.Param) (t : ℝ) (c : S.Point) : Prop :=
  (S.curve c).IsEmbedded ∧ (S.curve c).IsTransverse B (S.time (γ t)) ∧
    S.HasLocalWeight γ (Icc 0 1) t c (S.weight (γ t) c)

/-- The curve `c` at time `t` of a path is one of the four crossings. -/
def IsCrossing (γ : ℝ → S.Param) (t : ℝ) (c : S.Point) : Prop :=
  IsHyperbolicCrossing B S.time S.curve S.moduli S.weight γ t c ∨
    IsEllipticCrossing B S.time S.curve S.moduli S.weight γ t c ∨
    IsFramingChange B S.time S.curve S.moduli γ t c ∨
    IsReturnCrossing B S.time S.curve γ t c

/-- The path `γ` is **generic**: the curves over it with one Euler characteristic form a compact
set and the Euler characteristics are bounded, with a nodal curve there is its normalisation, at the
ends all curves are regular, and a curve from a smooth domain has a local weight, is regular but at
finitely many times for each Euler characteristic, and is one of the four crossings if it is not an
embedding transverse to the brane. -/
structure IsGenericPath (γ : ℝ → S.Param) : Prop where
  isCompact : ∀ n, IsCompact (S.moduliOver γ n)
  exists_smoothedEuler_le :
    ∃ N, ∀ t ∈ Icc (0 : ℝ) 1, ∀ c ∈ S.moduli (γ t), (S.curve c).smoothedEuler ≤ N
  exists_normalisation : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c ∈ S.moduli (γ t),
    ∃ c' ∈ S.moduli (γ t), (S.curve c').Isomorphic (S.curve c).normalisation
  isRegularPoint : ∀ t : ℝ, t = 0 ∨ t = 1 → ∀ c ∈ S.moduli (γ t), S.IsRegularPoint γ t c
  exists_hasLocalWeight : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c ∈ S.moduli (γ t), (S.curve c).nodes = ∅ →
    ∃ w, S.HasLocalWeight γ (Icc 0 1 \ {t}) t c w
  finite : ∀ n, {t ∈ Icc (0 : ℝ) 1 | ∃ c ∈ S.moduli (γ t), (S.curve c).nodes = ∅ ∧
    (S.curve c).smoothedEuler = n ∧ ¬ S.IsRegularPoint γ t c}.Finite
  crossing : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c ∈ S.moduli (γ t), (S.curve c).nodes = ∅ →
    ¬ ((S.curve c).IsEmbedded ∧ (S.curve c).IsTransverse B (S.time (γ t))) →
    S.IsCrossing γ t c

end WeightedScheme

end SkeinsOnBranes
