/-
Smooth extension of forms on configurations to the compactification of Axelrod and Singer.
-/
import Canon.Manifold.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Forms on configurations that extend to the compactification

Let `M` be a three-manifold and `m` a number of points.  The compactification `M[V]` of the space
of `m` distinct points is a manifold with corners.  It is cut into open strata, one for each nested
family `𝒮` of sets of points: a point of the stratum is a configuration `x`, in which exactly the
points of a common set of `𝒮` coincide, and for each `S ∈ 𝒮` a screen `u S`, the normalised
configuration of the children of `S` in the tangent space.  Around such a point the coordinates are
a nearby point of the stratum and one scale `t S ≥ 0` for each set; the configuration with these
coordinates is, read in a flat metric near each of the points,

`x i + Σ_{S ∋ i} (Π_{T ⊇ S} t T) • u S i`.

A form on configurations extends smoothly to `M[V]` when in all these coordinates it extends
smoothly to an open neighbourhood of the corner.

## Main definitions

* `Manifold.IsStratumPoint 𝒮 x u`: `x` and the screens `u` are a point of the open stratum of `𝒮`.
* `Manifold.stratumCoordinates c q`: the configuration with coordinates `q` in the charts at `c`.
* `Manifold.ExtendsToCompactification F`: the form `F` extends smoothly to `M[V]`.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {m : ℕ} {M : Type*}

/-- The points `x` and, for each set `S` of the family `𝒮`, the representative `u S` of a screen
are a point of the open stratum of `𝒮` in the compactified configurations: `𝒮` is a nested family
of sets of at least two points; exactly the points lying in a common set coincide; each `u S`
vanishes outside `S`, has sum zero and norm one, is constant on every smaller set of the family
and separates any two points of `S` that lie in no common smaller set.

See more: axelrod-singer-chern-simons-perturbation p.22
Convention: a screen is given by its representative of norm one and sum zero in tangent coordinates of a chart with their Euclidean norm; the screens of the other sets, being restrictions of these, are not recorded. -/
structure IsStratumPoint (𝒮 : Finset (Finset (Fin m))) (x : Fin m → M)
    (u : ↥𝒮 → Fin m → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- Every set of the family has at least two points. -/
  two_le_card : ∀ S ∈ 𝒮, 2 ≤ S.card
  /-- Any two sets of the family are nested or disjoint. -/
  nested : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T
  /-- Two points coincide exactly when they lie in a common set of the family. -/
  eq_iff : ∀ i j, x i = x j ↔ i = j ∨ ∃ S ∈ 𝒮, i ∈ S ∧ j ∈ S
  /-- A screen is zero outside its set. -/
  eq_zero : ∀ S : ↥𝒮, ∀ i ∉ S.1, u S i = 0
  /-- A screen has sum zero. -/
  sum_eq_zero : ∀ S : ↥𝒮, ∑ i ∈ S.1, u S i = 0
  /-- A screen has norm one. -/
  norm_eq_one : ∀ S : ↥𝒮, ∑ i ∈ S.1, ‖u S i‖ ^ 2 = 1
  /-- A screen is constant on each smaller set of the family. -/
  constant : ∀ S : ↥𝒮, ∀ T ∈ 𝒮, T ⊂ S.1 → ∀ i ∈ T, ∀ j ∈ T, u S i = u S j
  /-- A screen separates the points that lie in no common smaller set. -/
  separates : ∀ S : ↥𝒮, ∀ i ∈ S.1, ∀ j ∈ S.1, u S i = u S j →
    i = j ∨ ∃ T ∈ 𝒮, T ⊂ S.1 ∧ i ∈ T ∧ j ∈ T

/-- The union of the sets of the family that contain `i`, with `i` itself: for a nested family
the largest such set, or the singleton of `i`. -/
def nestedBlock (𝒮 : Finset (Finset (Fin m))) (i : Fin m) : Finset (Fin m) :=
  insert i ((𝒮.filter fun S => i ∈ S).biUnion id)

/-- The child of `S` that contains `i`: the largest set of the family inside `S` and other than
`S` that contains `i`, or the singleton of `i`. -/
def nestedChild (𝒮 : Finset (Finset (Fin m))) (S : Finset (Fin m)) (i : Fin m) : Finset (Fin m) :=
  nestedBlock (𝒮.filter (· ⊂ S)) i

/-- The mean of `v` over the finite set `A`. -/
def blockMean (A : Finset (Fin m)) (v : Fin m → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (A.card : ℝ)⁻¹ • ∑ j ∈ A, v j

/-- The orthogonal projection of `v` to the configurations that vanish outside `S`, have sum zero
and are constant on the children of `S`. -/
def screenProjection (𝒮 : Finset (Finset (Fin m))) (S : Finset (Fin m))
    (v : Fin m → EuclideanSpace ℝ (Fin 3)) (i : Fin m) : EuclideanSpace ℝ (Fin 3) :=
  if i ∈ S then blockMean (nestedChild 𝒮 S i) v - blockMean S v else 0

/-- The representative of norm one and sum zero of the screen of `v` at `S`. -/
def normalisedScreen (𝒮 : Finset (Finset (Fin m))) (S : Finset (Fin m))
    (v : Fin m → EuclideanSpace ℝ (Fin 3)) (i : Fin m) : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt (∑ j ∈ S, ‖screenProjection 𝒮 S v j‖ ^ 2))⁻¹ • screenProjection 𝒮 S v i

/-- The parameters near a stratum: positions, screens and scales.  Positions count through their
means over the blocks and screens through their normalisations, so an open set of these parameters
maps by a submersion onto an open set of the stratum times the scales. -/
abbrev StratumParameters (𝒮 : Finset (Finset (Fin m))) : Type :=
  (Fin m → EuclideanSpace ℝ (Fin 3)) × (↥𝒮 → Fin m → EuclideanSpace ℝ (Fin 3)) × (↥𝒮 → ℝ)

variable {𝒮 : Finset (Finset (Fin m))}

/-- The product of the scales of the sets of the family that contain `S`. -/
def scaleProduct (t : ↥𝒮 → ℝ) (S : ↥𝒮) : ℝ :=
  ∏ T : ↥𝒮, if S.1 ⊆ T.1 then t T else 1

/-- The coordinates of the point `i` in the chart of its block: the centre of the block moved by
the scaled screens of the sets that contain `i`. -/
def stratumDisplacement (q : StratumParameters 𝒮) (i : Fin m) : EuclideanSpace ℝ (Fin 3) :=
  blockMean (nestedBlock 𝒮 i) q.1 +
    ∑ S : ↥𝒮, scaleProduct q.2.2 S • normalisedScreen 𝒮 S.1 (q.2.1 S) i

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The configuration with parameters `q`, the point `i` read in the chart at `c i`; for the flat
metric of the chart this is the exponential at the centre of the scaled screens. -/
def stratumCoordinates (c : Fin m → M) (q : StratumParameters 𝒮) (i : Fin m) : M :=
  (extChartAt (𝓡 3) (c i)).symm (stratumDisplacement q i)

/-- The form `F` on the configurations of `m` distinct points of the three-manifold `M`, given by its
value on each list of tangent vectors of `M^m` that is indexed by the finite type `ι`, so that its
degree is the number of elements of `ι`, **extends smoothly to the compactification** `M[V]` of
Axelrod and Singer: it is alternating and multilinear at each configuration of distinct points, and
around each point of each open stratum, in the coordinates by a point of the stratum and scales at
least zero, its coefficients on the positive scales extend smoothly to an open neighbourhood of the
point.  The values of `F` where points coincide play no part.  The forms of top degree, among them
the integrands of Feynman graphs, are those with `ι = Fin m × Fin 3`.

See more: axelrod-singer-chern-simons-perturbation p.22
See more: axelrod-singer-chern-simons-perturbation p.6
See more: ohtsuki-problems-invariants p.104
Convention: the metric of the exponential map is flat in the charts used, the corner structure not depending on it, and all charts of the atlas are used; `M[V]` enters by these coordinates; the stratum is parametrised by linear spaces through block means and normalised screens. -/
def ExtendsToCompactification {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {ι : Type*} [Finite ι]
    (F : (x : Fin m → M) → (ι → (i : Fin m) → TangentSpace (𝓡 3) (x i)) → ℝ) : Prop :=
  (∀ x : Fin m → M, Function.Injective x →
    ∃ η : ((i : Fin m) → TangentSpace (𝓡 3) (x i)) [⋀^ι]→ₗ[ℝ] ℝ, ∀ w, F x w = η w) ∧
  ∀ (𝒮 : Finset (Finset (Fin m))) (x : Fin m → M)
    (u : ↥𝒮 → Fin m → EuclideanSpace ℝ (Fin 3)), IsStratumPoint 𝒮 x u →
    ∀ c : Fin m → M, (∀ i, x i ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) (c i)).source) →
      (∀ i j, x i = x j → c i = c j) →
      ∃ N ∈ 𝓝 ((fun i => extChartAt (𝓡 3) (c i) (x i), u, 0) : StratumParameters 𝒮),
        ∀ a : ι → StratumParameters 𝒮,
          ∃ h : StratumParameters 𝒮 → ℝ, ContDiffOn ℝ ∞ h N ∧
            ∀ q ∈ N, (∀ S, 0 < q.2.2 S) →
              h q = F (stratumCoordinates c q) fun j i =>
                mfderiv 𝓘(ℝ, StratumParameters 𝒮) (𝓡 3)
                  (fun q' => stratumCoordinates c q' i) q (a j)

end Manifold

end
