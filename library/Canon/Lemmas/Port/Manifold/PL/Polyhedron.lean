import Canon.Lemmas.Port.Notions.Manifold.PL.Basic
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Topology.Homotopy.Contractible

/-!
# Polyhedra in a vector space

Open faces and subdivisions of geometric simplicial complexes, and the subsets of a vector space
which are piecewise-linear manifolds with boundary in the induced structure.
-/

open Set Topology

namespace Port

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The open simplex on a finite set of points: the combinations of all of them with positive
weights of sum one. -/
def openFace (s : Finset E) : Set E :=
  {x | ∃ w : E → ℝ, (∀ y ∈ s, 0 < w y) ∧ ∑ y ∈ s, w y = 1 ∧ ∑ y ∈ s, w y • y = x}

/-- A subdivision of a simplicial complex: a complex on the same space each face of which lies in
a face of the given one. -/
structure IsSubdivision (K' K : Geometry.SimplicialComplex ℝ E) : Prop where
  space_eq : K'.space = K.space
  exists_face : ∀ s ∈ K'.faces, ∃ t ∈ K.faces, (s : Set E) ⊆ convexHull ℝ (t : Set E)

/-- A chart of a subset as a piecewise-linear `n`-manifold with boundary: on the open set `U` the
map is piecewise affine, an embedding, and onto a relatively open part of the half-space. -/
structure IsPLChartOn (n : ℕ) [NeZero n] (X U : Set E) (f : E → Fin n → ℝ) : Prop where
  isOpen : IsOpen U
  isPiecewiseAffineOn : IsPiecewiseAffineOn f (X ∩ U)
  isEmbedding : IsEmbedding ((X ∩ U).domRestrict f)
  exists_isOpen : ∃ W, IsOpen W ∧ f '' (X ∩ U) = W ∩ {y | 0 ≤ y 0}

/-- A subset of a vector space which is a piecewise-linear `n`-manifold with boundary: each of its
points lies in a chart. -/
def IsPLManifoldSet (n : ℕ) [NeZero n] (X : Set E) : Prop :=
  ∀ x ∈ X, ∃ U f, IsPLChartOn n X U f ∧ x ∈ U

/-- The boundary of a subset which is a piecewise-linear manifold: the points which some chart
sends to the hyperplane that bounds the half-space. -/
def plBoundary (n : ℕ) [NeZero n] (X : Set E) : Set E :=
  {x | x ∈ X ∧ ∃ U f, IsPLChartOn n X U f ∧ x ∈ U ∧ f x 0 = 0}

/-- A piecewise-linear disc in a subset `X` which meets the boundary exactly in its rim, the rim
lying in `R`. -/
structure IsPLDiscIn (X R : Set E) (j : (Fin 2 → ℝ) → E) : Prop where
  isPiecewiseAffineOn : IsPiecewiseAffineOn j (plBall 2)
  injOn : InjOn j (plBall 2)
  mapsTo : MapsTo j (plBall 2) X
  inter_plBoundary : j '' plBall 2 ∩ plBoundary 3 X = j '' plSphere 1
  rim_subset : j '' plSphere 1 ⊆ R

/-- A subset of `R` is essential for a map on `R` when the map restricted to it is not homotopic
to a constant. -/
def IsEssential {Y : Type*} [TopologicalSpace Y] (R : Set E) (ρ : C(R, Y)) (S : Set E) : Prop :=
  ∃ h : S ⊆ R, ¬ (ρ.comp ⟨Set.inclusion h, continuous_inclusion h⟩).Nullhomotopic

end Port
