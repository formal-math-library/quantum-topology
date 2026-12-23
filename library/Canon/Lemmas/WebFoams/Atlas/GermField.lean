/-
Charts of bifolds in normal coordinates, and choices of one at each point of a set that fit
together.
-/
import Canon.Lemmas.WebFoams.Atlas.Chart

/-!
# Fields of charts

A bifold in normal coordinates is built along its singular set from one chart about each singular
point.  The charts fit together if each agrees, up to coordinates, with the charts about the points
of the singular set near its own.  Then small balls in them are the charts of a bifold.

## Main definitions

* `WebFoams.IsBifoldChart`: a chart of a bifold over a pair.
* `WebFoams.IsConicalChart`: a bifold chart in normal coordinates.
* `WebFoams.IsGermField`: charts centred at the points of a set which fit together.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric InstantonWeb

noncomputable section

namespace WebFoams

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M}

/-- The map `f` on the open set `D` is a chart of a bifold over the pair `(M, S)`; its local group
changes the signs of the axes in `J`. -/
structure IsBifoldChart (I : ModelWithCorners ℝ E H) (S : Set M) (J : Finset (Fin n))
    (D : Set (Coord n)) (f : Coord n → M) : Prop where
  /-- The domain is open. -/
  isOpen_domain : IsOpen D
  /-- The domain is stable under the local group. -/
  stable_domain : ∀ s ∈ signGroup J, MapsTo (signAct s) D D
  /-- The chart is continuous. -/
  continuousOn : ContinuousOn f D
  /-- The chart is open. -/
  isOpen_image : ∀ U, IsOpen U → U ⊆ D → IsOpen (f '' U)
  /-- The fibres are the orbits of the local group. -/
  eq_iff : ∀ x ∈ D, ∀ y ∈ D, f x = f y ↔ ∃ s ∈ signGroup J, y = signAct s x
  /-- The singular points are those with a non-trivial stabiliser. -/
  mem_iff : ∀ x ∈ D, f x ∈ S ↔ ¬ IsFree J x
  /-- The chart is a local diffeomorphism at the free points. -/
  isLocalDiffeomorphAt : ∀ x ∈ D, IsFree J x → IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) I ∞ f x

/-- The map `f` on the open set `D` is a bifold chart in normal coordinates. -/
structure IsConicalChart (I : ModelWithCorners ℝ E H) (S : Set M) (J : Finset (Fin n))
    (D : Set (Coord n)) (f : Coord n → M) : Prop extends IsBifoldChart I S J D f where
  /-- It is in normal coordinates at the singular points. -/
  isNormalAt : ∀ x ∈ D, f x ∈ S → IsNormalAt I {k ∈ J | x k = 0} f x

/-- The charts `σ p`, centred at the points `p` of the set `K`, fit together at these points. -/
structure IsGermField (I : ModelWithCorners ℝ E H) (S K : Set M) (J : M → Finset (Fin n))
    (σ : M → Coord n → M) : Prop where
  /-- Near the origin they are charts in normal coordinates. -/
  isConicalChart : ∀ p ∈ K, ∃ r > 0, IsConicalChart I S (J p) (ball 0 r) (σ p)
  /-- The chart at `p` is centred at `p`. -/
  apply_zero : ∀ p ∈ K, σ p 0 = p
  /-- Each chart agrees with the charts at the points near its own. -/
  sameChart : ∀ p ∈ K, ∀ᶠ y in 𝓝 0, σ p y ∈ K → SameChart (σ p) (σ (σ p y)) y 0

end WebFoams
