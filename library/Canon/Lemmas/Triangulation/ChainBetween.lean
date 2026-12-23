/-
Constructions of chains between cycles and of the cycles of oriented triangulations.
-/
import Canon.Lemmas.AlgebraicTopology.CycleFact
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.Manifold.SphereFundamentalCycle
import Canon.Lemmas.Triangulation.FundamentalClassMap
import Canon.Lemmas.Triangulation.SimplexBoundaryChain
import Canon.Triangulation.ChainBetween

/-!
# Constructions of chains between cycles

The chains between the cycles of a space are the morphisms of a groupoid: the zero chain goes
from a cycle to itself, the sum of two chains from the first cycle of the first to the second
cycle of the second, and the opposite chain goes back.  Adding a boundary to a chain does not
change its ends.  The cycle of an oriented triangulation of a space is a chain between the
cycles of two empty spaces, and the identity simplex of the standard simplex is a chain from
the cycle of the empty space to the cycle of the boundary sphere.

## Main definitions

* `AlgebraicTopology.ChainBetween.refl y`, `AlgebraicTopology.ChainBetween.trans z z'`,
  `AlgebraicTopology.ChainBetween.symm z`: the zero chain, the sum, the opposite chain.
* `AlgebraicTopology.ChainBetween.addBoundary z c`: the sum of a chain and a boundary.
* `AlgebraicTopology.ChainBetween.neg z`: the opposite chain, between the cycles of the
  opposite orientations of two oriented triangulations.
* `AlgebraicTopology.ChainBetween.map f z`: the image of a chain between the cycles of two
  oriented triangulations under a continuous map, between the images of the two cycles.
* `AlgebraicTopology.ChainBetween.ofOrientation ι₀ ι₁ o₀ o₁ o`: the cycle of an oriented
  triangulation of `X`, between the cycles of two empty spaces.
* `AlgebraicTopology.ChainBetween.simplex n`: the identity simplex of the standard
  `(n + 1)`-simplex, from the cycle of the empty space to the cycle of the boundary of the
  simplex.
-/

universe u

open CategoryTheory Simplicial Opposite AlgebraicTopology

namespace TriangulationB

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {T : TriangulationB Y} {d : ℕ}

/-- The chain of the opposite orientation of an oriented triangulation is the opposite of the
chain of the orientation. -/
theorem Orientation.neg_singularChain (o : T.Orientation d) :
    o.neg.singularChain = -o.singularChain := by
  rw [Orientation.singularChain, Orientation.singularChain, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Orientation.neg_sign, Units.val_neg, Finsupp.single_neg]

/-- The cycle of an oriented triangulation in a space is the image of its chain under the map
to the space. -/
theorem Orientation.cycle_eq_singularChainPush (o : T.Orientation d) (ι : C(Y, X)) :
    o.cycle ι = singularChainPush d ι o.singularChain :=
  rfl

/-- The cycle of an oriented triangulation in the triangulated space itself is its chain
`∑ sign Δ • Δ`. -/
theorem Orientation.cycle_id (o : T.Orientation d) :
    o.cycle (ContinuousMap.id Y) = o.singularChain := by
  have h : (fun σ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋d⦌ =>
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.id Y))).app (op ⦋d⦌) σ) = id := by
    funext σ
    rw [TopCat.ofHom_id, CategoryTheory.Functor.map_id]
    rfl
  exact (congrArg (fun g => Finsupp.mapDomain g o.singularChain) h).trans Finsupp.mapDomain_id

/-- The cycle of an oriented triangulation in a space `X'`, for a map that factors through a
space `X`, is the image of its cycle in `X`. -/
theorem Orientation.cycle_comp {X' : Type u} [TopologicalSpace X'] (o : T.Orientation d)
    (f : C(X, X')) (ι : C(Y, X)) : o.cycle (f.comp ι) = singularChainPush d f (o.cycle ι) := by
  rw [Orientation.cycle_eq_singularChainPush, Orientation.cycle_eq_singularChainPush,
    singularChainPush_comp]

/-- The cycle of the opposite orientation is the opposite cycle. -/
theorem Orientation.cycle_neg (o : T.Orientation d) (ι : C(Y, X)) :
    o.neg.cycle ι = -o.cycle ι := by
  rw [Orientation.cycle_eq_singularChainPush, Orientation.cycle_eq_singularChainPush,
    Orientation.neg_singularChain, map_neg]

/-- **The cycle of an oriented triangulation is a cycle**: its boundary vanishes. -/
theorem Orientation.singularChainBoundary_cycle (o : T.Orientation d) (ι : C(Y, X)) :
    singularChainBoundary X d (o.cycle ι) = 0 := by
  rw [Orientation.cycle_eq_singularChainPush, singularChainBoundary_singularChainPush,
    o.singularChainBoundary_singularChain, map_zero]

/-- The cycle of an oriented triangulation is a cycle: the fact, for the instance arguments that
ask for cycles. -/
instance Orientation.fact_singularChainBoundary_cycle (o : T.Orientation d) (ι : C(Y, X)) :
    Fact (singularChainBoundary X d (o.cycle ι) = 0) :=
  ⟨o.singularChainBoundary_cycle ι⟩

/-- The chain `∑ sign Δ • Δ` of an oriented triangulation is a cycle: the fact, for the instance
arguments that ask for cycles. -/
instance Orientation.fact_singularChainBoundary_singularChain (o : T.Orientation d) :
    Fact (singularChainBoundary Y d o.singularChain = 0) :=
  ⟨o.singularChainBoundary_singularChain⟩

/-- The cycle of an oriented triangulation of an empty space is zero. -/
theorem Orientation.cycle_eq_zero [IsEmpty Y] (o : T.Orientation d) (ι : C(Y, X)) :
    o.cycle ι = 0 := by
  rw [Orientation.cycle, o.singularChain_eq_zero, Finsupp.mapDomain_zero]

end TriangulationB

namespace AlgebraicTopology

namespace ChainBetween

open TriangulationB

section General

variable {X : Type u} [TopologicalSpace X] {d : ℕ} {y y' y'' : singularChain X d}

/-- Two chains between the same cycles are equal when their singular chains are. -/
theorem ext_chain {z z' : ChainBetween y y'} (h : z.chain = z'.chain) : z = z' := by
  cases z
  cases z'
  cases h
  rfl

/-- The zero chain, from a cycle to itself. -/
noncomputable def refl (y : singularChain X d) : ChainBetween y y where
  chain := 0
  boundary_eq := by rw [map_zero, sub_self]

/-- The sum of two chains, the second starting at the cycle at which the first ends. -/
noncomputable def trans (z : ChainBetween y y') (z' : ChainBetween y' y'') :
    ChainBetween y y'' where
  chain := z.chain + z'.chain
  boundary_eq := by
    rw [map_add, z.boundary_eq, z'.boundary_eq]
    abel

/-- The opposite of a chain, from its second cycle to its first. -/
noncomputable def symm (z : ChainBetween y y') : ChainBetween y' y where
  chain := -z.chain
  boundary_eq := by rw [map_neg, z.boundary_eq, neg_sub]

/-- The sum of a chain between two cycles and the boundary of a chain of the next dimension. -/
noncomputable def addBoundary (z : ChainBetween y y') (c : singularChain X (d + 2)) :
    ChainBetween y y' where
  chain := z.chain + (show singularChain X (d + 1) from singularChainBoundary X (d + 2) c)
  boundary_eq := by
    have h : singularChainBoundary X (d + 1)
        (show singularChain X (d + 1) from singularChainBoundary X (d + 2) c) = 0 :=
      singularChainBoundary_singularChainBoundary d c
    rw [map_add, z.boundary_eq, h]
    exact add_zero _

/-- The singular chain of the zero chain. -/
@[simp]
theorem refl_chain (y : singularChain X d) : (refl y).chain = 0 :=
  rfl

/-- The singular chain of the sum of two chains. -/
@[simp]
theorem trans_chain (z : ChainBetween y y') (z' : ChainBetween y' y'') :
    (z.trans z').chain = z.chain + z'.chain :=
  rfl

/-- The singular chain of the opposite chain. -/
@[simp]
theorem symm_chain (z : ChainBetween y y') : z.symm.chain = -z.chain :=
  rfl

/-- The singular chain of the sum of a chain and a boundary. -/
@[simp]
theorem addBoundary_chain (z : ChainBetween y y') (c : singularChain X (d + 2)) :
    (z.addBoundary c).chain =
      z.chain + (show singularChain X (d + 1) from singularChainBoundary X (d + 2) c) :=
  rfl

end General

variable {X Y₀ Y₁ : Type u} [TopologicalSpace X] [TopologicalSpace Y₀] [TopologicalSpace Y₁]
  {ι₀ : C(Y₀, X)} {ι₁ : C(Y₁, X)} {T₀ : TriangulationB Y₀} {T₁ : TriangulationB Y₁} {d : ℕ}
  {o₀ : T₀.Orientation d} {o₁ : T₁.Orientation d}

/-- The opposite of a chain between the cycles of two oriented triangulations, as a chain
between the cycles of the opposite orientations. -/
noncomputable def neg (z : ChainBetween (o₀.cycle ι₀) (o₁.cycle ι₁)) :
    ChainBetween (o₀.neg.cycle ι₀) (o₁.neg.cycle ι₁) where
  chain := -z.chain
  boundary_eq := by
    rw [map_neg, z.boundary_eq, Orientation.cycle_neg, Orientation.cycle_neg]
    abel

/-- The image of a chain between the cycles of two oriented triangulations under a continuous
map `f`, a chain between the cycles carried on by `f`. -/
noncomputable def map {X' : Type u} [TopologicalSpace X'] (f : C(X, X'))
    (z : ChainBetween (o₀.cycle ι₀) (o₁.cycle ι₁)) :
    ChainBetween (o₀.cycle (f.comp ι₀)) (o₁.cycle (f.comp ι₁)) where
  chain := singularChainPush (d + 1) f z.chain
  boundary_eq := by
    have h := singularChainBoundary_singularChainPush (d + 1) f z.chain
    rw [z.boundary_eq] at h
    rw [h, Orientation.cycle_comp, Orientation.cycle_comp]
    exact map_sub _ _ _

/-- The singular chain of the image of a chain under a continuous map. -/
@[simp]
theorem map_chain {X' : Type u} [TopologicalSpace X'] (f : C(X, X'))
    (z : ChainBetween (o₀.cycle ι₀) (o₁.cycle ι₁)) :
    (z.map f).chain = singularChainPush (d + 1) f z.chain :=
  rfl

/-- The singular chain of the opposite chain between the cycles of the opposite orientations. -/
@[simp]
theorem neg_chain (z : ChainBetween (o₀.cycle ι₀) (o₁.cycle ι₁)) : z.neg.chain = -z.chain :=
  rfl

/-- The cycle of an oriented triangulation of `X`, of dimension `d + 1`, as a chain between the
cycles of two empty spaces: the closed case. -/
noncomputable def ofOrientation [IsEmpty Y₀] [IsEmpty Y₁] (ι₀ : C(Y₀, X)) (ι₁ : C(Y₁, X))
    (o₀ : T₀.Orientation d) (o₁ : T₁.Orientation d) {T : TriangulationB X}
    (o : T.Orientation (d + 1)) : ChainBetween (o₀.cycle ι₀) (o₁.cycle ι₁) where
  chain := o.singularChain
  boundary_eq := by
    rw [o.singularChainBoundary_singularChain, o₀.cycle_eq_zero, o₁.cycle_eq_zero, sub_zero]

/-- The singular chain of the cycle of an oriented triangulation. -/
@[simp]
theorem ofOrientation_chain [IsEmpty Y₀] [IsEmpty Y₁] (ι₀ : C(Y₀, X)) (ι₁ : C(Y₁, X))
    (o₀ : T₀.Orientation d) (o₁ : T₁.Orientation d) {T : TriangulationB X}
    (o : T.Orientation (d + 1)) : (ofOrientation ι₀ ι₁ o₀ o₁ o).chain = o.singularChain :=
  rfl

/-- The map of the empty space into a space. -/
def ofPEmpty (X : Type) [TopologicalSpace X] : C(PEmpty.{1}, X) :=
  ⟨fun x => x.elim, continuous_of_discreteTopology⟩

/-- The identity simplex of the standard `(n + 1)`-simplex as a chain from the cycle of the
empty space to the cycle of the boundary of the simplex, triangulated by its `n + 2` faces, the
face omitting the vertex `a` with the sign `(-1) ^ a`. -/
noncomputable def simplex (n : ℕ) :
    ChainBetween
      ((Orientation.ofIsEmpty PEmpty.{1} n).cycle (ofPEmpty (stdSimplex ℝ (Fin (n + 2)))))
      ((simplexBoundaryB.orientation n).cycle (simplexBoundaryB.inclusion n)) where
  chain := Finsupp.single (SingularSimplex.ofMap (ContinuousMap.id _)) 1
  boundary_eq := by
    rw [simplexBoundaryB.singularChainBoundary_single_id,
      (Orientation.ofIsEmpty PEmpty.{1} n).cycle_eq_zero, sub_zero]
    rfl

/-- The singular chain of the identity simplex. -/
@[simp]
theorem simplex_chain (n : ℕ) :
    (simplex n).chain = Finsupp.single (SingularSimplex.ofMap (ContinuousMap.id _)) 1 :=
  rfl

end ChainBetween

end AlgebraicTopology
