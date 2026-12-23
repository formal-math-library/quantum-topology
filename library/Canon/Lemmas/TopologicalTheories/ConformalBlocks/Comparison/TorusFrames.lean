/-
The surfaces, cuts and mapping classes used when two curves cross once on a torus.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CutLift

/-!
# Frames on a torus

When two curves cross once on a torus, the step from one curve to the other uses three pieces of
topology: a marked point of the unit label can be added away from both curves; the twists along
the two curves carry the one curve to the other; and a pair of points pushed round one curve
carries the other curve to a disjoint one.  Each is recorded here as data on the surfaces, with
no reference to a modular functor.

## Main definitions

* `FarTopology.ConformalBlocks.DescentFrame`: a marked point added by glueing a disc.
* `FarTopology.ConformalBlocks.TwistFrame`: the twists along the two curves.
* `FarTopology.ConformalBlocks.LoopFrame`: a pair of points pushed round the second curve.
-/

noncomputable section

open BordismB BordismB.MarkedSurface
open scoped Manifold ContDiff

namespace FarTopology.ConformalBlocks

/-- A mapping class of the target of `d` seen on its source. -/
def conjDiffeo {Y T : MarkedSurface} (d : Morphism.MarkedDiffeo Y T)
    (e : Morphism.MarkedDiffeo T T) : Morphism.MarkedDiffeo Y Y :=
  (d.trans e).trans (symmDiffeo d)

/-- The push of the second point of the four-pointed sphere round the first: the double half
turn of the two. -/
def loopTurn : Morphism.MarkedDiffeo (standardSphere 4) (standardSphere 4) :=
  (halfTurn 4 (by norm_num) 0).trans (halfTurn 4 (by norm_num) 0)

/-- A surface obtained from two crossing cuts by adding a marked point, which a disc closes. -/
structure DescentFrame {Y : MarkedSurface} (D D' : SurfaceCut Y) where
  /-- The surface with one more point. -/
  base : MarkedSurface
  /-- The added point. -/
  point : base.points
  /-- It is connected. -/
  connectedSpace : ConnectedSpace base.surface.carrier
  /-- It has the rank of a torus. -/
  hasRankLE_base : HasRankLE 1 base
  /-- The first cut. -/
  cutA : SurfaceCut base
  /-- The second cut. -/
  cutB : SurfaceCut base
  /-- They cross once. -/
  crossesOnce : CrossesOnce cutA.curve cutB.curve
  /-- The first cut gives spheres. -/
  hasRankLE_cutA : HasRankLE 0 cutA.source
  /-- The second cut gives spheres. -/
  hasRankLE_cutB : HasRankLE 0 cutB.source
  /-- The closed surface. -/
  target : MarkedSurface
  /-- The glueing map. -/
  glueingMap : Module.RaySpace (TangentSpace (𝓡 2)
      (base.sumInl (standardSphere 1) point :
        (base.union (standardSphere 1)).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2)
      (base.sumInr (standardSphere 1) (standardNumbering 1 0) :
        (base.union (standardSphere 1)).surface.carrier))
  /-- The disc glued at the added point. -/
  glueing : (base.union (standardSphere 1)).Glueing (base.sumInl (standardSphere 1) point)
    (base.sumInr (standardSphere 1) (standardNumbering 1 0)) glueingMap target
  /-- The closed surface is the given one. -/
  diffeo : Morphism.MarkedDiffeo Y target
  /-- The first cut beside the disc. -/
  sumA : SumCut cutA (standardSphere 1)
  /-- The second cut beside the disc. -/
  sumB : SumCut cutB (standardSphere 1)
  /-- The first cut on the closed surface. -/
  liftA : CutLift sumA.cut glueing
  /-- The second cut on the closed surface. -/
  liftB : CutLift sumB.cut glueing
  /-- The first given cut is that one. -/
  chainA : Relation.ReflTransGen IsLinked D (liftA.cut.pullback diffeo)
  /-- The second given cut is that one. -/
  chainB : Relation.ReflTransGen IsLinked D' (liftB.cut.pullback diffeo)

/-- The twists along two crossing cuts: they are glued from mapping classes of the cut surfaces,
that of the second supported in a disc round one new point, and together they carry the first
curve to the second. -/
structure TwistFrame {Y : MarkedSurface} (A B : SurfaceCut Y) where
  /-- The twist of the first glued surface. -/
  upperA : Morphism.MarkedDiffeo A.target A.target
  /-- The twist of the first cut surface. -/
  lowerA : Morphism.MarkedDiffeo A.source A.source
  /-- The first twist is glued. -/
  isGluedA : A.glueing.IsGluedMorphism A.glueing ⟨Quot.mk _ lowerA, 0⟩ ⟨Quot.mk _ upperA, 0⟩
  /-- The first twist fixes the marked points of the cut surface. -/
  lowerA_apply : ∀ x : A.source.points, lowerA.1 x = x
  /-- The twist of the second glued surface. -/
  upperB : Morphism.MarkedDiffeo B.target B.target
  /-- The twist of the second cut surface. -/
  lowerB : Morphism.MarkedDiffeo B.source B.source
  /-- The second twist is glued. -/
  isGluedB : B.glueing.IsGluedMorphism B.glueing ⟨Quot.mk _ lowerB, 0⟩ ⟨Quot.mk _ upperB, 0⟩
  /-- The second cut surface outside a disc round its first new point. -/
  rest : MarkedSurface
  /-- The point at which the disc was cut off. -/
  restPoint : rest.points
  /-- The glueing map of the disc. -/
  discMap : Module.RaySpace (TangentSpace (𝓡 2)
      (rest.sumInl (standardSphere 2) restPoint :
        (rest.union (standardSphere 2)).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2)
      (rest.sumInr (standardSphere 2) (standardNumbering 2 0) :
        (rest.union (standardSphere 2)).surface.carrier))
  /-- The glueing of the disc. -/
  disc : (rest.union (standardSphere 2)).Glueing (rest.sumInl (standardSphere 2) restPoint)
    (rest.sumInr (standardSphere 2) (standardNumbering 2 0)) discMap B.source
  /-- The new point lies in the disc. -/
  collapse_fst : disc.collapse B.fst = Sum.inr (standardPoint 2 1)
  /-- The turn of the disc. -/
  turn : Morphism.MarkedDiffeo (standardSphere 2) (standardSphere 2)
  /-- The turn fixes both points. -/
  turn_apply : ∀ j, turn.1 (standardPoint 2 j) = standardPoint 2 j
  /-- The twist of the second cut surface is that turn. -/
  isGluedTurn : disc.IsGluedMorphism disc ⟨Quot.mk _ ((idDiffeo rest).sum turn), 0⟩
    ⟨Quot.mk _ lowerB, 0⟩
  /-- The three twists carry the first curve to the second. -/
  chain : Relation.ReflTransGen IsLinked
    (A.pullback (((conjDiffeo A.diffeo upperA).trans (conjDiffeo B.diffeo upperB)).trans
      (conjDiffeo A.diffeo upperA))) B

/-- Two points glued in at `r` and pushed round the second cut: on the second cut surface the
push is the double half turn of a four-pointed sphere, glued as `G` says, and it carries the first
curve to one linked with it. -/
structure LoopFrame {Y : MarkedSurface} (A B : SurfaceCut Y) (r : Y.points)
    {p q : ((standardSphere 3).union (standardSphere 3)).points}
    {c : Module.RaySpace (TangentSpace (𝓡 2)
        (p : ((standardSphere 3).union (standardSphere 3)).surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2)
        (q : ((standardSphere 3).union (standardSphere 3)).surface.carrier))}
    (G : ((standardSphere 3).union (standardSphere 3)).Glueing p q c (standardSphere 4)) where
  /-- The first cut beside the three-pointed sphere. -/
  sumA : SumCut A (standardSphere 3)
  /-- The second cut beside the three-pointed sphere. -/
  sumB : SumCut B (standardSphere 3)
  /-- The surface with two more points. -/
  target : MarkedSurface
  /-- The first glued point. -/
  left : (Y.union (standardSphere 3)).points
  /-- The second glued point. -/
  right : (Y.union (standardSphere 3)).points
  /-- The glueing map. -/
  glueingMap : Module.RaySpace (TangentSpace (𝓡 2)
      (left : (Y.union (standardSphere 3)).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2)
      (right : (Y.union (standardSphere 3)).surface.carrier))
  /-- The three-pointed sphere glued at `r`. -/
  glueing : (Y.union (standardSphere 3)).Glueing left right glueingMap target
  /-- The glued points are `r` and the point of the glueing `G` on the second sphere. -/
  glued_points : ∃ z : (standardSphere 3).points,
    ((standardSphere 3).sumInr (standardSphere 3) z = p ∨
      (standardSphere 3).sumInr (standardSphere 3) z = q) ∧
    ((left = Y.sumInl (standardSphere 3) r ∧ right = Y.sumInr (standardSphere 3) z) ∨
      (left = Y.sumInr (standardSphere 3) z ∧ right = Y.sumInl (standardSphere 3) r))
  /-- The first cut on the surface with two more points. -/
  liftA : CutLift sumA.cut glueing
  /-- The second cut on the surface with two more points. -/
  liftB : CutLift sumB.cut glueing
  /-- The push on the glued surface of the second cut. -/
  upper : Morphism.MarkedDiffeo liftB.target liftB.target
  /-- The push on the second cut surface. -/
  lower : Morphism.MarkedDiffeo liftB.source liftB.source
  /-- The push is glued. -/
  isGluedPush : liftB.glueing.IsGluedMorphism liftB.glueing ⟨Quot.mk _ lower, 0⟩
    ⟨Quot.mk _ upper, 0⟩
  /-- The push carries the first curve to a linked one. -/
  chain : Relation.ReflTransGen IsLinked liftA.cut
    (liftA.cut.pullback (conjDiffeo liftB.diffeo upper))
  /-- The second cut surface outside the four-pointed sphere. -/
  rest : MarkedSurface
  /-- The point at which the four-pointed sphere was cut off. -/
  restPoint : rest.points
  /-- The glueing map of the two spheres. -/
  splitMap : Module.RaySpace (TangentSpace (𝓡 2)
      (rest.sumInr ((standardSphere 3).union (standardSphere 3)) p :
        (rest.union ((standardSphere 3).union (standardSphere 3))).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2)
      (rest.sumInr ((standardSphere 3).union (standardSphere 3)) q :
        (rest.union ((standardSphere 3).union (standardSphere 3))).surface.carrier))
  /-- The two spheres glued beside the rest. -/
  split : (rest.union ((standardSphere 3).union (standardSphere 3))).Glueing
    (rest.sumInr ((standardSphere 3).union (standardSphere 3)) p)
    (rest.sumInr ((standardSphere 3).union (standardSphere 3)) q) splitMap
    (rest.union (standardSphere 4))
  /-- That glueing is `G` and the identity. -/
  split_collapse : ∀ y, split.collapse y = Sum.map id G.collapse y
  /-- The glueing map of the four-pointed sphere. -/
  outerMap : Module.RaySpace (TangentSpace (𝓡 2)
      (rest.sumInl (standardSphere 4) restPoint :
        (rest.union (standardSphere 4)).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2)
      (rest.sumInr (standardSphere 4) (standardNumbering 4 3) :
        (rest.union (standardSphere 4)).surface.carrier))
  /-- The four-pointed sphere glued in. -/
  outer : (rest.union (standardSphere 4)).Glueing (rest.sumInl (standardSphere 4) restPoint)
    (rest.sumInr (standardSphere 4) (standardNumbering 4 3)) outerMap liftB.source
  /-- The first new point is the point `0` of the sphere. -/
  outer_fst : outer.collapse liftB.fst = Sum.inr (standardPoint 4 0)
  /-- The push is the double half turn of the sphere. -/
  isGluedLower : outer.IsGluedMorphism outer ⟨Quot.mk _ ((idDiffeo rest).sum loopTurn), 0⟩
    ⟨Quot.mk _ lower, 0⟩
  /-- The first point of the other order of glueing. -/
  innerLeft : (rest.union ((standardSphere 3).union (standardSphere 3))).points
  /-- The second point of the other order of glueing. -/
  innerRight : (rest.union ((standardSphere 3).union (standardSphere 3))).points
  /-- The glueing map of the other order. -/
  innerMap : Module.RaySpace (TangentSpace (𝓡 2)
      (innerLeft : (rest.union ((standardSphere 3).union (standardSphere 3))).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2)
      (innerRight : (rest.union ((standardSphere 3).union (standardSphere 3))).surface.carrier))
  /-- The first sphere glued to the rest, the second beside. -/
  inner : (rest.union ((standardSphere 3).union (standardSphere 3))).Glueing innerLeft innerRight
    innerMap (B.source.union (standardSphere 3))
  /-- The second sphere is untouched. -/
  inner_right : ∀ x : (standardSphere 3).points,
    inner.collapse (Sum.inr x.1) = Sum.inr (Sum.inr x.1)
  /-- The first point of the outer glueing lies over the first of the inner one. -/
  split_left : split.collapse (rest.sumInl (standardSphere 4) restPoint) = innerLeft
  /-- The second point of the outer glueing lies over the second of the inner one. -/
  split_right : split.collapse (rest.sumInr (standardSphere 4) (standardNumbering 4 3)) = innerRight
  /-- The first glued point lies over `p`. -/
  inner_fst : inner.collapse liftB.sourceLeft.1 =
    rest.sumInr ((standardSphere 3).union (standardSphere 3)) p
  /-- The second glued point lies over `q`. -/
  inner_snd : inner.collapse liftB.sourceRight.1 =
    rest.sumInr ((standardSphere 3).union (standardSphere 3)) q
  /-- The two orders of collapsing agree off the seams. -/
  inner_comm : ∀ y ∉ Set.range outer.seam, outer.collapse y ∉ Set.range split.seam →
    split.collapse (outer.collapse y) = inner.collapse (liftB.glueSource.collapse y)

end FarTopology.ConformalBlocks
