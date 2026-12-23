/-
Choices for the exact triangle of surgeries in which the second map is that of a two-handle turned
around.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleAssembly
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.QuadrupleTriple
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.ModelTriples

/-!
# Choices for an exact triangle

Let `Z` be given by surgery on a knot in `Y`, and `R` by surgery on the dual knot.  With the
opposite orientations `R`, `Z` and `Y` are given by the first family of a quadruple with each of the
other three.  For suitable paths and families of structures the maps of two top generators are exact
in the middle, and the second of them is that of the two-handle from `Y` to `Z` turned around.

## Main definitions

* `RefinedNotions.ClosedTwist.TurnedChoice`: a quadruple with the choices for the second map.
* `RefinedNotions.ClosedTwist.TurnedChoice.triple`: the triple of the second map.
* `RefinedNotions.ClosedTwist.TriangleChoice`: the choices for the exact triangle.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.TwoHandle FloerAnalysis.Surgery
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.ClosedTwist

/-- A quadruple of families of circles in which two pairs are the ends of the two-handle from `Y` to
`Z` turned around, with regular choices for its triangles at the top generator `top₂`. -/
structure TurnedChoice [Fact (1 ≤ (3 : ℝ≥0∞))] {Y Z : BasedThreeManifold}
    {C : Knot.Link (𝓡 3) Y.carrier 1} {S : Knot.Tube C} (E : DualTube Y Z S)
    {W : BasedCobordism Y Z} {c : Y.carrier × unitInterval → W.bordism.carrier}
    (hW : W.IsTwoHandle S c)
    (hE : ∀ y, E.toBase y ∉ S.closedTube → W.bordism.outEnd y = c (E.toBase y, 1)) where
  /-- The four families. -/
  quadruple : MultiDiagram 4
  /-- There is one basepoint. -/
  [subsingleton : Subsingleton (Fin quadruple.k)]
  /-- The data for polygons. -/
  data : MultiAnalyticData quadruple
  /-- The basepoint. -/
  point : Fin quadruple.k
  /-- The second manifold. -/
  second : PairEmbedding (reversed Z) data point (show (0 : Fin 4) < 2 by decide)
  /-- The third manifold. -/
  third : PairEmbedding (reversed Y) data point (show (0 : Fin 4) < 3 by decide)
  /-- They are the ends of the two-handle. -/
  isTurnedPair : IsTurnedPair E second third
  /-- The surface is off the tube. -/
  inclusion_notMem : ∀ x, third.inclusion x ∉ S.closedTube
  /-- The paths of structures. -/
  path : Fin 4 → Fin 4 → quadruple.PathOn
  /-- The families of structures over triangles. -/
  family : Fin 4 → Fin 4 → Fin 4 → quadruple.FamilyOn
  /-- The top generator of the second map. -/
  top₂ : quadruple.Generator 2 3
  /-- The path of the second manifold is generic. -/
  generic₂ : path 0 2 ∈ GenericPaths second.diagram
  /-- The path of the third manifold is generic. -/
  generic₃ : path 0 3 ∈ GenericPaths third.diagram
  /-- The second map counts regular triangles of the two-handle turned around. -/
  isTurnedTriangle : IsTurnedTriangle (isTurnedPair.triple hE hW generic₂.1 generic₃.1)
    (Nat.lt_of_lt_of_eq quadruple.d_pos rfl) (path 2 3)
    (Finsupp.single (top₂, ⟨0, mem_Iic.2 le_rfl⟩) 1) (family 0 2 3)

namespace TurnedChoice

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Y Z : BasedThreeManifold} {C : Knot.Link (𝓡 3) Y.carrier 1}
  {S : Knot.Tube C} {E : DualTube Y Z S} {W : BasedCobordism Y Z}
  {c : Y.carrier × unitInterval → W.bordism.carrier} {hW : W.IsTwoHandle S c}
  {hE : ∀ y, E.toBase y ∉ S.closedTube → W.bordism.outEnd y = c (E.toBase y, 1)}
  (T : TurnedChoice E hW hE)

/-- The triple of the second map. -/
abbrev triple : TurnedTwoHandleTriple hW T.second.diagram (T.path 0 2) T.third.diagram
    (T.path 0 3) :=
  haveI := T.subsingleton
  T.isTurnedPair.triple hE hW T.generic₂.1 T.generic₃.1

/-- The second manifold with a structure. -/
def source (k : (reversed Z).SpinClass) : FloerVertex (reversed Z) .hat k where
  diagram := T.second.diagram
  path := T.path 0 2
  inclusion_basepoint := T.second.inclusion_basepoint
  isAdmissible := isAdmissibleFor_hat (isAdmissible_turned T.triple).1 k
  mem_generic := T.generic₂

/-- The third manifold with a structure. -/
def target (s : (reversed Y).SpinClass) : FloerVertex (reversed Y) .hat s where
  diagram := T.third.diagram
  path := T.path 0 3
  inclusion_basepoint := T.third.inclusion_basepoint
  isAdmissible := isAdmissibleFor_hat (isAdmissible_turned T.triple).2 s
  mem_generic := T.generic₃

end TurnedChoice

/-- Regular choices for which the maps of the top generators `top₁` and `top₂` from `-R` over `-Z`
to `-Y` are exact in the middle, over the field with two elements; the second one is that of the
two-handle from `Y` to `Z` turned around. -/
structure TriangleChoice [Fact (1 ≤ (3 : ℝ≥0∞))] {Y Z R : BasedThreeManifold}
    {C : Knot.Link (𝓡 3) Y.carrier 1} {S : Knot.Tube C} (E : DualTube Y Z S)
    (D : DualTube Z R E.tube) {W : BasedCobordism Y Z}
    {c : Y.carrier × unitInterval → W.bordism.carrier} (hW : W.IsTwoHandle S c)
    (hE : ∀ y, E.toBase y ∉ S.closedTube → W.bordism.outEnd y = c (E.toBase y, 1)) extends
    TurnedChoice E hW hE where
  /-- The first manifold. -/
  first : PairEmbedding (reversed R) data point (show (0 : Fin 4) < 1 by decide)
  /-- The surfaces in the first and in the third manifold correspond. -/
  toBase_first : ∀ x, E.toBase (D.toBase (first.inclusion x)) = third.inclusion x
  /-- The top generator of the first map. -/
  top₁ : quadruple.Generator 1 2
  /-- The path of the first manifold is generic. -/
  generic₁ : path 0 1 ∈ GenericPaths first.diagram
  /-- The first top generator belongs to a torsion structure. -/
  isTorsion₁ : IsTorsionGenerator (range ∘ quadruple.curve 1) (range ∘ quadruple.curve 2)
    (quadruple.w point) top₁
  /-- The first map is a chain map. -/
  comm : HS.slot (quadTriangle quadruple family 0 1 2) top₁ ∘ₗ
      (quadruple.pair 0 1 (by decide)).hatDifferential (path 0 1) =
    (quadruple.pair 0 2 (by decide)).hatDifferential (path 0 2) ∘ₗ
      HS.slot (quadTriangle quadruple family 0 1 2) top₁
  /-- The maps are exact in the middle. -/
  exact : ∀ u, (quadruple.pair 0 2 (by decide)).hatDifferential (path 0 2) u = 0 →
    (∃ v, (quadruple.pair 0 3 (by decide)).hatDifferential (path 0 3) v =
      HS.slot (quadTriangle quadruple family 0 2 3) top₂ u) →
    ∃ r w, (quadruple.pair 0 1 (by decide)).hatDifferential (path 0 1) r = 0 ∧
      u = HS.slot (quadTriangle quadruple family 0 1 2) top₁ r +
        (quadruple.pair 0 2 (by decide)).hatDifferential (path 0 2) w

end RefinedNotions.ClosedTwist

end
