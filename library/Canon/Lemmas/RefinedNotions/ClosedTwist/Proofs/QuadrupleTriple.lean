/-
The triple of a turned two-handle in a quadruple of families of circles.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.Proofs.PairReadings
import Canon.Lemmas.Links2.Proofs.SurgeryTriangle.Quadruple
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.PlacedTriple
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.SubordinateBands
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.Triples

/-!
# The turned two-handle of a quadruple

In the model of the exact triangle of surgeries the three manifolds are given by the first family of
circles with each of the other three. The last two of these manifolds are the ends of a two-handle
turned around, and the families are a triple of it.

## Main definitions

* `RefinedNotions.ClosedTwist.IsTurnedPair`: the two manifolds lie in the quadruple as the ends of a
  two-handle turned around.
* `RefinedNotions.ClosedTwist.IsTurnedPair.triple`: the triple.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.TwoHandle
open FurtherProofs.ContactClass FurtherProofs.FloerNaturality
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.ClosedTwist

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {M : MultiDiagram 4} [Subsingleton (Fin M.k)] {Δ : MultiAnalyticData M} {m : Fin M.k}

/-- The families `0`, `2` and `0`, `3` of a quadruple are diagrams of the surgered manifold and of
the manifold of the knot with the opposite orientations: the dual tube `D` joins their surfaces and
lower handlebodies off the tube, and the knot is a core dual to a circle of the last family. -/
structure IsTurnedPair (D : DualTube X X₀ T)
    (A : PairEmbedding (reversed X₀) Δ m (show (0 : Fin 4) < 2 by decide))
    (B : PairEmbedding (reversed X) Δ m (show (0 : Fin 4) < 3 by decide)) : Prop where
  /-- The quadruple is admissible. -/
  isAdmissible : M.IsAdmissible
  /-- The last two families are in subordinate position. -/
  position : HasSubordinatePosition (M.curve 2) (M.curve 3) (M.w m) 1
  /-- The surfaces correspond. -/
  toBase_inclusion : ∀ x, D.toBase (A.inclusion x) = B.inclusion x
  /-- The lower handlebodies correspond. -/
  image_lowerBody : D.toBase '' A.lowerBody = B.lowerBody
  /-- The tube is in the upper handlebody. -/
  disjoint : Disjoint T.closedTube B.lowerBody
  /-- The knot is a dual core. -/
  isDualCore : TurnedTwoHandleTriple.IsDualCore B.upperBody (fun i => B.inclusion ∘ M.curve 3 i)
    (range (K 0))

namespace IsTurnedPair

variable {D : DualTube X X₀ T}
  {A : PairEmbedding (reversed X₀) Δ m (show (0 : Fin 4) < 2 by decide)}
  {B : PairEmbedding (reversed X) Δ m (show (0 : Fin 4) < 3 by decide)} (h : IsTurnedPair D A B)
  {W : BasedCobordism X X₀} {c : X.carrier × unitInterval → W.bordism.carrier}
  (hD : ∀ y, D.toBase y ∉ T.closedTube → W.bordism.outEnd y = c (D.toBase y, 1))

/-- The data of the three families. -/
abbrev data (Δ : MultiAnalyticData M) := Δ.face ![0, 2, 3] (by decide) (by norm_num)

include h hD in
/-- The families are subordinate to the knot. -/
theorem isSubordinate :
    TurnedTwoHandleTriple.IsSubordinate W.bordism.outEnd (fun x => c (x, 1)) A.inclusion
      B.inclusion A.lowerBody B.lowerBody B.upperBody T.closedTube (range (K 0)) (M.w m) (M.w m)
      (M.curve 0) (M.curve 0) (M.curve 2) (M.curve 3) (M.curve 3) (Homeomorph.refl M.Surface) := by
  have hk : M.k = 1 := by
    have := Fin.subsingleton_iff_le_one.1 ‹Subsingleton (Fin M.k)›
    have := m.2
    omega
  have hoff : ∀ y ∈ A.lowerBody, D.toBase y ∉ T.closedTube := fun y hy h' =>
    disjoint_left.1 h.disjoint h' (h.image_lowerBody.subset ⟨y, hy, rfl⟩)
  have hmem : ∀ x, A.inclusion x ∈ A.lowerBody := fun x =>
    (A.isDiagram.complexStructure.range_eq.subset (mem_range_self x)).1
  have hw : range M.w = {M.w m} := by
    have : Nonempty (Fin M.k) := ⟨m⟩
    rw [show M.w = fun _ => M.w m from funext fun i => congrArg M.w (Subsingleton.elim i m)]
    exact range_const
  refine ⟨⟨rfl, rfl, fun p => (hD _ (hoff _ (hmem p))).trans
    (congrArg (fun x => c (x, 1)) (h.toBase_inclusion p)), rfl, ?_, mdifferentiable_id,
    mdifferentiable_id⟩, fun x hx => ?_, h.isDualCore, ⟨?_, hasSubordinatePosition_symm
      (M.isCurveFamily_curve 2).injective (fun i => ⟨(M.isCurveFamily_curve 3).continuous i,
        (M.isCurveFamily_curve 3).injective i⟩) h.position⟩, fun P hP => ?_⟩
  · rw [← h.image_lowerBody, image_image]
    exact image_congr fun y hy => hD y (hoff y hy)
  · have h1 := disjoint_left.1 h.disjoint hx
    have h2 := B.isDiagram.isPointed.isHeegaardSplitting.union_eq_univ.ge (mem_univ x)
    exact ⟨h2.resolve_left h1, h1⟩
  · exact Published2.Links.SurgeryTriangle.isPointedTriple_multiDiagram M hk m (by decide)
      (by decide) (by decide)
  · exact eq_zero_of_isTriplyPeriodicDomain (N := M.face ![0, 2, 3] (by decide) (by norm_num))
      (isAdmissible_face h.isAdmissible _ _) hw hP

/-- **The triple of the two-handle turned around** in the quadruple. -/
def triple (hW : W.IsTwoHandle T c)
    {J₀ : A.diagram.StructurePath} {J : B.diagram.StructurePath}
    (hJ₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk A.diagram.nearDiagonal
      A.diagram.metric J₀)
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk B.diagram.nearDiagonal
      B.diagram.metric J) :
    TurnedTwoHandleTriple hW A.diagram J₀ B.diagram J where
  third := M.curve 3
  isTripleDiagram := isTripleDiagram_of_third (X := reversed X₀) (D := A.diagram)
    (M.curve_isSmoothEmbedding 3) (M.curve_disjoint 3) fun p hp => by
      obtain ⟨i, hi, -⟩ := M.component 3 p hp
      obtain rfl : i = m := Subsingleton.elim i _
      exact hi
  transverse_lower := M.transverse 0 3 (by decide)
  transverse_upper := M.transverse 2 3 (by decide)
  no_triple_point := M.no_triple_point 0 2 3 (by decide) (by decide) (by decide)
  marked := Δ.marked
  basepoint_mem := Δ.w_mem _
  nearDiagonal := Δ.nearDiagonal
  metric := Δ.metric
  exists_isNearlySymmetric := Δ.exists_isNearlySymmetric.imp fun _ h => ⟨h 0 2, h 2 3, h 3 0⟩
  meetsEveryRegion := by
    have hC : (⋃ k, range (M.curve 0 k) ∪ range (M.curve 2 k) ∪ range (M.curve 3 k)) =
        ⋃ i, ⋃ c, range (M.curve (![0, 2, 3] i) c) := by
      rw [iUnion_union_distrib, iUnion_union_distrib]
      ext x
      rw [mem_iUnion, Fin.exists_fin_succ, Fin.exists_fin_two]
      exact or_assoc
    have h' : ∀ p ∉ ⋃ k, range (M.curve 0 k) ∪ range (M.curve 2 k) ∪ range (M.curve 3 k),
        ∃ q ∈ Δ.marked, q ∈ connectedComponentIn
          (⋃ k, range (M.curve 0 k) ∪ range (M.curve 2 k) ∪ range (M.curve 3 k))ᶜ p :=
      hC ▸ (data Δ).meetsEveryRegion
    exact h'
  disjoint_closure := disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨Δ.disjoint_closure 0,
    Δ.disjoint_closure 2⟩, Δ.disjoint_closure 3⟩
  surfaceEquiv := ⟨Homeomorph.refl M.Surface, h.isSubordinate hD⟩
  output := J
  intertwines := intertwinesPaths_id _
  isNearlySymmetric := ⟨hJ₀, hJ⟩

end IsTurnedPair

end RefinedNotions.ClosedTwist

end
