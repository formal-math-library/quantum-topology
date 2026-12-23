/-
Maps of the signed complexes of two families of circles that add a crossing of the torus.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.CarriedComplexes
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CircleComplexes
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.LastSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.NeckAngles
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BentSystems

/-!
# Adding a crossing

A torus takes the place of a disc of a surface, and two families of circles get one more circle each
on the torus.  With a crossing of these circles the generators of the surface become generators of
the new surface.  The sign of a generator is that with which the last crossing is added to the other
ones, and with these signs the one complex may be carried to the other.

## Main definitions

* `RefinedNotions.SignedNaturality.markedSign`: the sign of a generator over a marked surface.
* `RefinedNotions.SignedNaturality.IsCrossingHom`: the morphism is given by `x ↦ x × {p}`.

## Main results

* `RefinedNotions.SignedNaturality.lastSign_overGenerator`: near a long neck the signs are those of the
  neck.
* `RefinedNotions.SignedNaturality.IsCrossingHom.eq`: the morphism is unique.
* `RefinedNotions.SignedNaturality.IsCrossingHom.isIso`: it is an isomorphism.
-/

open CategoryTheory Set Function Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Stab FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FurtherProofs.NeckTriangles
open FarFloer.Signs hiding crossAngle
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- **The signs near a long neck** are those of the last crossing. -/
theorem lastSign_overGenerator {D : MultiDiagram 3} {T : MarkedCircles}
    {c : BoundaryCoordinates D.Surface 1} (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)) {i j : Fin 3}
    (x : D.Generator i j) {p : AngleTorus} (hp : p ∈ range (T.circle i) ∩ range (T.circle j)) :
    lastSign (crossingFrame ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
      (overGenerator hc hdis T.isTorusSystem x hp).1).1 = SignedNecks.neckSign T p x := by
  have : NeZero D.d := ⟨D.d_pos.ne'⟩
  exact (congrArg lastSign
    (crossingFrame_overGenerator (by norm_num) hc hdis T.isTorusSystem x hp)).trans
      (lastSign_withAngle _ _)

/-- The sign of a generator over a marked surface with which its last crossing is added. -/
def markedSign (D : PointedDiagram) (X : MarkedSurface D.Surface) (x : D.Generator) : ℤˣ :=
  lastSign (crossingFrame (markedDiagram D X).lower (markedDiagram D X).upper
    (markedGenerator D X x).1).1

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {E : PointedDiagram} {N : NeckPlace E}
  {c : BoundaryCoordinates E.Surface 1} {l : ℝ} {hc : IsShrunkCoordinate c N.coord l} {m : Fin E.k}
  {u : C(E.Surface, Circle)} {u' : C((N.model hc).Surface, Circle)} {p : AngleTorus}
  {S : TupleSystem E} {a b : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
  {hx : Crosses a b} {Z : MarkedSurface E.Surface} {r : CirclePath S ha hb hx Z}
  {S' : TupleSystem (N.model hc)} {a' b' : CircleFamily (N.model hc)}
  {ha' : IsDiagramFamily (N.model hc) a'} {hb' : IsDiagramFamily (N.model hc) b'}
  {hx' : Crosses a' b'} {X : MarkedSurface (N.model hc).Surface}
  {q : CirclePath (E := N.model hc) S' ha' hb' hx' X}

variable (u u' m p r q) in
/-- The morphism `g` is given by `x ↦ x × {p}`: the families of the second path have one more circle
each on the torus, the generators `x × {p}` are those of the second path, and with the signs of
their last crossings the complex of the first path is carried to that of the second one. -/
def IsCrossingHom (g : (circleComplex u m r).group ⟶
    (circleComplex (E := N.model hc) u' m q).group) : Prop :=
  (∃ α, a' = N.addCircle hc a α) ∧ (∃ β, b' = N.addCircle hc b β) ∧
    ∃ ι : (circleComplex u m r).basis → (circleComplex (E := N.model hc) u' m q).basis,
      Surjective ι ∧ (∀ x, (ι x).1.1 = gluePoint (oldMap c) (x.1.1, newMap c p)) ∧
        ∃ k : (circleComplex u m r).IsCarriedBy (circleComplex (E := N.model hc) u' m q) ι
          fun x => markedSign (withCircles ha' hb' hx') X (ι x).1, g = ClassComplex.hom _ k.isMap

namespace IsCrossingHom

/-- **There is one such morphism.** -/
theorem eq {g g'} (h : IsCrossingHom m u u' p r q g) (h' : IsCrossingHom m u u' p r q g') :
    g = g' := by
  obtain ⟨-, -, ι, -, hι, k, rfl⟩ := h
  obtain ⟨-, -, ι', -, hι', k', rfl⟩ := h'
  obtain rfl : ι = ι' := funext fun x => Subtype.ext (Subtype.ext ((hι x).trans (hι' x).symm))
  rfl

/-- **It is an isomorphism.** -/
theorem isIso {g} (h : IsCrossingHom m u u' p r q g) : IsIso g := by
  obtain ⟨-, -, ι, hs, -, k, rfl⟩ := h
  exact k.isIso_hom hs

end IsCrossingHom

end RefinedNotions.SignedNaturality
