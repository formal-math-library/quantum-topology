import Canon.Lemmas.MainEquivalence.Uniformisation.DualShift
import Canon.Lemmas.MainEquivalence.Uniformisation.FrameChanges
import Canon.MainEquivalence.ChangedBundle

/-!
# First-order deformations of bundles with a section at a moving point

A loop `1 + ε v` changes a bundle on a curve, with a frame on the disc at a point, into a bundle
over the dual numbers.  Deformations of a bundle with a section on the disc at a moving point are
compared with these.

## Main definitions

* `ClassicalLanglands.OffPoint.variation`: the torsor off the point, changed by the loop.
* `SatakeTheory.MainEquivalence.PointSection.series`: a section on the disc at a point, in the
  coordinate.
* `SatakeTheory.MainEquivalence.IsDeformedBy`: the deformation is given by the loop `1 + ε v`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DerivedGeometry
  ClassicalLanglands HopfAlgebra LanglandsStatement LanglandsSpectral LaurentSeries Opposite
open DerivedGeometry.ClassicalPrestack
open SatakeTheory.OpenWindow (IsDiscIn)
open scoped LaurentSeries PowerSeries

namespace ClassicalLanglands.OffPoint

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage y)} {ht : IsUniformizerAt y t}
  {H : Type u} [CommRing H] [HopfAlgebra k H] (P : OffPoint (hopfGroup k H) (pointCover ht))
  (v : tangentSpace k H P.algebra⸨X⸩)

/-- The torsor over the dual numbers with its point moved by the loop `1 + ε v`. -/
abbrev variation : OffPoint (hopfGroup k H) (pointCover ht) :=
  (P.push (toDualNumbers P.algebra)).move
    (loopSection k H (dualNumbers P.algebra) (tangentLoop v))

/-- It is the given one at `ε = 0`. -/
def ofVariation : P.variation v ⟶ P :=
  moveTo P.ofConstant (Glueing.map_loopSection_tangentLoop v)

end ClassicalLanglands.OffPoint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)}
  (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage y)}
  {ht : IsUniformizerAt y t} {H : Type u} [CommRing H] [HopfAlgebra k H]
  {P E : BunPoint X (hopfGroup k H)} {x : testScheme P.algebra ⟶ X} (hx : ⊤ ≤ x.left ⁻¹ᵁ V)
  (σ : PointSection P x)

/-- The section on the disc of series. -/
def PointSection.series : discOver k P.algebra ⟶ P.torsor.tot :=
  seriesOn hV hs (isDiscIn_pointDisc hx) ≫ σ.hom

variable [Algebra.FiniteType k H]

/-- A first-order deformation `D` of a bundle with a section on the disc at a moving point is
**given by the loop** `1 + ε v` in the frame `r`. -/
def IsDeformedBy (n : P ⟶ E) (r : DiscFrame ht E) (D : tangentVectors n.map.hom)
    (v : tangentSpace k H E.algebra⸨X⸩) : Prop :=
  ∃ (G : Glueing (r.offPoint.variation v)) (m : P ⟶ G.toBun),
    m.map = CommAlgCat.ofHom (expansionAlong n.map.hom D) ∧
      m ≫ G.hom (Glueing.ofFrame (C := pointCover ht) E r.hom r.hom_proj)
        (r.offPoint.ofVariation v) = n ∧
      discShift (D.1 (curveValue x hx s)) ≫ G.frame ≫ m.torsor.hom =
        discOverMap m.map ≫ σ.series hV hs hx

end SatakeTheory.MainEquivalence

end
