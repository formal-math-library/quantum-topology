import Canon.MainEquivalence.PointValues

/-!
# Covectors of bundles changed by loops

Let a bundle on a curve have a frame on the disc at a point `x`.  A loop changes it into another
bundle, which is the same off `x`.  A covector of one of them is *moved* to a covector of the other
if they agree off `x`; then their linear forms are conjugate.

## Main definitions

* `SatakeTheory.MainEquivalence.DiscFrame.offPoint`: the bundle off the point.
* `SatakeTheory.MainEquivalence.discFrame`: the frame of a glued bundle.
* `SatakeTheory.MainEquivalence.IsMoved`: moved covectors.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement
open DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t} {E : BunPoint X (hopfGroup k H)}

/-- The bundle off the point, with its frame near it. -/
abbrev DiscFrame.offPoint (r : DiscFrame ht E) : OffPoint (hopfGroup k H) (pointCover ht) :=
  OffPoint.ofFrame E r.hom r.hom_proj

/-- The frame of a glued bundle on the disc. -/
def discFrame {Q : OffPoint (hopfGroup k H) (pointCover ht)} (F : Glueing Q) :
    DiscFrame ht F.toBun :=
  ⟨F.frame, F.frame_proj⟩

variable [Algebra.FiniteType k H]

/-- **The covector of a bundle changed by a loop** that agrees with a given one off the point. -/
def IsMoved (r : DiscFrame ht E) (ξ : Covector (X := bunStack X (hopfGroup k H)) E)
    (g : LoopGroup k H E.algebra) {F : Glueing (r.offPoint.move (loopSection k H E.algebra g))}
    (ξ' : Covector (X := bunStack X (hopfGroup k H)) F.toBun) : Prop :=
  ∀ v, loopForm (discFrame F) ξ' v = loopForm r ξ (tangentAdjoint g v)

end SatakeTheory.MainEquivalence

end
