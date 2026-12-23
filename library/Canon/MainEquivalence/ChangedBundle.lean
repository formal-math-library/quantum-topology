import Canon.LanglandsStatement.SquareRootGerbe
import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Sections
import Canon.Lemmas.MainEquivalence.Hecke.ModificationClass

/-!
# Bundles changed by a loop at a moving point

Let a bundle on a curve, over an algebra, have a section on the disc at a point of the curve over
the same algebra.  A loop over an algebra under it changes the bundle at the point into another one.

## Main definitions

* `SatakeTheory.MainEquivalence.IsChangedBy`: the bundle changed by a loop.
* `SatakeTheory.MainEquivalence.rootWithPoint`: a square root and a point of the curve.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H]

/-- A bundle over an algebra under `P.algebra` is `P`, changed at the point `x` by a loop in the
section `σ` of `P` on the disc at `x`. -/
def IsChangedBy {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V)
    (hs : IsCoordinate X.hom s) {P : BunPoint X (hopfGroup k H)} {x : testScheme P.algebra ⟶ X}
    (hx : ⊤ ≤ x.left ⁻¹ᵁ V) (σ : PointSection P x) {Q : BunPoint X (hopfGroup k H)}
    (ψ : P.algebra ⟶ Q.algebra) (g : LoopGroup k H Q.algebra) : Prop :=
  ∃ M : Modification Q.algebra (fun _ : PUnit.{u + 1} => x) P.torsor, M.map = ψ.hom ∧
    M.source = Q.torsor ∧ σ.modificationClass (fun _ => rfl) hV hs hx M = loopTorsorClass k H _ g

/-- A square root at a bundle, with a point of the curve. -/
def rootWithPoint {L : StackLine (bunStack X (hopfGroup k H))} (P : SquareRootPoint L)
    (x : testScheme P.point.algebra ⟶ X) :
    ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj where
  fst := P
  snd := ⟨P.point.algebra, fun _ => x⟩
  iso := Iso.refl _
  isHomLift := IsHomLift.map (𝟭 (CommAlgCat.{u} k)) (𝟙 P.point.algebra)

end SatakeTheory.MainEquivalence

end
