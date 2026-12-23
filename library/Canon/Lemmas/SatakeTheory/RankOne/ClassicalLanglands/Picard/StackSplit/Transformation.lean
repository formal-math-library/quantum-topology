import Canon.ClassicalLanglands.Picard.Stack
import Canon.Lemmas.ClassicalLanglands.Picard.StackSplit.PointLift
import Canon.Lemmas.ClassicalLanglands.Picard.StackSplit.TransLift
import Canon.Lemmas.ClassicalLanglands.Picard.StackSplit.Whisker
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.StackSplit.ClassOfBundle

/-!
# The Picard stack splits

Let `W` represent the rigidified Picard functor of a pointed scheme `(X, x)` over `B` on which
functions on opens of the base give all functions over their preimages. Sending a line bundle on
`X ×_B S` to the point of `W` given by its class and to its restriction along `x` is an
equivalence of the Picard stack with the product of `W` and the classifying stack of `𝔾ₘ`.

## Main results

* `AlgebraicGeometry.lineBundleStackPullback`: inverse images between stacks of line bundles.
-/

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped CategoryTheory.Bicategory

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-- Inverse image along a natural transformation, between stacks of line bundles. -/
def lineBundleStackPullback {C : Type w} [Category.{v} C] {F F' : C ⥤ Scheme.{u}} (τ : F' ⟶ F) :
    Pseudofunctor.StrongTrans (lineBundleStack F) (lineBundleStack F') :=
  ((Pseudofunctor.natTransComp (NatTrans.op τ) moduleInverseImage).restrictProperty
    (P := invertibleProperty F) (Q := invertibleProperty F')
    fun c _ hM => hM.pullback (τ.app c.as.unop)).mapCore

variable {B : Scheme.{u}} {X : Over B} (x : 𝟙_ (Over B) ⟶ X)

/-- The sections given by `x`, as a natural transformation. -/
def sectionAlongTrans : Over.forget B ⟶ tensorLeft X ⋙ Over.forget B where
  app S := (sectionAlong x S).left
  naturality _ _ f := (sectionAlong_naturality x f).symm

end SatakeTheory.RankOne.AlgebraicGeometry

end
