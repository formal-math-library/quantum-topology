/-
Labelled categories with the eigenvalues and the self-duality scalar of parameters.
-/
import Canon.KazhdanWenzl.SelfDualityScalar
import Canon.Lemmas.KazhdanWenzl.BCD.BoxLevel
import Canon.Lemmas.KazhdanWenzl.BCD.Eigenvalues
import Canon.Lemmas.KazhdanWenzl.BCD.Tower

/-!
# The parameters of a labelled category

* `StatementNotions.HasParameters`: the object of one box has the eigenvalues and the self-duality
  scalar of given parameters, up to a root of unity `γ`.
-/

open CategoryTheory

namespace StatementNotions

open TubaWenzl

universe v u

/-- The braiding of the object of one box has the eigenvalues `γ q`, `-γ q⁻¹`, `γ r⁻¹` on the
objects of two boxes in a row, of two boxes in a column and on the unit object, and its self-duality
scalar is `γ ^ 2 d`. -/
def HasParameters {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] (X : YoungDiagram → C) (P : Param ℂ) (γ : ℂ) : Prop :=
  HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (γ * P.q) (-γ * (P.q : ℂ)⁻¹)
      (γ * (P.r : ℂ)⁻¹) ∧
    IsSelfDualityScalar ℂ (X oneBox) (γ ^ 2 * P.d)

end StatementNotions
