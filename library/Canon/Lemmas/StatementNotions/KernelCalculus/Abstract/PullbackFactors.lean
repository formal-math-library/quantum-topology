/-
The derived pullback on complexes.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Pullback
import Canon.Lemmas.StatementNotions.KernelCalculus.Abstract.Totalisation

/-!
# The derived pullback on complexes
-/

open CategoryTheory CategoryTheory.Linear

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

/-- On complexes the derived pullback is the totalised bar complex. -/
def derivedPullbackFactors (φ : Map X Y) :
    DerivedCategory.Q ⋙ derivedPullback φ ≅
      HomologicalComplex₂.totalisation (RightModule.bar φ.bimodule) ⋙ DerivedCategory.Q :=
  HomologicalComplex₂.derivedTotalisationIso _ _

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram
