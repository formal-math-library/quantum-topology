/-
Adjoint defects in the homotopy 2-category of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.ConformalNets.DefectClasses
import Canon.Lemmas.StatementNotions.Dicategory.AmbidextrousCells
import Canon.Lemmas.FieldTheoryResults.ConformalNets.AdjunctionBundles
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorFiniteNet

/-!
# Adjoint defects in the homotopy 2-category of a dicategory object

The evaluation and the coevaluation of a finite conformal net are adjoint on both sides. Their units
and counits are dualisable sectors, which have one adjoint on both sides.

## Main results

* `StatementNotions.ConformalNets.exists_adjoint_defects`
-/

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConformalNets ConformalNet VonNeumannAlgebra

noncomputable section

namespace StatementNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open HomotopyOneCategory HomotopyTwoCategory

variable {O : FieldTheoryResults.ConformalNets.Operations} {C : Dicategory ConcreteTwoCategory.smc.{1, 0}}
  (h : IsNetsDicategory O C.toTransformations) {A B : FiniteNet}

/-- A dualisable sector has one adjoint on both sides. -/
theorem isAmbidextrous_two {D E : Defect A B} (H : DefectSector D E) (hH : H.sector.IsDualizable) :
    IsAmbidextrous ((defectReading h).two H) :=
  let ⟨K, hK, hH⟩ := (sectorReading h A B).exists_adjoints H hH
  ⟨sectorMor h H, sectorMor h K, hH, hK, rfl⟩

/-- Defects that are adjoint by dualisable sectors. -/
theorem areAdjoint_of_separableTriangles {F : Defect A B} {G : Defect B A} {FG : Defect A A}
    {GF : Defect B B} {φ : BicolouredNet.Fusion F.net G.net FG.net}
    {ψ : BicolouredNet.Fusion G.net F.net GF.net} {η : DefectSector (Defect.identity B) GF}
    {ε : DefectSector FG (Defect.identity A)} (hη : η.sector.IsDualizable)
    (hε : ε.sector.IsDualizable) (w : SatisfiesSeparableTriangle φ ψ η.sector ε.sector)
    (w' : SatisfiesSeparableTriangle' φ ψ η.sector ε.sector) :
    AreAdjoint (homMk ((defectReading h).one G)) (homMk ((defectReading h).one F)) := by
  obtain ⟨adj, hu, hv⟩ := (defectReading h).exists_adjunction_of_separableTriangles w w'
  refine ⟨_, _, adj, ⟨?_, ?_⟩, rfl, rfl⟩
  · rw [hu]
    exact .comp (.of_isIso _) (.comp (isAmbidextrous_two h η hη) (.of_isIso _))
  · rw [hv]
    exact .comp (.of_isIso _) (.comp (isAmbidextrous_two h ε hε) (.of_isIso _))

/-- **The evaluation and the coevaluation of a finite net are adjoint on both sides.** -/
theorem exists_adjoint_defects (N : FiniteNet) :
    ∃ (T : FiniteNet) (τ : Net.TensorProduct N.net N.net.reverse T.net)
      (r : Defect T FiniteNet.trivial) (s : Defect FiniteNet.trivial T),
      (Net.IsEvaluation τ r.net ∧ Net.IsCoevaluation τ.swap s.net) ∧
        AreAdjoint (homMk ((defectReading h).one r)) (homMk ((defectReading h).one s)) ∧
          AreAdjoint (homMk ((defectReading h).one s)) (homMk ((defectReading h).one r)) := by
  obtain ⟨T, τ, r, s, F₁, G, φF, φG, η, ε, η', ε', hrs, ⟨hη, hε, hη', hε'⟩, h₁, h₂, h₃, h₄⟩ :=
    exists_adjunctionBundles N fun T _ ⟨σ⟩ =>
      isFinite_tensorProduct σ N.isConformal N.isFinite N.isConformal.reverse N.isFinite.reverse
  exact ⟨T, τ, r, s, hrs, areAdjoint_of_separableTriangles h hη' hε' h₃ h₄,
    areAdjoint_of_separableTriangles h hη hε h₁ h₂⟩

end StatementNotions.ConformalNets
