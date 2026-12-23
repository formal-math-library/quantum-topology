/-
Duals of nets in the homotopy category of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.ConformalNets.DefectClasses
import Canon.Lemmas.StatementNotions.ConformalNets.TensorClasses
import Canon.Lemmas.FieldTheoryResults.ConformalNets.DualityWitnesses
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalPairing
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Duals of nets in the homotopy category

In the homotopy category of a dicategory object of conformal nets with spatial tensor products, the
object of a finite net is a dual of that of the opposite net, with the evaluation and the
coevaluation defect as evaluation and coevaluation.

## Main results

* `StatementNotions.ConformalNets.exists_exactPairing`: the dual.
-/

open CategoryTheory MonoidalCategory VonNeumannAlgebra ConformalNet FieldTheoryResults FieldTheoryResults.ConformalNets
  FieldTheoryResults.ConcreteTwoCategory

noncomputable section

namespace StatementNotions.ConformalNets

open HoCat

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

/-- The opposite of a finite net. -/
abbrev oppositeNet (N : FiniteNet) : FiniteNet :=
  ⟨N.net.reverse, N.isConformal.reverse, N.isFinite.reverse⟩

variable {S : SpatialTensor} {O : FieldTheoryResults.ConformalNets.Operations}
  {C : Dicategory smc.{1, 0}} (h : IsNetsDicategory O C.toTransformations)
  (t : HasNetTensorCells S C.toCells)

include t in
/-- **The object of a finite net is a dual of that of the opposite net**: up to isomorphisms of
0-cells, the coevaluation is the coevaluation defect and the evaluation the evaluation defect. -/
theorem exists_exactPairing_companion (N : FiniteNet) {T : FiniteNet}
    {τ : Net.TensorProduct N.net N.net.reverse T.net} {r : Defect T FiniteNet.trivial}
    {s : Defect FiniteNet.trivial T} (hr : Net.IsEvaluation τ r.net)
    (hs : Net.IsCoevaluation τ.swap s.net) :
    ∃ (p : ExactPairing (netObject h (oppositeNet N)) (netObject h N))
      (e : (𝟙_ (HoCat C)).cell ≅ (netObject h FiniteNet.trivial).cell)
      (m : (netObject h (oppositeNet N) ⊗ netObject h N).cell ≅ (netObject h T).cell)
      (m' : (netObject h N ⊗ netObject h (oppositeNet N)).cell ≅ (netObject h T).cell),
      (companionFunctor C).map e.hom ≫ defectArrow h s =
          p.coevaluation' ≫ (companionFunctor C).map m.hom ∧
        (companionFunctor C).map m'.hom ≫ defectArrow h r =
          p.evaluation' ≫ (companionFunctor C).map e.hom := by
  obtain ⟨e, m, ⟨⟨ε, hε⟩, hμ⟩, hnat, hassoc, hright, hleft⟩ := exists_tensorComparisons h t
  obtain ⟨p, hp, hp'⟩ := exists_exactPairing_of_zigzags (pt := netObject h)
    (one := fun D => defectArrow h D)
    (R := fun D E => ∃ (H : DefectSector D E) (K : DefectSector E D) (V : DefectSector D D)
      (V' : DefectSector E E), (Sector.IsVerticalFusion H.sector K.sector V.sector ∧
        V.sector.IsVacuum) ∧ Sector.IsVerticalFusion K.sector H.sector V'.sector ∧
          V'.sector.IsVacuum) e m
    (fun a => oneClass_eq_iff.2 ⟨((defectReading h).unit a).symm⟩)
    (fun D E F φ => oneClass_eq_iff.2 ⟨(defectReading h).comp φ⟩)
    (fun D E ⟨H, K, V, V', ⟨w, hV⟩, w', hV'⟩ =>
      have := (defectReading h).isIso_two H K V V' w hV w' hV'
      oneClass_eq_iff.2 ⟨@asIso _ _ _ _ ((defectReading h).two H) this⟩)
    hnat hassoc hright hleft (a := N) (b := oppositeNet N) τ τ.swap r s
    (exists_zigzag_witnesses N τ τ.swap r s hr hs) (exists_zigzag'_witnesses N τ τ.swap r s hr hs)
  obtain ⟨μ, hμ₁⟩ := hμ (a := oppositeNet N) (b := N) τ.swap
  obtain ⟨μ', hμ₂⟩ := hμ (a := N) (b := oppositeNet N) τ
  have h₁ : e.hom ≫ defectArrow h s = p.coevaluation' ≫ (m τ.swap).hom := by simp [hp]
  have h₂ : (m τ).hom ≫ defectArrow h r = p.evaluation' ≫ e.hom := by simp [hp']
  exact ⟨p, @asIso _ _ _ _ ε (C.isIso₀ ε), @asIso _ _ _ _ μ (C.isIso₀ μ),
    @asIso _ _ _ _ μ' (C.isIso₀ μ'),
    (congrArg (· ≫ defectArrow h s) hε).trans (h₁.trans (congrArg (p.coevaluation' ≫ ·) hμ₁.symm)),
    (congrArg (· ≫ defectArrow h r) hμ₂).trans (h₂.trans (congrArg (p.evaluation' ≫ ·) hε.symm))⟩

include t in
/-- **The object of a finite net is a dual of that of the opposite net**: up to comparisons, the
coevaluation is the coevaluation defect and the evaluation the evaluation defect. -/
theorem exists_exactPairing (N : FiniteNet) {T : FiniteNet}
    {τ : Net.TensorProduct N.net N.net.reverse T.net} {r : Defect T FiniteNet.trivial}
    {s : Defect FiniteNet.trivial T} (hr : Net.IsEvaluation τ r.net)
    (hs : Net.IsCoevaluation τ.swap s.net) :
    ∃ p : ExactPairing (netObject h (oppositeNet N)) (netObject h N),
      Nonempty (Arrow.mk p.coevaluation' ≅ Arrow.mk (defectArrow h s)) ∧
        Nonempty (Arrow.mk p.evaluation' ≅ Arrow.mk (defectArrow h r)) := by
  obtain ⟨p, e, m, m', hs, hr⟩ := exists_exactPairing_companion h t N hr hs
  let F := companionFunctor C
  exact ⟨p, ⟨Arrow.isoMk (F.mapIso e) (F.mapIso m) hs⟩, ⟨Arrow.isoMk (F.mapIso m') (F.mapIso e) hr⟩⟩

end StatementNotions.ConformalNets
