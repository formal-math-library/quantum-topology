import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.GerbeBunCharts
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.BundleCharts
import Canon.Lemmas.MainEquivalence.Truncation.StepCharts

/-!
# The charts of a contracting step of the stack of bundles

Let an open part of the gerbe of square roots of a line on the stack of bundles be the union of
another one and of zero sections of contracting charts. Its points are reached from smooth charts in
the smaller part and from contracting charts.

## Main results

* `SatakeTheory.MainEquivalence.exists_chart_of_isContractingStep`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
  (L : StackLine (bunStack C ((Spec (.of H)).asOver (Spec (.of k)))))

attribute [local instance] ContractingChart.commRing ContractingChart.algebra

/-- **The charts of a contracting step of the stack of bundles.** -/
theorem exists_chart_of_isContractingStep (hG : HopfAlgebra.IsReductive k H)
    {U U' : ObjectProperty (squareRootGerbe L).obj} (hU : (squareRootGerbe L).IsOpenPart U)
    (hU' : (squareRootGerbe L).IsOpenPart U')
    (h : (squareRootGerbe L).IsContractingStep U U') (x : (squareRootGerbe L).obj) (hx : U' x)
    (p : PrimeSpectrum ((squareRootGerbe L).p.obj x)) :
    ∃ (w b : (squareRootGerbe L).obj) (m : x ⟶ b) (_ : w ⟶ b),
      ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap ((squareRootGerbe L).p.map m).hom.toRingHom) ∧
      Algebra.Smooth k ((squareRootGerbe L).p.obj w) ∧
      (squareRootGerbe L).HasInfinitesimalLifting w ∧ U' w ∧
      (U w ∨ ∃ (c : (squareRootGerbe L).ContractingChart) (d : ℕ),
        Nonempty (CoordinateSystem k c.base (Fin d)) ∧ c.point = w ∧
          ∀ (y : (squareRootGerbe L).obj) (f : c.point ⟶ y),
            U y ↔ c.zeroIdeal.map ((squareRootGerbe L).p.map f).hom = ⊤) := by
  obtain ⟨I, a, ha, ha', hI⟩ := exists_smooth_gerbeCharts hG C L
  refine h.exists_smooth (fun x p => ?_) hU hU' (fun ha hb _ _ =>
    CoarseFunctor.haveSmoothCoproduct L ha hb) hx p
  obtain ⟨i, b, m, ⟨n⟩, hm, hp⟩ := hI x p
  exact ⟨a i, b, m, n, hm, hp, ha i, ha' i⟩

end SatakeTheory.MainEquivalence

end
