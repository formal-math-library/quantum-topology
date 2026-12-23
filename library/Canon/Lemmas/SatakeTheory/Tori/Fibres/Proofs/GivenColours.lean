import Canon.LanglandsStatement.LanglandsFunctor
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.FirstPower
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.CharacterRepresentations
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ExteriorTensors
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.FusedColours
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TrivialAction

/-!
# Colours given by representations

A sheaf on the prestack spread over the curve gives a colour.  The colour is given by a
representation when the class of the sheaf is that of the representation, pulled back along the
value at the label.

## Main results

* `SatakeTheory.isGivenByRepresentation_ofComodule`: the colour of a representation at one label.
* `SatakeTheory.exists_steps_of_sheafClass`: two colours at one label and their convolution.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.UnitAssociative (steps stepsMap all surjective_all stepInert)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {n : ℕ} {H : Type u} [CommRing H] [HopfAlgebra k H] {η : classifyingPoints k H ⟶ W.obj}

/-- **The colour of a representation at one label**: the class of the sheaf is that of the
representation, pulled back along the value at the label. -/
theorem isGivenByRepresentation_ofComodule {V : FDComod.{u, u} k H} {c : SheafClasses W}
    (hc : IsRepresentationClass η (degreeZero V) c)
    {M : (QCoh (spreadPrestack X W (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hM : sheafClass M = pullbackClass (Tori.entryValue X W ⟨0⟩) c) :
    IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V)
      ((fromSpreadSheaves X W 0).app _ M).1 := by
  obtain ⟨s, x, hs, rfl, hx⟩ := hc
  refine isGivenByRepresentation_fromSpreadSheaves (isRepresentationSheaf_powerEval hs V hx)
    (hM.trans ?_)
  rw [← spreadValues_powerEval, ← pullbackClass_pullbackClass, pullbackClass_sheafClass]

/-- **Two colours at one label**, from the class of their convolution. -/
theorem exists_steps_of_sheafClass {M M' N : (QCoh (spreadPrestack X W (Labels.{u} 0)) :
      SSet.{u + 1}) _⦋0⦌} (h : sheafClass N = sheafClass M * sheafClass M') :
    ∃ w : (fibre (representationFamily.proj X W) (nerveEquiv.symm (steps.{u + 1} 2)) :
        SSet.{u + 1}) _⦋0⦌,
      Carries (K := Δ[0]) (representationFamily.proj X W) (stepInert (p := 1) 0) (SSet.const w)
        (SSet.const ((fromSpreadSheaves X W 0).app _ M)) ∧
      Carries (K := Δ[0]) (representationFamily.proj X W) (stepInert (p := 1) 1) (SSet.const w)
        (SSet.const ((fromSpreadSheaves X W 0).app _ M')) ∧
      Carries (K := Δ[0]) (representationFamily.proj X W) (stepsMap (all 2) (surjective_all 1))
        (SSet.const w) (SSet.const ((fromSpreadSheaves X W 0).app _ N)) := by
  obtain ⟨_, _, _, hN⟩ := exists_isPointwiseTensorOf_const (K := Δ[0]) (b := SSet.const N)
    (a := ![SSet.const M, SSet.const M'])
    ((Operators.isTensorOf_pair_iff (C := ⟨_, qcohProj _, isSymmetricMonoidal_qcoh _⟩)).2
      (sheafClass_eq_mul_iff.1 h))
    (Fin.forall_fin_two.2 ⟨SSet.const_comp _ _, SSet.const_comp _ _⟩) (SSet.const_comp _ _)
  obtain ⟨w, hw, hw'⟩ := exists_steps hN.isTensorOfSheaves
  obtain ⟨w, rfl⟩ : ∃ w₀, w = SSet.const w₀ :=
    ⟨yonedaEquiv w, (yonedaEquiv.symm_apply_apply w).symm.trans (yonedaEquiv_symm_zero _)⟩
  have e (F) (f : steps.{u + 1} 2 ⟶ steps 1) := congrArg (Carries (K := Δ[0])
    (representationFamily.proj X W) f (SSet.const w)) (SSet.const_comp F (fromSpreadSheaves X W 0))
  exact ⟨w, (e M _).mp (hw 0), (e M' _).mp (hw 1), (e N _).mp hw'⟩

end SatakeTheory
