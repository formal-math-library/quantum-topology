import Canon.Lemmas.LanglandsStatement.HeckeTwist.ForgottenLoops
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.LabelChange
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.UntwistProduct
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.HalfTwistedLine
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.InverseColours
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.TupleCrystals

/-!
# Half-twisted crystals with given untwisted class

For a trivialised line every crystal on the product of its base with another prestack is the
untwisting of a half-twisted one, and the class of the latter is that of the crystal times a fixed
invertible class.  So on the bundles with a root and a tuple of points there are half-twisted
crystals that are invertible on the bundles of given degrees and zero off them.

## Main results

* `SatakeTheory.Tori.exists_halfTwistedProd`: half-twisted crystals with given untwisted class.
* `SatakeTheory.Tori.exists_isDegreeLine`: half-twisted crystals on the bundles of given degrees.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProductFst)
open DerivedGeometry.Prestack (pullbackClass sheafClass underlyingPullback SheafClasses)
open SatakeTheory.ModuleFibre

noncomputable section

namespace SatakeTheory.Tori

section Line

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k} {L : StackLine W}

/-- **Half-twisted crystals with given untwisted class**, for a trivialised line: their classes are
those of crystals of the base times that of a line. -/
theorem exists_halfTwistedProd (t : StackLine.Iso (StackLine.trivial W) L)
    (T : ClassicalPrestack k) :
    ∃ ν : SheafClasses ((squareRootGerbe L).prod T).deRham, IsUnit ν ∧
      ∀ c : SheafClasses (W.prod T).deRham, ∃ M : (halfTwistedProd L T : SSet.{u + 1}) _⦋0⦌,
        sheafClass M.1 = ν * pullbackClass (deRhamMap (squareRootGerbeProdProj L T)) c ∧
          pullbackClass (deRhamMap (prodSection T t)) (sheafClass M.1) = c := by
  obtain ⟨μ, hμ, hμ₁, hμ₂⟩ := exists_halfTwistedLine (prodTrivialisation T t)
  refine ⟨pullbackClass (deRhamMap (prodToGerbe L T)) (sheafClass μ),
    (IsUnit.of_mul_eq_one _ hμ₁).map _, fun c => ?_⟩
  obtain ⟨M, hM⟩ := Prestack.exists_sheafClass_eq
    (sheafClass μ * pullbackClass (deRhamMap (squareRootGerbeProj (prodLine L T))) c)
  let M' : (halfTwisted (prodLine L T) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨M, mem_halfTwisted_of_sheafClass_eq_mul hμ c hM⟩
  have h : sheafClass ((toHalfTwistedProd L T).app _ M').1 =
      pullbackClass (deRhamMap (prodToGerbe L T)) (sheafClass M) :=
    (Prestack.pullbackClass_sheafClass _ _).symm
  refine ⟨(toHalfTwistedProd L T).app _ M', ?_, ?_⟩
  · rw [h, hM, map_mul, pullbackClass_deRhamMap_comp]
  · rw [h, ← pullbackClass_deRhamMap_comp]
    have : (prodSection T t).comp (prodToGerbe L T) = sqrtSection (prodTrivialisation T t) := rfl
    rw [this, hM, map_mul, hμ₂, one_mul, ← pullbackClass_deRhamMap_comp]
    obtain ⟨N, rfl⟩ := Prestack.exists_sheafClass_eq c
    rw [Prestack.pullbackClass_sheafClass]
    exact congrArg (fun F => sheafClass (F.app _ N)) ((congrArg underlyingPullback
      (deRhamMap_eq_of_toFunctor_eq (f := (sqrtSection (prodTrivialisation T t)).comp
        (squareRootGerbeProj (prodLine L T))) (g := BasedFunctor.id _) (sqrtSection_proj _))).trans
        (dmodPullback_based_id _))

/-- Invertible multiples of pullbacks are invertible and zero where the crystals are. -/
theorem IsLineOn.of_mul_pullback {Y : ClassicalPrestack k} {D E : ObjectProperty Y.obj}
    {δ : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌} (hδ : IsLineOn D E δ)
    {J : W.toBasedCategory ⥤ᵇ Y.toBasedCategory} {ν : SheafClasses W.deRham} (hν : IsUnit ν)
    {M : (Prestack.QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}
    (h : sheafClass M = ν * pullbackClass (deRhamMap J) (sheafClass δ)) :
    IsLineOn (fun w => D (J.obj w)) (fun w => E (J.obj w)) M := by
  refine ⟨fun G hG => ?_, fun G hG => ?_⟩
  · rw [h, map_mul, ← pullbackClass_deRhamMap_comp]
    exact (hν.map _).mul (hδ.1 (G.comp J) hG)
  · obtain ⟨N, rfl⟩ := Prestack.exists_sheafClass_eq ν
    exact isZero_obj_of_mul_pullback h G (hδ.2 (G.comp J) hG)

end Line

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}
  {L : StackLine (bunStack X (hopfGroup k H))} {r : ℕ} {s : ℕ}
  {χ : Fin r → (AddMonoidAlgebra k ℤ →ₐc[k] H)} {d : Fin r → ℤ}

/-- **There are invertible half-twisted crystals** for a trivialised line. -/
theorem exists_isUnit_tupleCrystal
    (t : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L) (s : ℕ) :
    ∃ M : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}) _⦋0⦌,
      IsUnit (sheafClass (tupleCrystal (k := k) M)) := by
  obtain ⟨ν, hν, h⟩ := exists_halfTwistedProd t (pointsStack X (ULift.{u} (Fin s)))
  obtain ⟨M, hM, -⟩ := h 1
  refine ⟨M, ?_⟩
  have h' : IsUnit (sheafClass M.1) := hM ▸ hν.mul (isUnit_one.map _)
  exact h'

/-- **There are half-twisted crystals on the bundles of given degrees** for a trivialised line. -/
theorem exists_isDegreeLine [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    (t : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L)
    (χ : Fin r → (AddMonoidAlgebra k ℤ →ₐc[k] H)) (d : Fin r → ℤ) :
    ∃ M : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}) _⦋0⦌,
      IsDegreeLine χ d (tupleCrystal (k := k) M) := by
  obtain ⟨ν, hν, h⟩ := exists_halfTwistedProd t (pointsStack X (ULift.{u} (Fin s)))
  obtain ⟨δ, hδ⟩ := exists_degreeSheaf (X := X) χ d
  let J : (rootedTuples L s).toBasedCategory ⥤ᵇ (bunStack X (hopfGroup k H)).toBasedCategory :=
    (fiberProductFst (squareRootGerbe L).toFinal _).comp (squareRootGerbeProj L)
  obtain ⟨M, hM, -⟩ := h (pullbackClass (deRhamMap (fiberProductFst _ _)) (sheafClass δ))
  rw [← pullbackClass_deRhamMap_comp] at hM
  exact ⟨M, hδ.of_mul_pullback (J := J) hν hM⟩

/-- The class of the pullback along a change of labels. -/
theorem sheafClass_labelPullback {s' : ℕ} (φ : Fin s → Fin s')
    (M : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}) _⦋0⦌) :
    sheafClass (tupleCrystal (k := k) ((labelPullback L φ).app _ M)) =
      pullbackClass (deRhamMap (ModuleFibre.relabel L fun i => ULift.up (φ i.down)))
        (sheafClass (tupleCrystal (k := k) M)) :=
  (Prestack.pullbackClass_sheafClass _ _).symm

/-- The pullback of an invertible crystal along a change of labels is invertible. -/
theorem isUnit_labelPullback {s' : ℕ} (φ : Fin s → Fin s')
    {M : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}) _⦋0⦌}
    (hM : IsUnit (sheafClass (tupleCrystal (k := k) M))) :
    IsUnit (sheafClass (tupleCrystal (k := k) ((labelPullback L φ).app _ M))) :=
  sheafClass_labelPullback φ M ▸ hM.map _

/-- Degree lines pull back along changes of labels. -/
theorem IsDegreeLine.labelPullback {s' : ℕ} (φ : Fin s → Fin s')
    {M : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}) _⦋0⦌}
    (hM : IsDegreeLine χ d (tupleCrystal (k := k) M)) :
    IsDegreeLine χ d (tupleCrystal (k := k) ((labelPullback L φ).app _ M)) :=
  IsLineOn.of_mul_pullback hM (J := ModuleFibre.relabel L fun i => ULift.up (φ i.down)) isUnit_one
    ((sheafClass_labelPullback φ M).trans (one_mul _).symm)

end SatakeTheory.Tori

end
