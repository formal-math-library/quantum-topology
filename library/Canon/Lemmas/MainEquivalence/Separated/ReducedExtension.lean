/-
Reduced algebras over a domain of characteristic zero stay reduced over larger fields.
-/
import Canon.Lemmas.SatakeTheory.Existence.Values.SmoothOverReduced
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Locus

/-!
# Reduced algebras over extensions of fields

Over a field of characteristic zero every domain of finite type is generically smooth, so reduced
algebras stay reduced in every extension of the field.

## Main results

* `MainEquivalence.exists_smooth_localizationAway`: generic smoothness.
* `MainEquivalence.isReduced_tensorProduct_of_field`: extensions of a field.
* `MainEquivalence.isReduced_tensorProduct_of_injective`: fields that contain a domain.
-/

noncomputable section

universe u

open scoped TensorProduct

namespace MainEquivalence

/-- **Generic smoothness**: over a field of characteristic zero a domain of finite type is smooth
over some localisation at one element. -/
theorem exists_smooth_localizationAway (F B : Type u) [Field F] [CharZero F] [CommRing B]
    [IsDomain B] [Algebra F B] [Algebra.FiniteType F B] :
    ∃ f : B, f ≠ 0 ∧ Algebra.Smooth F (Localization.Away f) := by
  have : Algebra.FinitePresentation F B := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Algebra.IsSmoothAt F (⊥ : Ideal B) := by
    have : IsFractionRing B (Localization.AtPrime (⊥ : Ideal B)) := by
      simpa [Ideal.primeCompl_bot] using
        Localization.isLocalization (M := (⊥ : Ideal B).primeCompl)
    let : Field (Localization.AtPrime (⊥ : Ideal B)) := IsFractionRing.toField B
    have : Algebra.EssFiniteType B (Localization.AtPrime (⊥ : Ideal B)) :=
      .of_isLocalization _ (⊥ : Ideal B).primeCompl
    have : Algebra.EssFiniteType F (Localization.AtPrime (⊥ : Ideal B)) := .comp _ B _
    exact Algebra.FormallySmooth.of_perfectField
  simpa using Algebra.IsSmoothAt.exists_notMem_smooth F (⊥ : Ideal B)

/-- Over a field of characteristic zero a reduced algebra stays reduced in every extension. -/
theorem isReduced_tensorProduct_of_field {F L N : Type u} [Field F] [CharZero F] [Field L]
    [Algebra F L] [CommRing N] [Algebra F N] [IsReduced N] : IsReduced (N ⊗[F] L) := by
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB => ?_
  have : Algebra.FiniteType F B := (Subalgebra.fg_iff_finiteType B).1 hB
  obtain ⟨f, hf, hsm⟩ := exists_smooth_localizationAway F B
  have := SatakeTheory.isReduced_of_smooth N (N ⊗[F] Localization.Away f)
  exact isReduced_of_injective (Algebra.TensorProduct.map (AlgHom.id F N)
    (IsScalarTower.toAlgHom F B (Localization.Away f)))
    (Module.Flat.lTensor_preserves_injective_linearMap
      (IsScalarTower.toAlgHom F B (Localization.Away f)).toLinearMap
      (IsLocalization.injective (M := Submonoid.powers f) _
        (powers_le_nonZeroDivisors_of_noZeroDivisors hf)))

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- **In characteristic zero a reduced algebra over a domain stays reduced over a field containing
the domain.** -/
theorem isReduced_tensorProduct_of_injective {S L N : Type u} [CommRing S] [CharZero S]
    [Field L] [Algebra S L] (hL : Function.Injective (algebraMap S L)) [CommRing N] [Algebra S N]
    [IsReduced N] : IsReduced (L ⊗[S] N) := by
  have : IsDomain S := hL.isDomain
  have : FaithfulSMul S L := (faithfulSMul_iff_algebraMap_injective S L).2 hL
  let _ : Algebra (FractionRing S) L := FractionRing.liftAlgebra S L
  have : IsReduced (FractionRing S ⊗[S] N) := by
    have : IsLocalization (Algebra.algebraMapSubmonoid N (nonZeroDivisors S))
        (FractionRing S ⊗[S] N) :=
      (Algebra.isLocalization_iff_isPushout (nonZeroDivisors S) (FractionRing S)).2 inferInstance
    exact isReduced_localizationPreserves (Algebra.algebraMapSubmonoid N (nonZeroDivisors S))
      (FractionRing S ⊗[S] N) inferInstance
  have : CharZero (FractionRing S) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective S (FractionRing S))
  have := isReduced_tensorProduct_of_field (F := FractionRing S) (L := L)
    (N := FractionRing S ⊗[S] N)
  let e := (Algebra.TensorProduct.comm (FractionRing S) (FractionRing S ⊗[S] N) L).trans
    ((Algebra.TensorProduct.cancelBaseChange S (FractionRing S) L L N).restrictScalars _)
  exact isReduced_of_injective e.symm e.symm.injective

end MainEquivalence
