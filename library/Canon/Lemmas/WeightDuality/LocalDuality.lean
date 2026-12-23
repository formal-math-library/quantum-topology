import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.DualStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Equivariant
import Canon.Lemmas.WeightDuality.RaisedSheaves
import Canon.Lemmas.WeightDuality.SmallVanishing
import Canon.Lemmas.WeightDuality.StalkMaps
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# The dual of a direct image from an open substack

Let `j` be the inclusion of an open substack of the quotient of a smooth space. The dual of `j_* L`
is the extension by zero of the dual of `L`, so it has no stalks outside the open substack.

## Main results

* `WeightDuality.isZero_dualStalk_directImage`
-/

open CategoryTheory DerivedCategory Limits Opposite WebsterWilliamson QuotientStack Weil
  StatementNotions.WebsterWilliamson FurtherNotions.WebsterWilliamson

noncomputable section

namespace WeightDuality

section

variable {ℓ : ℕ} [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
  [FiniteDimensional ℚ_[ℓ] E]

/-- In the ring of integers of a finite extension of the field of `ℓ`-adic numbers, the prime `ℓ` is
a power of a uniformiser, up to a unit. -/
theorem exists_isMaximal_span : ∃ π ∈ nonZeroDivisors (IntegerRing E), (Ideal.span {π}).IsMaximal ∧
    π ∣ (ℓ : IntegerRing E) ∧ ∃ e, (ℓ : IntegerRing E) ∣ π ^ e := by
  have h := not_isUnit_natCast ℓ (IntegerRing E)
  have h₀ : (ℓ : IntegerRing E) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero
  have : IsDiscreteValuationRing (IntegerRing E) :=
    { not_a_field' := fun h' ↦ h₀ (h' ▸ (IsLocalRing.mem_maximalIdeal _).2 h :) }
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (IntegerRing E)
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.associated_pow_irreducible h₀ hπ
  refine ⟨π, mem_nonZeroDivisors_of_ne_zero hπ.ne_zero, ?_, ?_, e, he.dvd⟩
  · exact hπ.maximalIdeal_eq ▸ inferInstance
  · exact (dvd_pow_self π fun h' ↦ h (he.isUnit_iff.2 (by simp [h']))).trans he.symm.dvd

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic]
  [Fact S.HasSmoothSpace] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ}
  [Fact ℓ.Prime] [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E] {U : OpenPart S} {P : GeometricPoint S F}

/-- The dual of the direct image of a sheaf from an open substack has no stalks outside this
substack. -/
theorem isZero_dualStalk_extension (hP : P.point ∉ U.1 F)
    {V : Charts.WeilSheaf S F (IntegerRing E)} (hV : Charts.IsConstructible ℓ V) {s : ℕ}
    (φ : frobeniusPoint^[s] P.toPoint ≅ P.toPoint) (n : ℤ) :
    IsZero ((dualStalk φ n).obj (op ((toSystem S F (IntegerRing E)).mapDerivedPlus.obj
      ((Charts.extension F _ U true).obj ((Plus.singleFunctor _ 0).obj V))))) := by
  obtain ⟨π, hπ, _, hℓ, e, he⟩ := exists_isMaximal_span E
  have (i : ℕ) : Finite ((adicQuotients ℓ (IntegerRing E)).obj (op i)) :=
    finite_quotient_span_pow ℓ (IntegerRing E) i
  have h₁ : Ideal.span {(ℓ : IntegerRing E)} ^ 1 ≤ Ideal.span {π} :=
    (pow_one _).trans_le (Ideal.span_singleton_le_span_singleton.2 hℓ)
  have := finite_quotient_span_pow ℓ (IntegerRing E) 1
  have : Finite (IntegerRing E ⧸ Ideal.span {π}) :=
    .of_surjective _ (Ideal.Quotient.factor_surjective h₁)
  refine isZero_dualStalk_of_locallyOrthogonal (locallyOrthogonal_of_raisedLevels _ fun i j h ↦
    locallyOrthogonal_raisedLevels h (fun n ↦ isCartesian_homology_extension hV U n j)
      fun Q f ↦ ?_) φ n
  exact leftOrthogonal_toSmall_extension hπ hℓ he hV
    (fun h ↦ hP ((point_mem_iff f).1 (prime_mem_openPreimage_iff.1 h))) i j

/-- The dual of a direct image from an open substack has no stalks outside this substack. -/
theorem isZero_dualStalk_directImage {L : Plus (WeilSystem S F (IntegerRing E))}
    (hL : latticeComplex S F E L) (hP : P.point ∉ U.1 F) {s : ℕ}
    (φ : frobeniusPoint^[s] P.toPoint ≅ P.toPoint) (n : ℤ) :
    IsZero ((dualStalk φ n).obj (op ((Weil.restriction F U _ ⋙
      (Weil.restriction F U _).rightAdjoint).rightDerivedFunctorPlus.obj L))) := by
  let G := Weil.restriction F U (IntegerRing E) ⋙ (Weil.restriction F U _).rightAdjoint
  let _ := G.rightDerivedPlusCommShift
  have := G.isTriangulated_rightDerivedFunctorPlus
  let H := G.rightDerivedFunctorPlus ⋙ (dualStalk φ 0).rightOp
  have hH (K : Plus (WeilSystem S F (IntegerRing E))) (m : ℤ) :
      Nonempty ((H.obj (K⟦m⟧)).unop ≅
        (dualStalk φ (-m)).obj (op (G.rightDerivedFunctorPlus.obj K))) := by
    obtain ⟨e⟩ := nonempty_shift_dualStalk_iso (S := S) (F := F) (E := E) φ (neg_add_cancel m)
    exact ⟨(dualStalk φ 0).mapIso ((G.rightDerivedFunctorPlus.commShiftIso m).app K).symm.op ≪≫
      e.app (op (G.rightDerivedFunctorPlus.obj K))⟩
  have : H.homologicalKernel.IsStableUnderRetracts := ⟨fun r h m ↦
    ObjectProperty.prop_of_retract IsZero (r.map (shiftFunctor _ m ⋙ H)) (h m)⟩
  suffices h : latticeComplex S F E ≤ H.homologicalKernel by
    obtain ⟨e⟩ := hH L (-n)
    rw [neg_neg] at e
    exact (h L hL (-n)).unop.of_iso e.symm
  refine (ObjectProperty.triangEnvelope_le_iff _).2 ?_
  rintro K ⟨W, hW, ⟨e⟩⟩ m
  let V := (toSystem S F (IntegerRing E)).objPreimage W
  let i : (toSystem S F (IntegerRing E)).obj V ≅ W :=
    (toSystem S F (IntegerRing E)).objObjPreimageIso W
  have hV : Charts.IsConstructible ℓ V := (Weil.IsConstructible ℓ).prop_of_iso (X := W.obj.a)
    (Y := levelSystem V) ⟨i.inv.hom.f, i.hom.hom.f, congr(($(i.inv_hom_id)).hom.f),
      congr(($(i.hom_inv_id)).hom.f)⟩ hW
  obtain ⟨e₁⟩ := nonempty_extension_toSystem_iso F (IntegerRing E) U true
  obtain ⟨e₂⟩ := nonempty_extension_true_iso F (IntegerRing E) U
  let e₃ : (toSystem S F (IntegerRing E)).mapDerivedPlus.obj ((Plus.singleFunctor _ 0).obj V) ≅ K :=
    (singlePlusIso (toSystem S F (IntegerRing E))).app V ≪≫ (Plus.singleFunctor _ 0).mapIso i ≪≫ e
  let e₄ := e₁.app ((Plus.singleFunctor _ 0).obj V) ≪≫ e₂.app _ ≪≫
    G.rightDerivedFunctorPlus.mapIso e₃
  obtain ⟨e₅⟩ := hH K m
  exact ((isZero_dualStalk_extension hP hV φ (-m)).of_iso
    (e₅ ≪≫ (dualStalk φ (-m)).mapIso e₄.op)).op

end WeightDuality
