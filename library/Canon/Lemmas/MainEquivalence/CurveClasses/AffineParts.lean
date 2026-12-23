import Canon.Lemmas.ClassicalLanglands.CurveBridge.Places
import Canon.Lemmas.MainEquivalence.CurveClasses.CurveOperators
import Canon.Lemmas.RingTheory.DimensionOfTangent
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# Affine open parts of a curve

The functions on a non-empty affine open part of a smooth projective curve are a smooth domain of
dimension one.  So the functions on each affine open part have projective dimension at most one over
the differential operators.

## Main results

* `SatakeTheory.MainEquivalence.isDomain_and_ringKrullDim_eq_one`: a domain of dimension one.
* `SatakeTheory.MainEquivalence.hasProjectiveDimensionLT_of_isOpenImmersion`: the dimension.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry Opposite

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {S : CommAlgCat.{u} k}
  (s : (algSpec (.of k)).obj (op S) ⟶ X) [IsOpenImmersion s.left]

include s

/-- Affine open parts are smooth of dimension one. -/
theorem smoothOfRelativeDimension_one_of_isOpenImmersion :
    SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap k S))) := by
  change SmoothOfRelativeDimension 1 ((algSpec (.of k)).obj (op S)).hom
  rw [← Over.w s]
  exact zero_add 1 ▸ smoothOfRelativeDimension_comp 0 1 s.left X.hom

/-- The functions on affine open parts are smooth algebras. -/
theorem algebra_smooth_of_isOpenImmersion : Algebra.Smooth k S := by
  have := smoothOfRelativeDimension_one_of_isOpenImmersion s
  exact RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1
    (SmoothOfRelativeDimension.smooth 1 (Spec.map (CommRingCat.ofHom (algebraMap k S)))))

variable [IsAlgClosed k]

/-- The functions on a non-empty affine open part are a domain of dimension one. -/
theorem isDomain_and_ringKrullDim_eq_one [Nontrivial S] : IsDomain S ∧ ringKrullDim S = 1 := by
  have := ClassicalLanglands.CurveBridge.isIntegral X.hom
  have : Nonempty ((algSpec (.of k)).obj (op S)).left :=
    inferInstanceAs (Nonempty (PrimeSpectrum S))
  have h := isIntegral_of_isOpenImmersion s.left
  have hS : IsDomain S := (affine_isIntegral_iff (CommRingCat.of S)).1 h
  obtain ⟨t, ht, H⟩ := (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).1
    (smoothOfRelativeDimension_one_of_isOpenImmersion s)
  obtain ⟨g, hg, hg'⟩ : ∃ g ∈ t, g ≠ 0 := by
    by_contra! h
    exact bot_ne_top ((Ideal.span_eq_bot.2 h).symm.trans ht)
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 k (Localization.Away g) := by
    refine (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).1 ?_
    rw [IsScalarTower.algebraMap_eq k S]
    exact H g hg
  have := algebra_smooth_of_isOpenImmersion s
  have : Nontrivial (Localization.Away g) := (IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hg')).toNontrivial
  refine ⟨hS, (LanglandsTheory.ringKrullDim_away (k := k) S hg').symm.trans ?_⟩
  exact_mod_cast Algebra.ringKrullDim_eq_of_isStandardSmoothOfRelativeDimension k 1

/-- **The functions on affine open parts** have projective dimension one over the operators. -/
theorem hasProjectiveDimensionLT_of_isOpenImmersion [CharZero k] : HasProjectiveDimensionLT
    (ModuleCat.of (differentialOperators k S) (transferOperators k k S)) 2 := by
  cases subsingleton_or_nontrivial S with
  | inl _ =>
    have : Subsingleton (transferOperators k k S) :=
      ⟨fun P Q => Subtype.ext (LinearMap.ext fun a => Subsingleton.elim _ _)⟩
    have := (ModuleCat.isZero_of_subsingleton (ModuleCat.of (differentialOperators k S)
      (transferOperators k k S))).hasProjectiveDimensionLT_zero
    exact hasProjectiveDimensionLT_of_ge _ 0 2 zero_le_two
  | inr _ =>
    have := algebra_smooth_of_isOpenImmersion s
    obtain ⟨_, h⟩ := isDomain_and_ringKrullDim_eq_one s
    exact hasProjectiveDimensionLT_of_ringKrullDim_eq_one h

end SatakeTheory.MainEquivalence

end
