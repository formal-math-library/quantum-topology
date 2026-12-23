import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.HandlebodyMeridian
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.HandlebodySkein
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.ModelBraid
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Assembly
import Canon.Other.Proofs.Lemmas.Skein.LocalizedClassicalFibre
import Canon.Other.Proofs.Lemmas.Skein.Localized.Transport
import Canon.Other.Proofs.Lemmas.Skein.MeridianAction
import Canon.Other.Proofs.Lemmas.Skein.PretzelTwoThree.DiscRelations

/-!
# The localised skein modules of the `(-2, 3, 2n + 1)` pretzel knots, `n ≥ 3`

The skein algebra of the twice-punctured disc spans the localised skein module of the model knot
through the handlebody inside it, the loop round the right puncture acting as the value of the
meridian, and the two relations of the bottom of the knot have the classical values of the two
trace equations. So the module is finitely generated.

## Main definitions

* `Canon.PretzelTwoThree.handlebodyClass`

## Main results

* `Canon.PretzelTwoThree.handlebodyClass_loopRight_mul`
* `Canon.PretzelTwoThree.exists_bottomRelation`
* `Canon.PretzelTwoThree.localizedSkeinModule_modelKnot_finite`
* `Canon.Knot.IsPretzel.finite_localizedSkeinModule`
-/

noncomputable section

open Canon.Skein Canon.Skein.TwicePuncturedDisc
open LaurentPolynomial
open scoped Manifold ContDiff TensorProduct

-- Needed to find the module structures over a localisation.
set_option maxSynthPendingDepth 3

namespace Canon.PretzelTwoThree

open KnotPolynomial (tUnit)

/-- The class in the localised skein module of the model knot of a skein of the disc, placed in
the handlebody. -/
def handlebodyClass (n : ℤ) :
    SkeinAlgebra TwicePuncturedDisc.orientation ℂ[T;T⁻¹] tUnit
      →ₛₗ[algebraMap ℂ[T;T⁻¹] LocalizedMeridianRing] (modelKnot n).LocalizedSkeinModule where
  toFun F := (modelKnot n).toLocalized (SkeinModule.map ℂ[T;T⁻¹] tUnit
    (contMDiff_handlebodyEmbedding n) (injective_handlebodyEmbedding n)
    (isOrientationPreserving_handlebodyEmbedding n) F)
  map_add' F G := (congrArg (modelKnot n).toLocalized (map_add _ F G)).trans (map_add _ _ _)
  map_smul' r F :=
    (congrArg (modelKnot n).toLocalized (map_smul _ r F)).trans (Knot.toLocalized_smul _ _)

theorem handlebodyClass_mk (n : ℤ)
    (L : FramedLink discModel (twicePuncturedDisc × openUnitInterval)) :
    handlebodyClass n (SkeinAlgebra.mk _ _ _ L) =
      (modelKnot n).localizedClass (L.map (contMDiff_handlebodyEmbedding n)
        (injective_handlebodyEmbedding n)
        (isOrientationPreserving_handlebodyEmbedding n).injective_mfderiv) :=
  (congrArg (modelKnot n).toLocalized (SkeinModule.map_mk _ _ _ L)).trans (Knot.toLocalized_mk _ _)

/-- The loop round the right puncture, stacked on a skein, multiplies its class by the value of
the meridian. -/
theorem handlebodyClass_loopRight_mul (n : ℤ)
    (F : SkeinAlgebra TwicePuncturedDisc.orientation ℂ[T;T⁻¹] tUnit) :
    handlebodyClass n (SkeinAlgebra.mk _ _ _ loopRight.flatLift * F) =
      meridianValue • handlebodyClass n F := by
  induction F using SkeinAlgebra.induction_on with
  | h0 => rw [mul_zero, map_zero, smul_zero]
  | hadd F G hF hG => rw [mul_add, map_add, map_add, hF, hG, smul_add]
  | hmk r L =>
    obtain ⟨L', U, hL', hLU, hU⟩ := exists_isMeridianExtension_map_loopRight n L
    have hclass : ∀ {P Q : FramedLink (𝓡 3) (modelKnot n).sphereComplement}, P.IsIsotopic Q →
        (modelKnot n).localizedClass P = (modelKnot n).localizedClass Q := fun h =>
      congrArg (modelKnot n).toLocalized (SkeinModule.mk_eq_mk_of_isIsotopic h)
    rw [mul_smul_comm, map_smulₛₗ, map_smulₛₗ, SkeinAlgebra.mk_mul_mk, handlebodyClass_mk,
      handlebodyClass_mk, ← hclass hU, ← hclass hL', Knot.localizedClass_meridianExtension _ hLU,
      smul_comm]

theorem evalNegOne_tUnit : evalNegOne tUnit = -1 := by simp

theorem evalNegOne_inv_tUnit : evalNegOne ↑tUnit⁻¹ = -1 := by
  have h := congrArg evalNegOne tUnit.mul_inv
  rw [map_mul, map_one, evalNegOne_tUnit, neg_one_mul, neg_eq_iff_eq_neg] at h
  exact h

/-- Skeins that differ by a power of `-A³` have classes that differ by a scalar with value `1` at
`t = -1`. -/
theorem exists_toLocalized_eq_of_isFramingMultiple {n : ℤ}
    {x y : SkeinModule (modelKnot n).complementOrientation ℂ[T;T⁻¹] tUnit}
    (h : Skein.IsFramingMultiple (modelKnot n).complementOrientation ℂ[T;T⁻¹] tUnit x y) :
    ∃ c : ℂ[T;T⁻¹], evalNegOne c = 1 ∧ (modelKnot n).toLocalized x =
      algebraMap ℂ[T;T⁻¹] LocalizedMeridianRing c • (modelKnot n).toLocalized y := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨_, ?_, Knot.toLocalized_smul _ _⟩
  have h1 : Units.map evalNegOne.toMonoidHom (-(tUnit ^ 3)) = 1 := Units.ext (by
    show evalNegOne (↑(-(tUnit ^ 3))) = 1
    rw [Units.val_neg, Units.val_pow_eq_pow_val, map_neg, map_pow, evalNegOne_tUnit]
    norm_num)
  show ((Units.map evalNegOne.toMonoidHom ((-(tUnit ^ 3)) ^ k) : ℂˣ) : ℂ) = 1
  rw [map_zpow, h1, one_zpow, Units.val_one]

private theorem smul_smul_smul_smul_add {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] (a b c d d' m g g' : R) (P Q : M) :
    a • b • c • (d • g' • Q + d' • m • g • P) =
      m • (a * b * c * (d' * g)) • P + (a * b * c * (d * g')) • Q := by
  module

/-- The relation of the bottom in classes of skeins of the disc: the graph of class two is, beside
an inner link, a power of `-A³` times the curled graph, and this resolves into a meridian beside
one graph and into another graph. -/
theorem exists_bottomRelation {n : ℤ}
    {F G G' : SkeinAlgebra TwicePuncturedDisc.orientation ℂ[T;T⁻¹] tUnit}
    {x₂ x₁ y : SkeinModule (modelKnot n).complementOrientation ℂ[T;T⁻¹] tUnit}
    {L U : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (hF : Skein.IsFramingMultiple (modelKnot n).complementOrientation ℂ[T;T⁻¹] tUnit x₂
      (SkeinModule.map ℂ[T;T⁻¹] tUnit (contMDiff_handlebodyEmbedding n)
        (injective_handlebodyEmbedding n) (isOrientationPreserving_handlebodyEmbedding n) F))
    (hG : Skein.IsFramingMultiple (modelKnot n).complementOrientation ℂ[T;T⁻¹] tUnit
      (SkeinModule.mk _ _ _ L)
      (SkeinModule.map ℂ[T;T⁻¹] tUnit (contMDiff_handlebodyEmbedding n)
        (injective_handlebodyEmbedding n) (isOrientationPreserving_handlebodyEmbedding n) G))
    (hG' : Skein.IsFramingMultiple (modelKnot n).complementOrientation ℂ[T;T⁻¹] tUnit y
      (SkeinModule.map ℂ[T;T⁻¹] tUnit (contMDiff_handlebodyEmbedding n)
        (injective_handlebodyEmbedding n) (isOrientationPreserving_handlebodyEmbedding n) G'))
    (hU : (modelKnot n).IsMeridianExtension L U)
    (h₂ : Skein.IsFramingMultiple (modelKnot n).complementOrientation ℂ[T;T⁻¹] tUnit
      x₂ x₁)
    (h₁ : Skein.IsFramingMultiple (modelKnot n).complementOrientation ℂ[T;T⁻¹] tUnit x₁
      ((tUnit : ℂ[T;T⁻¹]) • y +
        (↑tUnit⁻¹ : ℂ[T;T⁻¹]) • SkeinModule.mk _ _ _ U)) :
    ∃ u v : ℂ[T;T⁻¹], evalNegOne u = -1 ∧ evalNegOne v = -1 ∧
      handlebodyClass n F = meridianValue • handlebodyClass n (u • G) +
        handlebodyClass n (v • G') := by
  obtain ⟨cF, hcF, eF⟩ := exists_toLocalized_eq_of_isFramingMultiple hF.symm
  obtain ⟨cG, hcG, eG⟩ := exists_toLocalized_eq_of_isFramingMultiple hG
  obtain ⟨cG', hcG', eG'⟩ := exists_toLocalized_eq_of_isFramingMultiple hG'
  obtain ⟨c₂, hc₂, e₂⟩ := exists_toLocalized_eq_of_isFramingMultiple h₂
  obtain ⟨c₁, hc₁, e₁⟩ := exists_toLocalized_eq_of_isFramingMultiple h₁
  refine ⟨cF * c₂ * c₁ * (↑tUnit⁻¹ * cG), cF * c₂ * c₁ * (↑tUnit * cG'),
    by simp [map_mul, hcF, hc₂, hc₁, hcG], by simp [map_mul, hcF, hc₂, hc₁, hcG'], ?_⟩
  rw [Knot.toLocalized_mk] at eG
  rw [map_smulₛₗ, map_smulₛₗ]
  change (modelKnot n).toLocalized _ = _ • _ • (modelKnot n).toLocalized _ +
    _ • (modelKnot n).toLocalized _
  rw [eF, e₂, e₁, map_add, Knot.toLocalized_smul, Knot.toLocalized_smul, Knot.toLocalized_mk,
    Knot.localizedClass_meridianExtension _ hU, eG, eG']
  simp only [map_mul]
  exact smul_smul_smul_smul_add _ _ _ _ _ _ _ _ _ _

/-- In the residue field of `D̄` the coefficients take their values at `t = -1`. -/
theorem residue_comp_algebraMap :
    (IsLocalRing.residue LocalizedMeridianRing).comp
        (algebraMap ℂ[T;T⁻¹] LocalizedMeridianRing) =
      (((IsLocalRing.residue LocalizedMeridianRing).comp
        (algebraMap ℂ[T;T⁻¹] LocalizedMeridianRing)).comp LaurentPolynomial.C).comp evalNegOne := by
  refine RingHom.ext fun p => ?_
  obtain ⟨q, hq⟩ := onePlusT_dvd_of_eval_eq_zero
    (p := p - LaurentPolynomial.C (evalNegOne p)) (by simp)
  have h := congrArg ((IsLocalRing.residue LocalizedMeridianRing).comp
    (algebraMap ℂ[T;T⁻¹] LocalizedMeridianRing)) hq
  rw [map_sub, map_mul] at h
  rw [RingHom.comp_apply _ _ (1 + T 1), (IsLocalRing.residue_eq_zero_iff _).2
    algebraMap_onePlusT_mem_maximalIdeal, zero_mul, sub_eq_zero] at h
  exact h

/-- For `n ≥ 3` the model knot of `(-2, 3, 2n + 1)` has a finitely generated localised skein
module if the two relations of the bottom lie within the arc bounds. -/
theorem localizedSkeinModule_modelKnot_finite {n : ℕ} (hn : 3 ≤ n)
    (hP : ∀ e : MvPolynomial (Fin 3) ℂ[T;T⁻¹] ≃ₐ[ℂ[T;T⁻¹]]
        SkeinAlgebra TwicePuncturedDisc.orientation ℂ[T;T⁻¹] tUnit,
      e (MvPolynomial.X 0) = SkeinAlgebra.mk _ _ _ loopLeft.flatLift →
      e (MvPolynomial.X 1) = SkeinAlgebra.mk _ _ _ loopRight.flatLift →
      e (MvPolynomial.X 2) = SkeinAlgebra.mk _ _ _ loopOuter.flatLift →
      ∀ a b, ∃ F ∈ arcSpan tUnit (a + b + 3) (a + 2), ∃ u, evalNegOne u = 1 ∧
        handlebodyClass n F = meridianValue •
          handlebodyClass n (u • loopMonomial ℂ[T;T⁻¹] tUnit ![a, 0, b]) ∧
        MvPolynomial.map evalNegOne (e.symm F) = MvPolynomial.X 0 ^ a * MvPolynomial.X 2 ^ b *
          (MvPolynomial.X 1 +
            surfacePoly (-MvPolynomial.X 1) (-MvPolynomial.X 0) (-MvPolynomial.X 2)))
    (hQ : ∀ e : MvPolynomial (Fin 3) ℂ[T;T⁻¹] ≃ₐ[ℂ[T;T⁻¹]]
        SkeinAlgebra TwicePuncturedDisc.orientation ℂ[T;T⁻¹] tUnit,
      e (MvPolynomial.X 0) = SkeinAlgebra.mk _ _ _ loopLeft.flatLift →
      e (MvPolynomial.X 1) = SkeinAlgebra.mk _ _ _ loopRight.flatLift →
      e (MvPolynomial.X 2) = SkeinAlgebra.mk _ _ _ loopOuter.flatLift →
      ∀ a b, ∃ F ∈ arcSpan tUnit (a + b + (n - 1)) (a + (n - 3)),
        ∃ G ∈ arcSpan tUnit (a + b + n) (a + (n - 1)),
        ∃ G' ∈ arcSpan tUnit (a + b + n) (a + (n - 2)), ∃ u v,
        evalNegOne u = -1 ∧ evalNegOne v = -1 ∧
        handlebodyClass n F =
          meridianValue • handlebodyClass n (u • G) + handlebodyClass n (v • G') ∧
        MvPolynomial.map evalNegOne (e.symm F) +
            MvPolynomial.X 1 * MvPolynomial.map evalNegOne (e.symm G) +
            MvPolynomial.map evalNegOne (e.symm G') =
          MvPolynomial.X 0 ^ a * MvPolynomial.X 2 ^ b *
            relationPoly (n : ℤ) (-MvPolynomial.X 1) (-MvPolynomial.X 0) (-MvPolynomial.X 2)) :
    Module.Finite LocalizedMeridianRing (modelKnot n).LocalizedSkeinModule := by
  obtain ⟨e, he₀, he₁, he₂⟩ := TwicePuncturedDisc.exists_mvPolynomial_algEquiv ℂ[T;T⁻¹]
    tUnit fun c hc => (isIntervalBundleWithZeroSection_prod _ _).exists_basis (by simp)
      (c := c) hc
  refine finite_of_arc_relations e he₀ he₁ he₂ (handlebodyClass n)
    (IsLocalRing.residue_surjective (R := LocalizedMeridianRing)) evalNegOne _
    residue_comp_algebraMap (handlebodyClass_loopRight_mul n) ?_ hn (hP e he₀ he₁ he₂)
    (hQ e he₀ he₁ he₂)
  rw [eq_top_iff, ← (modelKnot n).span_range_localizedClass, Submodule.span_le]
  rintro _ ⟨L, rfl⟩
  obtain ⟨F, hF⟩ := surjective_map_handlebodyEmbedding n ℂ[T;T⁻¹] tUnit
    (SkeinModule.mk _ _ _ L)
  exact Submodule.subset_span ⟨F, (congrArg (modelKnot n).toLocalized hF).trans
    (Knot.toLocalized_mk _ _)⟩

end Canon.PretzelTwoThree

/-- A `(-2, 3, 2n + 1)` pretzel knot has a finitely generated localised skein module if the model
knot has one. -/
theorem Canon.Knot.IsPretzel.finite_localizedSkeinModule {n : ℤ} {K : Knot}
    (h : K.IsPretzel [-2, 3, 2 * n + 1])
    [Module.Finite LocalizedMeridianRing
      (Canon.PretzelTwoThree.modelKnot n).LocalizedSkeinModule] :
    Module.Finite LocalizedMeridianRing K.LocalizedSkeinModule :=
  Knot.localizedSkeinModule_finite_of_isIsotopicUnoriented h.isIsotopicUnoriented_modelKnot.symm

end
