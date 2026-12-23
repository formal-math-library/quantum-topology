import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.Categorification
import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.Cyclic
import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Adjoint
import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Iso
import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.K0Category
import Canon.Other.Proofs.DiagramAlgebra.QuiverHeckeCategory
import Canon.Other.Proofs.DiagramAlgebra.TwoKacMoody.DividedPower
import Canon.Other.Proofs.QuantumGroup.IdempotentedEnveloping
import Canon.Other.Proofs.QuantumGroup.NegativeHalf
import Canon.Other.Proofs.QuantumGroup.PositiveEnveloping
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.Iso
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.Classical
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.ColourStraightening
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.DividedFamily
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.GradedPositive
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.OffDiagonal
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.Positive
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.Quantum
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.Straightening
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.StrandPowerClasses
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Injective
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# 2-Kac–Moody algebras: proofs

Rouquier's decategorification of quiver Hecke categories and 2-Kac–Moody algebras, and Brundan's
isomorphism theorem.
-/

noncomputable section

namespace Canon

open CategoryTheory CategorifiedQuantumGroup

universe u v w

variable {I : Type u} {X : Type v} [AddCommGroup X]

/-- Rouquier's decategorification of quiver Hecke categories and 2-Kac–Moody algebras.

Route: each functor comes from a presentation of its source and the same relations among classes.
Over `ℤ` the positive half is presented by divided powers with their products and higher Serre
relations (`DividedPresentation.injective_toEnveloping`, from the surjectivity of matrix
coefficients onto Bott–Samelson sections in every prime characteristic,
`DividedPresentation.bottSamelson_le_span`), and these relations hold for the classes in `B`
(`isDividedFamily_quiverHeckeDividedClass`, from split complexes,
`higherSerre_quiverHeckeDividedClass_eq_zero`), so `exists_quiverHecke_dividedPower_ringHom`.
With the grading, every relation of `_A f` holds among projectives over the KLR algebras of any
parameters, as these specialise universal ones over a domain with stably free projective modules
(`KLR.wordsToK0_eq_zero`), hence among the classes in the graded category
(`exists_gradedQuiverHecke_dividedPower_algHom`). The maps of `B` to upward and downward strands
carry both to `A` (`k0Map_upwardMap_quiverHeckeDividedPower`,
`k0Map_downwardMap_gradedQuiverHeckeDividedPower`). An `E` passes an `F` of the same colour as in
the graded algebra of `sl₂` over the integers (`TwoKacMoody.mul_of_dividedPower_pos_neg_eq_sum`),
mapped into that colour by `TwoKacMoody.colourMap`, and of another colour by the invertible
crossing (`TwoKacMoody.mul_of_dividedSummand_pos_neg_comm`). The universal properties of the
idempotented forms then give the functors (`exists_twoKacMoody_functor`,
`exists_functor_of_respects`). Departures: the graded relations of `_A f` are obtained by change
of coefficients rather than from graded split complexes. -/
theorem exists_decategorificationFunctor_proved [Module.Free ℤ X] [Module.Finite ℤ X]
    (k : Type w) [CommRing k] :
    (∀ (C : GeneralizedCartanMatrix I) (P : TwoKacMoodyParameters C k),
      ∃ φ : PositiveEnvelopingAlgebra.integralForm C →+*
          TwoPresentation.MonoidalK0Ring (quiverHeckeCategory P),
        ∀ (i : I) (r : ℕ), 1 ≤ r → ∀ h,
          φ ⟨PositiveEnvelopingAlgebra.dividedPower i r, h⟩ =
            TwoPresentation.K0.of (quiverHeckeDividedPower P i r)) ∧
    (∀ (C : GeneralizedCartanMatrix I) (R : GeneralizedRootDatum C X)
        (P : TwoKacMoodyParameters C k),
      ∃ F : IntegralIdempotentedEnvelopingAlgebra R ⥤
          TwoPresentation.K0Category (twoKacMoody R P),
        (∀ lam : X, (F.obj lam : X) = lam) ∧ F.Additive ∧
        ∀ (lam mu : X) (s : SignedIndex I) (r : ℕ) (_ : 1 ≤ r)
            (h : lam + R.seqWeight (List.replicate r s) = mu),
          HEq (F.map (X := lam) (Y := mu) (R.envelopingDividedPower s r h))
            (TwoPresentation.K0.of (twoKacMoodyDividedPower R P s r h))) ∧
    (∀ (D : CartanDatum I) (P : KLRParameters D k),
      ∃ φ : NegativeHalf.integralForm D →ₐ[LaurentPolynomial ℤ]
          TwoPresentation.MonoidalK0Ring (gradedQuiverHeckeCategory P),
        ∀ (i : I) (r : ℕ), 1 ≤ r → ∀ h,
          φ ⟨NegativeHalf.dividedPower i r, h⟩ =
            TwoPresentation.K0.of (gradedQuiverHeckeDividedPower P i r)) ∧
    ∀ (D : CartanDatum I) (R : RootDatum D X) (P : KLRParameters D k),
      ∃ (F : IntegralIdempotentedQuantumGroup R ⥤
          TwoPresentation.K0Category (gradedTwoKacMoody R P)) (_ : F.Additive),
        (∀ lam : X, (F.obj lam : X) = lam) ∧ F.Linear integralLaurent ∧
        ∀ (lam mu : X) (s : SignedIndex I) (r : ℕ) (_ : 1 ≤ r)
            (h : lam + R.seqWeight (List.replicate r s) = mu),
          HEq (F.map (X := lam) (Y := mu) (R.integralDividedPower s r h))
            (TwoPresentation.K0.of (gradedTwoKacMoodyDividedPower R P s r h)) :=
  ⟨fun _ P => exists_quiverHecke_dividedPower_ringHom P (isDividedFamily_quiverHeckeDividedClass P),
    fun C R P => exists_twoKacMoody_functor R P (DividedPresentation.injective_toEnveloping C)
      (isDividedFamily_quiverHeckeDividedClass P)
      (fun _ _ i r h => k0Map_upwardMap_quiverHeckeDividedPower i r R P h)
      (fun _ _ i r h => k0Map_downwardMap_quiverHeckeDividedPower i r R P h)
      (twoKacMoodyDividedFamily_straighten R P (twoKacMoodyDividedFamily_straighten_self R P)
        fun lam mu _ _ a b hij h =>
          twoKacMoodyDividedFamily_value_pos_neg_comm R P hij lam mu a b h),
    fun _ P => exists_gradedQuiverHecke_dividedPower_algHom P,
    fun _ R P => exists_functor_of_respects (gradedTwoKacMoodyFamily_respects R P
      (fun i r _ _ h => k0Map_upwardMap_gradedQuiverHeckeDividedPower i r R P h)
      (fun i r _ _ h => k0Map_downwardMap_gradedQuiverHeckeDividedPower i r R P h)
      (gradedTwoKacMoodyFamily_straighten R P (gradedTwoKacMoodyFamily_straighten_self R P)
        fun lam mu _ _ a b hij h =>
          gradedTwoKacMoodyFamily_value_pos_neg_comm R P hij lam mu a b h))⟩

/-- Brundan's isomorphism between Rouquier's graded 2-Kac–Moody algebra and `U(g)`.

Route: following Brundan, `A` receives a second cup and cap from the entries of the inverse
comparisons (`TwoKacMoody.Brundan.cupInv_eq_sum`, `TwoKacMoody.Brundan.capInv_eq_sum`,
`TwoKacMoody.Brundan.cupL_mul_sigma`, `TwoKacMoody.Brundan.sigma_mul_capL`). In turn one proves:
a dot slides over them (`TwoKacMoody.Brundan.cupL_mul_xA`), the pitchforks
(`TwoKacMoody.Brundan.cupL_mul_cross_mul_sigma`, `TwoKacMoody.Brundan.sigma_mul_cross_mul_capL`,
`TwoKacMoody.Brundan.cupL_mul_cross_mul_sigma_of_ne`), the second adjunction
(`TwoKacMoody.Brundan.cupL_mul_capL_pos`, `TwoKacMoody.Brundan.cupL_mul_capL_neg`,
`TwoKacMoody.Brundan.isAdjointPair_neg_pos`), the leftward crossings
(`TwoKacMoody.Brundan.cupL_mul_cross_mul_capL`,
`TwoKacMoody.Brundan.cupL_mul_cross_mul_capL_self`) and cyclicity of the crossing
(`TwoKacMoody.Brundan.cupL_mul_cross_mul_capL_eq_tauD`); so the relations of `U(g)` hold in `A`
(`TwoKacMoody.Brundan.respects_fromCyclic`). Conversely the decompositions of opposite strands in
`U(g)` invert the comparisons (`TwoKacMoody.Brundan.respects_toCyclic`), and the two maps are
inverse on generators (`TwoKacMoody.Brundan.isoOfRespects`). The symmetry reversing all strands is
`TwoKacMoody.Brundan.omega_relations`. Departures: the fake bubbles are those that the definition
of `U(g)` takes from the inversion of the circles, so in `A` the infinite Grassmannian relation is
read off there; bubble slides are not used. -/
theorem exists_iso_categorifiedQuantumGroup_proved [Module.Free ℤ X] [Module.Finite ℤ X]
    {D : CartanDatum I} (R : RootDatum D X)
    {k : Type w} [Field k] (P : KLRParameters D k) (C : BubbleParameters R P) :
    (∃ Φ : TwoPresentation.Iso (gradedTwoKacMoody R P) (cyclicPresentation C),
      (∀ lam i, Φ.hom lam _ _ _ ((gradedTwoKacMoody R P).generatorHom lam (.dot i)) =
        (cyclicPresentation C).generatorHom lam (.dot (.pos i))) ∧
      (∀ lam i j, Φ.hom lam _ _ _ ((gradedTwoKacMoody R P).generatorHom lam (.cross i j)) =
        (cyclicPresentation C).generatorHom lam (.crossUp i j)) ∧
      (∀ lam i, HEq (Φ.hom lam _ _ _ ((gradedTwoKacMoody R P).generatorHom lam (.unit i)))
        ((cyclicPresentation C).generatorHom lam (.cup (.neg i)))) ∧
      ∀ lam i, HEq (Φ.hom lam _ _ _ ((gradedTwoKacMoody R P).generatorHom lam (.counit i)))
        ((cyclicPresentation C).generatorHom lam (.cap (.pos i)))) ∧
    ∀ (i : I) (lam : X), (gradedTwoKacMoody R P).IsAdjointPair lam (lam + R.root i)
      [.neg i] [.pos i] :=
  TwoKacMoody.Brundan.exists_iso_cyclicPresentation C

end Canon
