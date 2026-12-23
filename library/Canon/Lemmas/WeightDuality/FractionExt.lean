import Canon.Lemmas.WeightDuality.ConstantTorsion
import Canon.Lemmas.WeightDuality.DualConstructible
import Canon.Lemmas.WeightDuality.LocalDuality

/-!
# Extensions of torsion sheaves by the sheaf `E / O`

Let `O` be the ring of integers of a finite extension `E` of the field of `ℓ`-adic numbers, and `V`
a constructible sheaf of `O`-modules on a smooth quotient stack that a power of `ℓ` kills. The
sheaves `Ext^j(V, E / O)` are constructible, and zero for large `j`.

## Main result

* `WeightDuality.constructibleSheaf_extSheaf_fractionSheaf`
-/

open CategoryTheory DerivedCategory Limits Opposite WebsterWilliamson QuotientStack
open Supplements.WebsterWilliamson

noncomputable section

namespace WeightDuality

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic]
  [Fact S.HasSmoothSpace] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ}
  [Fact ℓ.Prime] [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E]

/-- The sheaves `Ext^j(V, E / O)` of a constructible sheaf `V` that a power of `ℓ` kills are
constructible, and zero for large `j`. -/
theorem constructibleSheaf_extSheaf_fractionSheaf
    [HasDerivedCategory.{1} (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} (IntegerRing E)))]
    {V : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} (IntegerRing E))}
    (hV : constructibleSheaf S F _ V) {e : ℕ} (he : ℓ ^ e • 𝟙 V = 0) :
    (∀ j : ℤ, constructibleSheaf S F _ (((extSheaf _ _ j).obj
        (op ((Plus.singleFunctor _ 0).obj V))).obj ((Plus.singleFunctor _ 0).obj
          ((WeilModule.forget S F _).obj (Adic.fractionSheaf S F E))))) ∧
      ∃ b : ℤ, ∀ j, b ≤ j → IsZero (((extSheaf _ _ j).obj
        (op ((Plus.singleFunctor _ 0).obj V))).obj ((Plus.singleFunctor _ 0).obj
          ((WeilModule.forget S F _).obj (Adic.fractionSheaf S F E)))) := by
  obtain ⟨π, hπ, hm, hℓ, m, c, hc⟩ := exists_isMaximal_span E
  have h₁ : Ideal.span {(ℓ : IntegerRing E)} ^ 1 ≤ Ideal.span {π} :=
    (pow_one _).trans_le (Ideal.span_singleton_le_span_singleton.2 hℓ)
  have := finite_quotient_span_pow ℓ (IntegerRing E) 1
  have : Finite (IntegerRing E ⧸ Ideal.span {π}) :=
    .of_surjective _ (Ideal.Quotient.factor_surjective h₁)
  let _ : Field (IntegerRing E ⧸ Ideal.span {π}) := Ideal.Quotient.field _
  have : CharP (IntegerRing E ⧸ Ideal.span {π}) ℓ :=
    (CharP.charP_iff_prime_eq_zero Fact.out).2 ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 hℓ)
  let _ : Algebra (ZMod ℓ) (IntegerRing E ⧸ Ideal.span {π}) := ZMod.algebra _ ℓ
  let _ : HasDerivedCategory.{1} (Sheaf (lisseEtaleTopology S F)
    (ModuleCat.{0} (IntegerRing E ⧸ Ideal.span {π}))) := .standard _
  have hℓ' : (ℓ : F) ≠ 0 := by
    rw [← map_natCast (algebraMap k F)]
    exact (map_ne_zero _).2 (NeZero.ne _)
  have h : (ℓ : IntegerRing E) ^ e • 𝟙 V = ℓ ^ e • 𝟙 V := by
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  refine constructibleSheaf_extSheaf_fractionQuotient (nonZeroDivisors.ne_zero hπ)
    (fun M hM ↦ constructibleSheaf_extSheaf_constantSheaf hℓ' hM) hV (e := m * e) ?_
  rw [pow_mul, hc, mul_pow, mul_comm, mul_smul, h, he, smul_zero]

end WeightDuality
