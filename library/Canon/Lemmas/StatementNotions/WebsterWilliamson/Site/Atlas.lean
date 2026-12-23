import Canon.StatementNotions.WebsterWilliamson.Charts.Site
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Atlases of quotient stacks

An atlas of a quotient stack is a smooth point of the space of which all points are images. Over a
finite field, it is a chart of every level.

## Main definitions

* `WebsterWilliamson.QuotientStack.IsAtlas`
* `WebsterWilliamson.QuotientStack.IsSmooth.chart`: the charts of a smooth point.

## Main results

* `WebsterWilliamson.QuotientStack.IsAtlas.of_existsUnique`: a universal point is an atlas, if the
  group is smooth.
* `WebsterWilliamson.QuotientStack.exists_pow_card_pow`: points over finite fields are fixed by a
  power of the Frobenius map.
-/

open CategoryTheory TensorProduct

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] {S : QuotientStack k} {A : Type} [CommRing A] [Algebra k A]

/-- A smooth point of the space of a quotient stack is an atlas, if all other points are images of
it. -/
def IsAtlas (x : S.Points A) : Prop :=
  IsSmooth x ∧ ∀ (B : Type) [CommRing B] [Algebra k B] (y : S.Points B),
    ∃ f : A →ₐ[k] B, mapPoint f x = y

/-- A universal point of the space is an atlas, if the group is smooth. -/
theorem IsAtlas.of_existsUnique {x : S.Points A}
    (hx : ∀ (B : Type) [CommRing B] [Algebra k B] (y : S.Points B),
      ∃! f : A →ₐ[k] B, mapPoint f x = y)
    (hS : ∀ (B : Type) [CommRing B] [Algebra k B] (I : Ideal B), I ^ 2 = ⊥ →
      Function.Surjective (mapGroup (S := S) (Ideal.Quotient.mkₐ k I))) : IsAtlas x := by
  refine ⟨fun B _ _ I hI y f g h ↦ ?_, fun B _ _ y ↦ (hx B y).exists⟩
  obtain ⟨g, rfl⟩ := hS B I hI g
  obtain ⟨f', hf', -⟩ := hx B (g⁻¹ • y)
  refine ⟨f', g, (hx _ (mapPoint f x)).unique ?_ rfl, rfl, by rw [hf', smul_inv_smul]⟩
  rw [mapPoint_comp, hf', mapPoint_smul, ← h, map_inv, inv_smul_smul]

variable (F : Type) [Field F] [Algebra k F] [Fintype k] [Algebra.IsAlgebraic k F]

/-- The image of an algebra of finite type in an algebraic extension of a finite field is fixed by a
power of the Frobenius automorphism. -/
theorem exists_pow_card_pow [Algebra.FiniteType k A] {E : Type} [Field E] [Algebra k E]
    [Algebra.IsAlgebraic k E] (e : A →ₐ[k] E) :
    ∃ r ≠ 0, ∀ a, e a ^ Fintype.card k ^ r = e a := by
  have : Algebra.FiniteType k e.range := .of_surjective e.rangeRestrict e.rangeRestrict_surjective
  have : Algebra.IsIntegral k e.range := .of_injective e.range.val Subtype.val_injective
  have : Module.Finite k e.range := Algebra.IsIntegral.finite
  have : Finite e.range := Module.finite_of_finite k
  let := Fintype.ofFinite e.range
  refine ⟨Module.finrank k e.range, Module.finrank_pos.ne', fun a ↦ ?_⟩
  let := (Finite.isField_of_domain e.range).toField
  have h := FiniteField.pow_card (e.rangeRestrict a)
  rw [Module.card_eq_pow_finrank (K := k)] at h
  exact congrArg Subtype.val h

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
theorem formallyEtale_includeRight :
    (Algebra.TensorProduct.includeRight (R := k) (A := F) (B := A)).toRingHom.FormallyEtale := by
  have : Algebra.FormallyEtale k F := Algebra.FormallyEtale.of_isSeparable k F
  exact RingHom.formallyEtale_algebraMap.2 (.of_equiv (Algebra.TensorProduct.commRight k A F))

namespace IsSmooth

variable {x : S.Points A} (hx : IsSmooth x) [Algebra.FiniteType k A]

/-- The charts of a smooth point. -/
def chart (m : ℕ) : Chart S F :=
  .mk (F ⊗[k] A) (QuotientStack.mapPoint Algebra.TensorProduct.includeRight x)
    (hx.mapPoint _ (formallyEtale_includeRight F)) m

end IsSmooth

end WebsterWilliamson.QuotientStack
