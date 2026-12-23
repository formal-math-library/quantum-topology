/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Verlinde.AlcoveComplex.Antisymmetrization
import Canon.Lemmas.Verlinde.AlcoveComplex.Ring

/-!
# Antisymmetrisation modulo the translations of the affine Weyl group

A translation of the weights at the shifted level is a weight on which all characters of that
level are one, such as the image of a coroot under the basic form times the level.  An element of
the group of the weights whose antisymmetrisation is a combination of differences `e^(x+t) - e^x`
for such translations `t` is a relation of the complex of the alcove.  So antisymmetrisation
followed by the quotient by the translations embeds the cokernel of the complex of the alcove.

## Main definitions

* `Verlinde.AlcoveComplex.translationRelations`: the differences `e^(x+t) - e^x`.

## Main results

* `Verlinde.AlcoveComplex.productCharacter_single_eq_one`: the translations of the coroots.
* `Verlinde.AlcoveComplex.mem_relations_of_antisymmetrization_mem`: the embedding.
-/

noncomputable section

namespace Verlinde.AlcoveComplex

open QuantumGroup QuantumGroup.CartanDatum

/-- The span of the differences `e^(x+t) - e^x` for `t` in a set of translations. -/
def translationRelations {Λ : Type*} [Add Λ] (T : Set Λ) : Submodule ℤ (Λ →₀ ℤ) :=
  Submodule.span ℤ {f | ∃ x, ∃ t ∈ T, Finsupp.single (x + t) 1 - Finsupp.single x 1 = f}

section OneFactor

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} (hC : C.IsSimple)

include hC

/-- If `u` is `ℓ (θ, θ) / (2 d_i)` times the weight of the simple root `α_i`, then every character
of level `ℓ` is one at `u`. -/
theorem character_eq_one_of_smul_eq {ℓ : ℕ} (hℓ : ℓ ≠ 0) (i : I) {u : I → ℤ}
    (hu : ∀ i', 2 * (C.d i' : ℤ) * u i' = ℓ * C.cartan i i' * C.rootNorm C.highestRoot)
    (y : I → ℤ) : character C ℓ u y = 1 := by
  have hsmul : (2 * (C.d i : ℤ)) • u =
      ((ℓ : ℤ) * C.rootNorm C.highestRoot) • C.toWeight (Pi.single i 1) := by
    funext i'
    refine mul_left_cancel₀ (Int.natCast_ne_zero.2 (C.d_pos i').ne') ?_
    simp only [Pi.smul_apply, smul_eq_mul, toWeight_single, simpleRoot]
    linear_combination (C.d i : ℤ) * hu i' +
      ((ℓ : ℤ) * C.rootNorm C.highestRoot) * C.symm i i'
  have h := congrArg (C.scaledWeightForm · y) hsmul
  simp only [scaledWeightForm_smul_left, scaledWeightForm_toWeight_left, form_single_left] at h
  have h2 : 2 * C.scaledWeightForm u y = C.index * C.rootNorm C.highestRoot * ℓ * y i :=
    mul_left_cancel₀ (Int.natCast_ne_zero.2 (C.d_pos i).ne') (by linear_combination h)
  have hidx : (C.index : ℂ) ≠ 0 := Int.cast_ne_zero.2 (C.index_pos hC.1).ne'
  have hn : (C.rootNorm C.highestRoot : ℂ) ≠ 0 :=
    Int.cast_ne_zero.2 (C.rootNorm_pos_of_mem_roots (highestRoot_mem hC)).ne'
  have hℓ' : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hℓ
  have h2' : (2 * C.scaledWeightForm u y : ℂ) =
      (C.index : ℂ) * (C.rootNorm C.highestRoot : ℂ) * (ℓ : ℂ) * (y i : ℂ) := by
    exact_mod_cast h2
  have he : 2 * (Real.pi : ℂ) * Complex.I * (2 * (C.scaledWeightForm u y : ℂ)) /
      ((C.index : ℂ) * (C.rootNorm C.highestRoot : ℂ) * (ℓ : ℂ)) =
      (y i : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero hidx hn) hℓ')]
    linear_combination (2 * (Real.pi : ℂ) * Complex.I) * h2'
  rw [character, he, Complex.exp_int_mul_two_pi_mul_I]

end OneFactor

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {k : J → ℕ} (hC : ∀ j, (C j).IsSimple)

include hC

/-- The weight that the basic form times the shifted level pairs with a simple coroot is a
translation: all characters of the shifted level are one there. -/
theorem productCharacter_single_eq_one (j : J) (i : I j) {u : I j → ℤ}
    (hu : ∀ i', 2 * ((C j).d i' : ℤ) * u i' =
      shiftedLevel C k j * (C j).cartan i i' * (C j).rootNorm (C j).highestRoot)
    (y : ∀ j, I j → ℤ) :
    productCharacter C k y (Multiplicative.ofAdd (Pi.single j u)) = 1 := by
  simp only [productCharacter, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [Fintype.prod_eq_single j fun j' hj' => by rw [Pi.single_eq_of_ne hj', character_zero],
    Pi.single_eq_same]
  exact character_eq_one_of_smul_eq (hC j) (shiftedLevel_pos j).ne' i hu _

/-- The value at a character of the antisymmetrisation of a weight is the product of the
alternants. -/
theorem linearCombination_antisymmetrization (x y : ∀ j, I j → ℤ) :
    Finsupp.linearCombination ℤ (fun z => productCharacter C k y (Multiplicative.ofAdd z))
        (antisymmetrization C (Finsupp.single x 1)) = productAlternant C k x y := by
  classical
  have : ∀ j, Finite (C j).weylGroup := fun j => (hC j).1.finite_weylGroup
  have : ∀ j, Fintype (C j).weylGroup := fun j => Fintype.ofFinite _
  rw [antisymmetrization_single, map_sum, productAlternant]
  simp only [alternant, finsum_eq_sum_of_fintype, Fintype.prod_sum, Finsupp.linearCombination_single]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [zsmul_eq_mul, Finset.prod_mul_distrib, weylSign, Int.cast_prod]
  rfl

/-- **An element whose antisymmetrisation vanishes modulo translations is a relation.** -/
theorem mem_relations_of_antisymmetrization_mem {T : Set (∀ j, I j → ℤ)}
    (hT : ∀ t ∈ T, ∀ y, productCharacter C k y (Multiplicative.ofAdd t) = 1)
    {g : (∀ j, I j → ℤ) →₀ ℤ} (hg : antisymmetrization C g ∈ translationRelations T) :
    g ∈ relations (invariants C (shiftedLevelInt C k)) := by
  rw [← ker_valueMap hC, LinearMap.mem_ker]
  funext σ
  set y : ∀ j, I j → ℤ := fun j => (σ j).1 + (C j).rho
  let L := Finsupp.linearCombination ℤ fun z => productCharacter C k y (Multiplicative.ofAdd z)
  have hL : translationRelations T ≤ LinearMap.ker L := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, t, ht, rfl⟩
    simp [L, ofAdd_add, hT t ht]
  have h0 : L (antisymmetrization C g) = 0 := hL hg
  have hcomp : ∀ f : (∀ j, I j → ℤ) →₀ ℤ, valueMap C k f σ =
      L (antisymmetrization C f) / productAlternant C k (productRho C) y := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, Pi.add_apply, ha, hb, map_add, map_add, add_div]
    | single x r =>
      rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, Pi.smul_apply, valueMap,
        Finsupp.linearCombination_single, one_smul, linearCombination_antisymmetrization hC,
        smul_div_assoc]
  rw [hcomp, h0, zero_div, Pi.zero_apply]

end Verlinde.AlcoveComplex
