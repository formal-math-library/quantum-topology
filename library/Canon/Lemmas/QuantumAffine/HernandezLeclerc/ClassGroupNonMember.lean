/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Membership
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalTensorSimple

/-!
# Classes outside the group of `C_1`

A class is outside the group of `C_ℓ` when a dominant monomial of its q-character has a variable
outside `C_ℓ`.  For quantum affine `𝔰𝔩₂` at `q = 2` the evaluation module with highest monomial
`Y_{q^4}` is outside the group of `C_1`, and that of `Y_1` is inside.

## Main statements

* `QuantumGroup.QuantumAffine.of_notMem_classGroup`.
* `QuantumGroup.QuantumAffine.EvalTensor.of_evalTypeOne_notMem_classGroup`.
* `QuantumGroup.QuantumAffine.EvalTensor.of_evalTypeOne_mem_classGroup`.
-/

noncomputable section

open Polynomial

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- A class with a dominant monomial that has a variable outside `C_ℓ` is outside the span of the
classes of `C_ℓ`, provided no other dominant monomial lies below one in the variables of `C_ℓ`. -/
theorem of_notMem_classGroup (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {ξ : I → ℤ} {ℓ : ℕ}
    (hkey : ∀ m y : I × ℂˣ →₀ ℤ, (∀ x, m x ≠ 0 → x ∈ categoryVariables q ξ ℓ) →
      y ∈ lowerCone C q → (∀ x, 0 ≤ (m + y) x) →
        ∀ x, (m + y) x ≠ 0 → x ∈ categoryVariables q ξ ℓ)
    {V : TypeOneModule C q} {m : I × ℂˣ →₀ ℤ} (hm : (qCharacter C q V).coeff m ≠ 0)
    (hdom : IsDominant m) {x : I × ℂˣ} (hx : m x ≠ 0)
    (hx' : x ∉ categoryVariables q ξ ℓ) :
    RepGroup.of C q V ∉ classGroup C q (IsInCategoryC C q ξ ℓ) := by
  intro hmem
  obtain ⟨φ, hφ, -⟩ := exists_addMonoidHom_qCharacter (C := C) hq
  suffices key : ∀ a ∈ classGroup C q (IsInCategoryC C q ξ ℓ), (φ a).coeff m = 0 by
    exact hm (by rw [← hφ]; exact key _ hmem)
  intro a ha
  induction ha using AddSubgroup.closure_induction with
  | mem a ha =>
    obtain ⟨W, hW, rfl⟩ := ha
    rw [hφ]
    by_contra hne
    exact hx' ((isInCategoryC_iff_dominant hC hq hkey W).1 hW m hne hdom x hx)
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | neg a _ ha => simp [ha]

namespace EvalTensor

/-- For `𝔰𝔩₂` the variables of `C_1` have no other dominant monomial below. -/
theorem slTwo_mem_categoryVariables_of_add_lowerCone {q : ℂˣ} (hq : ¬ IsOfFinOrder q)
    (I₀ : Finset (Fin 1)) (m y : Fin 1 × ℂˣ →₀ ℤ)
    (hm : ∀ x, m x ≠ 0 → x ∈ categoryVariables q (bipartiteHeight I₀) 1)
    (hy : y ∈ lowerCone CartanDatum.slTwo q) (hdom : ∀ x, 0 ≤ (m + y) x) (x : Fin 1 × ℂˣ)
    (hx : (m + y) x ≠ 0) : x ∈ categoryVariables q (bipartiteHeight I₀) 1 :=
  mem_categoryVariables_of_add_lowerCone hq (fun _ => rfl)
    (fun i j h => absurd (Subsingleton.elim i j) h)
    (fun i => by simp only [bipartiteHeight]; split_ifs <;> simp)
    (fun i j h => absurd h (by rw [Subsingleton.elim j i, CartanDatum.slTwo.cartan_diag]; norm_num))
    hm hy hdom hx

/-- The evaluation module with highest monomial `Y_{q^4}` is outside the group of `C_1`. -/
theorem of_evalTypeOne_notMem_classGroup :
    RepGroup.of CartanDatum.slTwo two (evalTypeOne (two ^ 5)) ∉
      classGroup CartanDatum.slTwo two
        (IsInCategoryC CartanDatum.slTwo two (bipartiteHeight (Finset.univ :
            Finset (Fin 1))) 1) := by
  have hq : ¬ IsOfFinOrder two := fun h => qPow_two_not_isOfFinOrder 0 (by rwa [qPow_two])
  have := isSimpleModule_evalTypeOne (two ^ 5)
  obtain ⟨μ, hμ, hcoeff, -⟩ := exists_hasTopMonomial_of_isHighestLWeightVector slTwo_isFiniteType
    hq (evalTypeOne (two ^ 5)) (QuantumAffineExampleModules.eval_isHighestLWeightVector
      CartanDatum.slTwo two (two ^ 5) two_sub_inv 0)
  have hroot : ((μ 0).map fun b : ℂˣ => 1 - Polynomial.C (b : ℂ) * X).prod.eval
      (((two ^ (4 : ℕ))⁻¹ : ℂˣ) : ℂ) = 0 := by
    rw [← hμ 0, if_pos rfl, qPow_two]
    simp [krPolynomial, pow_succ]
    field_simp
    ring
  rw [eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff] at hroot
  obtain ⟨b, hb, hbz⟩ := Multiset.mem_map.1 hroot
  have hb4 : b = two ^ (4 : ℕ) := by
    simp only [Function.comp_apply, eval_sub, eval_one, eval_mul, eval_C, eval_X,
      sub_eq_zero] at hbz
    exact mul_inv_eq_one.1 (Units.ext hbz.symm)
  refine of_notMem_classGroup slTwo_isFiniteType hq
    (slTwo_mem_categoryVariables_of_add_lowerCone hq _) (x := (0, two ^ (4 : ℕ)))
    (m := ∑ i, variablesAt i (μ i)) (by rw [hcoeff]; exact one_ne_zero)
    (fun x => Finset.sum_nonneg (fun j _ => variablesAt_nonneg j (μ j)) x) ?_ ?_
  · rw [sum_variablesAt_apply]
    exact_mod_cast Multiset.count_ne_zero.2 (hb4 ▸ hb)
  · rintro ⟨k, hk, he⟩
    have he' : (two : ℂˣ) ^ ((4 : ℕ) : ℤ) = two ^ (2 * (k : ℤ)) := by
      simpa [bipartiteHeight, zpow_natCast] using he
    have := injective_zpow_iff_not_isOfFinOrder.2 hq he'
    omega

/-- The evaluation module with highest monomial `Y_1` is in the group of `C_1`. -/
theorem of_evalTypeOne_mem_classGroup :
    RepGroup.of CartanDatum.slTwo two (evalTypeOne two) ∈
      classGroup CartanDatum.slTwo two
        (IsInCategoryC CartanDatum.slTwo two (bipartiteHeight (Finset.univ :
            Finset (Fin 1))) 1) := by
  refine AddSubgroup.subset_closure ⟨_, ?_, rfl⟩
  have hsimple := isSimpleModule_evalTypeOne two
  intro N S hS
  have hN : N = ⊥ := (eq_bot_or_eq_top N).resolve_right fun h => by
    subst h
    have : Subsingleton ((evalTypeOne two : Type) ⧸
        (⊤ : Submodule (QuantumAffine CartanDatum.slTwo two) (evalTypeOne two))) :=
      Submodule.Quotient.subsingleton_iff.2 rfl
    exact not_nontrivial_iff_subsingleton.2 (S.subtype_injective.subsingleton)
      (IsSimpleModule.nontrivial (QuantumAffine CartanDatum.slTwo two) S)
  subst hN
  have := IsSimpleModule.congr (Submodule.quotEquivOfEqBot
    (⊥ : Submodule (QuantumAffine CartanDatum.slTwo two) (evalTypeOne two)) rfl)
  have hS' : S = ⊤ := (eq_bot_or_eq_top S).resolve_left fun h => by
    subst h
    exact not_nontrivial_iff_subsingleton.2 inferInstance
      (IsSimpleModule.nontrivial (QuantumAffine CartanDatum.slTwo two) (⊥ : Submodule
        (QuantumAffine CartanDatum.slTwo two) ((evalTypeOne two : Type) ⧸ (⊥ : Submodule
          (QuantumAffine CartanDatum.slTwo two) (evalTypeOne two)))))
  subst hS'
  have := (evalTypeOne two).isScalarTower
  refine ⟨_, _, QuantumAffineExampleModules.isHighestLWeightVector_map (V := evalTypeOne two)
    (Submodule.topEquiv.trans (Submodule.quotEquivOfEqBot _ rfl)).symm
    (QuantumAffineExampleModules.eval_isHighestLWeightVector CartanDatum.slTwo two two
      two_sub_inv 0), fun i z hz => ⟨0, Nat.zero_le _, ?_⟩⟩
  rw [Subsingleton.elim i 0, if_pos rfl, qPow_two] at hz
  simp [krPolynomial, sub_eq_zero] at hz
  obtain rfl : i = 0 := Subsingleton.elim i 0
  simp [bipartiteHeight, ← hz]

end EvalTensor

end QuantumGroup.QuantumAffine

end
