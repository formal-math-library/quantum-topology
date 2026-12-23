/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumAffine.LoopExistence.TensorExists
import Canon.Lemmas.QuantumAffine.QCharacterInjective
import Canon.Lemmas.QuantumAffine.TensorCharacter
import Canon.Lemmas.QuantumAffine.TrivialModule

/-!
# The Grothendieck ring of a quantum affine algebra

The tensor product makes the Grothendieck group of the finite-dimensional type 1 modules into a
commutative ring.

## Main statements

* `QuantumGroup.QuantumAffine.RepGroup.exists_product`.
-/

namespace QuantumGroup.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

omit [Fintype I] [DecidableEq I] in
/-- Additive maps on the Grothendieck group that agree on the classes of modules are equal. -/
theorem RepGroup.addMonoidHom_ext {A : Type*} [AddCommGroup A] {f g : RepGroup C q →+ A}
    (h : ∀ V, f (of C q V) = g (of C q V)) : f = g :=
  AddMonoidHom.cancel_right (QuotientAddGroup.mk'_surjective (repRelations C q)) |>.1 <|
    FreeAbelianGroup.lift_ext _ _ h

/-- The product of the q-characters of two virtual modules is the q-character of a virtual
module. -/
theorem RepGroup.exists_map_eq_mul (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {φ : RepGroup C q →+ QCharacterRing I}
    (hφ : ∀ V : TypeOneModule C q, φ (of C q V) = qCharacter C q V) (x y : RepGroup C q) :
    ∃ z, φ z = φ x * φ y := by
  let p := QuotientAddGroup.mk' φ.range
  have h (V : TypeOneModule C q) : p.comp ((AddMonoidHom.mulLeft (φ (of C q V))).comp φ) = 0 :=
    addMonoidHom_ext fun W => by
      obtain ⟨T, hT⟩ := exists_isTensorProduct hC hind hq V W
      exact (QuotientAddGroup.eq_zero_iff _).2 ⟨of C q T, by
        simp [hφ, qCharacter_of_isTensorProduct hC hind hq V W T hT]⟩
  have h' : p.comp ((AddMonoidHom.mulRight (φ y)).comp φ) = 0 :=
    addMonoidHom_ext fun V => DFunLike.congr_fun (h V) y
  exact (QuotientAddGroup.eq_zero_iff _).1 (DFunLike.congr_fun h' x)

/-- **The Grothendieck ring.** The Grothendieck group of the finite-dimensional type 1 modules has
exactly one biadditive product in which `[V] [W]` is the class of the tensor product of `V` and `W`.
It is commutative and associative, and its unit is the class of the trivial module. -/
theorem RepGroup.exists_product (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) :
    ∃ μ : RepGroup C q →+ RepGroup C q →+ RepGroup C q,
      (∀ μ' : RepGroup C q →+ RepGroup C q →+ RepGroup C q,
        (∀ V W T, IsTensorProduct C q V W T → μ' (of C q V) (of C q W) = of C q T) ↔ μ' = μ) ∧
      (∀ x y, μ x y = μ y x) ∧ (∀ x y z, μ (μ x y) z = μ x (μ y z)) ∧
      ∀ V, IsTrivialModule C q V → ∀ x, μ (of C q V) x = x := by
  obtain ⟨φ, hφ, hinj⟩ := exists_injective_addMonoidHom_qCharacter C q hC hq
  choose m hm using exists_map_eq_mul hC hind hq hφ
  let μ : RepGroup C q →+ RepGroup C q →+ RepGroup C q :=
    AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (m x) fun y z => hinj (by simp [hm, mul_add]))
      fun x y => AddMonoidHom.ext fun z => hinj (by simp [hm, add_mul])
  have hμ (x y : RepGroup C q) : φ (μ x y) = φ x * φ y := hm x y
  have ht (V W T : TypeOneModule C q) (h : IsTensorProduct C q V W T) :
      μ (of C q V) (of C q W) = of C q T := hinj (by
    rw [hμ, hφ, hφ, hφ, qCharacter_of_isTensorProduct hC hind hq V W T h])
  refine ⟨μ, fun μ' => ⟨fun h => addMonoidHom_ext fun V => addMonoidHom_ext fun W => ?_,
    fun h => h ▸ ht⟩, fun x y => hinj (by simp [hμ, mul_comm]),
    fun x y z => hinj (by simp [hμ, mul_assoc]), fun V hV x => hinj ?_⟩
  · obtain ⟨T, hT⟩ := exists_isTensorProduct hC hind hq V W
    rw [h V W T hT, ht V W T hT]
  · rw [hμ, hφ, qCharacter_of_isTrivialModule hq V hV, one_mul]

end QuantumGroup.QuantumAffine
