import Canon.Lemmas.Supplements.QuantumGroup.ExteriorAlgebra.Universal
import Canon.Lemmas.QuantumGroup.ExteriorPowerHom

/-!
# The quantum exterior powers are the quotient of the tensor algebra

The quantum exterior algebra is the quotient of the tensor algebra of the natural module by the
quantum symmetric square. Its degrees are the quantum exterior powers: the letters satisfy the
relations of the quotient, and they are universal with them.

## Main results

* `Supplements.ExteriorAlgebra.wedge_letters`: the relations of the letters.
* `Supplements.ExteriorAlgebra.existsUnique_powersLift`: the universal property.
-/

open Finset TensorProduct QuantumGroup QuantumGroup.exteriorPower

namespace Supplements.ExteriorAlgebra

variable {K : Type} [Field K] {n : ℕ} (q : Kˣ)

/-- The letter `i` in degree one. -/
noncomputable def letter (i : Fin n) : Subsets n 1 →₀ K := Finsupp.single ⟨{i}, card_singleton i⟩ 1

/-- A letter times letters below it is the next basis vector. -/
theorem wedge_letter_single {a : Fin n} {S : Finset (Fin n)} (h : ∀ x ∈ S, x < a)
    {k : ℕ} (hk : S.card = k) (hS : (insert a S).card = 1 + k) :
    wedge q 1 k (letter a ⊗ₜ[K] Finsupp.single ⟨S, hk⟩ 1) = Finsupp.single ⟨insert a S, hS⟩ 1 := by
  refine toWedge_injective (1 + k) ?_
  rw [toWedge_wedge, TensorProduct.map_tmul, letter, toWedge_single, toWedge_single, toWedge_single]
  change ExteriorWebs.mul q (ExteriorWebs.bas {a} ⊗ₜ ExteriorWebs.bas S) = ExteriorWebs.bas _
  rw [ExteriorWebs.mul_bas, ExteriorWebs.mulBas, if_pos (by simpa using fun ha => (h a ha).false),
    ExteriorWebs.cross_singleton_left, filter_eq_empty_iff.2 fun x hx => (h x hx).not_gt,
    card_empty, Nat.cast_zero, ExteriorWebs.signPow_zero, one_smul, ← insert_eq]

/-- The relations of the letters: `x_i x_j = -q x_j x_i` for `i < j`, and `x_i x_i = 0`. -/
theorem wedge_letters (i j : Fin n) :
    (i < j → wedge q 1 1 (letter i ⊗ₜ[K] letter j) =
      -(q : K) • wedge q 1 1 (letter j ⊗ₜ[K] letter i)) ∧
      wedge q 1 1 (letter i ⊗ₜ[K] letter i) = 0 := by
  refine ⟨fun h => toWedge_injective (1 + 1) ?_, toWedge_injective (1 + 1) ?_⟩ <;>
    simp only [map_smul, map_zero, toWedge_wedge, TensorProduct.map_tmul, letter, toWedge_single]
  · change ExteriorWebs.mul q (ExteriorWebs.bas {i} ⊗ₜ ExteriorWebs.bas {j}) =
      _ • ExteriorWebs.mul q (ExteriorWebs.bas {j} ⊗ₜ ExteriorWebs.bas {i})
    simp [ExteriorWebs.mulBas, ExteriorWebs.cross_singleton, h, h.ne, h.ne', h.not_gt,
      union_comm {j} {i}]
  · change ExteriorWebs.mul q (ExteriorWebs.bas {i} ⊗ₜ ExteriorWebs.bas {i}) = 0
    simp [ExteriorWebs.mulBas]

/-- The **universal property** of the quantum exterior powers: elements of an algebra with the
relations of the letters are their images under exactly one multiplicative family of maps. -/
theorem existsUnique_powersLift {A : Type*} [Ring A] [Algebra K A] {f : Fin n → A}
    (h : ∀ i j, i < j → f i * f j = -(q : K) • (f j * f i)) (h₀ : ∀ i, f i * f i = 0) :
    ∃! φ : (k : ℕ) → (Subsets n k →₀ K) →ₗ[K] A, φ 0 (Finsupp.single ⟨∅, card_empty⟩ 1) = 1 ∧
      (∀ i, φ 1 (letter i) = f i) ∧
      ∀ k l x y, φ (k + l) (wedge q k l (x ⊗ₜ y)) = φ k x * φ l y := by
  obtain ⟨Φ, ⟨h1, h2, h3⟩, -⟩ := existsUnique_lift q h h₀
  refine ⟨fun k => Φ ∘ₗ toWedge k, ⟨?_, fun i => ?_, fun k l x y => ?_⟩, ?_⟩
  · rw [LinearMap.comp_apply, toWedge_single]
    exact h1
  · rw [LinearMap.comp_apply, letter, toWedge_single]
    exact h2 i
  · simp only [LinearMap.comp_apply, toWedge_wedge, TensorProduct.map_tmul, h3]
  · rintro ψ ⟨p1, p2, p3⟩
    have key (S : Finset (Fin n)) : ∀ k (hk : S.card = k),
        ψ k (Finsupp.single ⟨S, hk⟩ 1) = Φ (ExteriorWebs.bas S) := by
      induction S using Finset.induction_on_max with
      | empty =>
        rintro k rfl
        exact p1.trans h1.symm
      | insert a S ha ih =>
        intro k hk
        have hS : (insert a S).card = 1 + S.card := by
          rw [card_insert_of_notMem fun hS => (ha a hS).false, add_comm]
        obtain rfl : k = 1 + S.card := hk.symm.trans hS
        have e := wedge_letter_single q ha rfl hS
        rw [← e, p3, p2, ih _ rfl, ← h2 a, ← h3]
        have e' := congrArg (toWedge (1 + S.card)) e
        rw [toWedge_wedge, TensorProduct.map_tmul, letter, toWedge_single, toWedge_single,
          toWedge_single] at e'
        exact congrArg Φ e'
    refine funext fun k => Finsupp.lhom_ext' fun S => LinearMap.ext_ring ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
      toWedge_single]
    exact key S.1 k S.2

end Supplements.ExteriorAlgebra
