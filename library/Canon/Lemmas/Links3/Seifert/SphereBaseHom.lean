/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Published3.Seifert.BorderedGroup
import Mathlib.Algebra.BigOperators.Fin

/-!
# Homomorphisms to abelian groups over a sphere with holes

The fundamental group of a Seifert fibre space over a sphere with holes and cone points has a
homomorphism to an abelian group for all values of the generators that satisfy the linear relations.
-/

namespace Published3.Seifert

open BorderedGroup Multiplicative

/-- The homomorphism to an abelian group with given values on the regular fibre and on the loops
round the cone points and the holes. -/
theorem exists_hom_sphere {A : Type*} [AddCommGroup A] {n r : ℕ} {p : Fin r → ℕ × ℤ} (c : A)
    (w : Fin (r + n) → A) (hp : ∀ i, (p i).1 • w (Fin.castAdd n i) + (p i).2 • c = 0)
    (hw : ∑ i, w i = 0) :
    ∃ f : BorderedGroup true 0 n p →* Multiplicative A, f fibre = ofAdd c ∧
      ∀ i, f (PresentedGroup.of (some (.a i))) = ofAdd (w i) := by
  let y : Option (Generator 0 (r + n) true) → Multiplicative A := fun x =>
    x.elim (ofAdd c) fun x => match x with
      | .a i => ofAdd (w i)
      | .u j => j.elim0
      | .v j => j.elim0
  refine ⟨PresentedGroup.toGroup (f := y) ?_, PresentedGroup.toGroup.of _,
    fun i => PresentedGroup.toGroup.of _⟩
  rintro _ (rfl | ⟨x, rfl⟩ | ⟨i, rfl⟩)
  · simp only [orbifoldWord, List.ofFn_zero, List.prod_nil, mul_one, map_list_prod, List.map_ofFn]
    rw [List.prod_ofFn]
    simp [y, ← ofAdd_sum, hw]
  · have hs : x.sign = 1 := by rcases x with i | j | j <;> rfl
    simp [hs, mul_comm _ (y (some x))]
  · simpa [y, ← ofAdd_nsmul, ← ofAdd_zsmul, ← ofAdd_add] using congrArg ofAdd (hp i)

end Published3.Seifert
