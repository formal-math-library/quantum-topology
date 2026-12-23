/-
Lemmas on the product of a direct sum of morphism spaces.
-/
import Canon.QuantumGroup.IdempotentedAlgebra

/-!
# The product on a direct sum of morphism spaces

Lemmas on `QuantumGroup.HomSum.mul`: the components of a product with a homogeneous element of
`H a a`.
-/

namespace QuantumGroup

namespace HomSum

variable {X : Type*} [DecidableEq X] (R : Type*) [CommRing R] {H : X → X → Type*}
  [∀ a b, AddCommGroup (H a b)] [∀ a b, Module R (H a b)]
  (comp : ∀ a b c, H b c →ₗ[R] H a b →ₗ[R] H a c)

/-- Right multiplication by a homogeneous element `y` of `H a a`: the component of `x y` in
`H a c` is the composite of the component of `x` in `H a c` with `y`. -/
theorem mul_of_apply (x : DirectSum (X × X) fun p => H p.1 p.2) (a c : X) (y : H a a) :
    mul R comp x (DirectSum.of (fun p : X × X => H p.1 p.2) (a, a) y) (a, c) =
      comp a a c (x (a, c)) y := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' =>
    rw [map_add, LinearMap.add_apply, DirectSum.add_apply, hx, hx', DirectSum.add_apply, map_add,
      LinearMap.add_apply]
  | of p z =>
    obtain ⟨b, c'⟩ := p
    by_cases hb : a = b
    · subst hb
      rw [mul_of_of_same]
      by_cases hc : c' = c
      · subst hc
        rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      · have hne : ((a, c') : X × X) ≠ (a, c) := fun e => hc (Prod.ext_iff.1 e).2
        rw [DirectSum.of_eq_of_ne _ _ _ hne.symm, DirectSum.of_eq_of_ne _ _ _ hne.symm, map_zero,
          LinearMap.zero_apply]
    · have hne : ((b, c') : X × X) ≠ (a, c) := fun e => hb (Prod.ext_iff.1 e).1.symm
      rw [mul_of_of_ne R comp a b a c' hb, DirectSum.zero_apply,
        DirectSum.of_eq_of_ne _ _ _ hne.symm, map_zero, LinearMap.zero_apply]

/-- Left multiplication by a homogeneous element `y` of `H c c`: the component of `y x` in
`H a c` is the composite of `y` with the component of `x` in `H a c`. -/
theorem of_mul_apply (x : DirectSum (X × X) fun p => H p.1 p.2) (a c : X) (y : H c c) :
    mul R comp (DirectSum.of (fun p : X × X => H p.1 p.2) (c, c) y) x (a, c) =
      comp a c c y (x (a, c)) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' =>
    rw [map_add, DirectSum.add_apply, hx, hx', DirectSum.add_apply, map_add]
  | of p z =>
    obtain ⟨a', b⟩ := p
    by_cases hb : b = c
    · subst hb
      rw [mul_of_of_same]
      by_cases ha : a' = a
      · subst ha
        rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      · have hne : ((a', b) : X × X) ≠ (a, b) := fun e => ha (Prod.ext_iff.1 e).1
        rw [DirectSum.of_eq_of_ne _ _ _ hne.symm, DirectSum.of_eq_of_ne _ _ _ hne.symm, map_zero]
    · have hne : ((a', b) : X × X) ≠ (a, c) := fun e => hb (Prod.ext_iff.1 e).2
      rw [mul_of_of_ne R comp a' c b c hb, DirectSum.zero_apply,
        DirectSum.of_eq_of_ne _ _ _ hne.symm, map_zero]

end HomSum

end QuantumGroup
