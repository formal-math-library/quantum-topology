/-
Lusztig's quantum group modulo the relations on its torus.
-/
import Canon.QuantumGroup.ReducedLusztigForm

/-!
# The relations `K_i ^ p = 1`

Lusztig's quantum group with `K_i ^ p = 1` is the largest quotient of Lusztig's quantum group in
which these relations hold.

* `QuantumGroup.CartanDatum.existsUnique_comp_mk_iff`
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} {C : CartanDatum I} {R : Type*} [CommRing R] {ζ : Rˣ} {p : ℕ}

/-- **The relations `K_i ^ p = 1`.** A homomorphism of algebras from Lusztig's quantum group respects
the relations if and only if it takes every `K_i ^ p` to `1`. Then it factors in exactly one way
through the quotient, and only then. -/
theorem existsUnique_comp_mk_iff {A : Type*} [Ring A] [Algebra R A]
    (f : C.lusztigQuantumGroup R ζ →ₐ[R] A) :
    ((∀ ⦃x y⦄, TorusPowRel C R ζ p x y → f x = f y) ↔
        ∀ i, f (lusztigQuantumGroup.K C R ζ i) ^ p = 1) ∧
      ((∃! g : C.reducedLusztigQuantumGroup R ζ p →ₐ[R] A,
        g.comp (reducedLusztigQuantumGroup.mk C R ζ p) = f) ↔
          ∀ i, f (lusztigQuantumGroup.K C R ζ i) ^ p = 1) := by
  have h₁ : (∀ ⦃x y⦄, TorusPowRel C R ζ p x y → f x = f y) ↔
      ∀ i, f (lusztigQuantumGroup.K C R ζ i) ^ p = 1 :=
    ⟨fun h i => by simpa using h (.pow_eq_one i), fun h x y => by rintro ⟨i⟩; simpa using h i⟩
  refine ⟨h₁, .trans ⟨?_, fun h => ?_⟩ h₁⟩
  · rintro ⟨g, rfl, -⟩ x y h
    exact congrArg g (RingQuot.mkAlgHom_rel R h)
  · have e : (RingQuot.liftAlgHom R ⟨f, h⟩).comp (reducedLusztigQuantumGroup.mk C R ζ p) = f :=
      AlgHom.ext fun x => RingQuot.liftAlgHom_mkAlgHom_apply R f h x
    exact ⟨_, e, fun g hg => RingQuot.ringQuot_ext' R g _ (hg.trans e.symm)⟩

end QuantumGroup.CartanDatum
