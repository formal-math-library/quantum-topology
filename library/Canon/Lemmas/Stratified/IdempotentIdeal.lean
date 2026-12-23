import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Left ideals cut out by a right unit

A left ideal `I` of a ring that contains an element `ε` with `x * ε = x` for all `x ∈ I` is a
direct summand of the ring, hence a projective module. The same holds for the image in a quotient
ring of a left ideal `I` with an element `e` such that `x * e - x` lies in the kernel for all
`x ∈ I`.
-/

namespace Ideal

/-- A left ideal with a right unit `ε` is the image of the idempotent endomorphism `b ↦ b * ε` of
the ring, so it is projective. -/
theorem projective_of_mul_eq {B : Type*} [Ring B] (I : Ideal B) (ε : B) (hε : ε ∈ I)
    (h : ∀ x ∈ I, x * ε = x) : Module.Projective B I := by
  let s : B →ₗ[B] I :=
    { toFun := fun b => ⟨b * ε, I.mul_mem_left b hε⟩
      map_add' := fun b c => Subtype.ext (add_mul b c ε)
      map_smul' := fun b c => Subtype.ext (mul_assoc b c ε) }
  exact Module.Projective.of_split I.subtype s (LinearMap.ext fun x => Subtype.ext (h x.1 x.2))

/-- The image in `A ⧸ J` of a left ideal `I` of `A` with an element `e` such that `x * e - x ∈ J`
for all `x ∈ I` is a projective module over `A ⧸ J`. -/
theorem projective_map_mk_of_mul_sub_mem {A : Type*} [Ring A] (J I : Ideal A) [J.IsTwoSided]
    (e : A) (he : e ∈ I) (h : ∀ x ∈ I, x * e - x ∈ J) :
    Module.Projective (A ⧸ J) (I.map (Ideal.Quotient.mk J)) := by
  refine projective_of_mul_eq _ (Ideal.Quotient.mk J e) (Ideal.mem_map_of_mem _ he) ?_
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hy
  rw [← map_mul, Ideal.Quotient.eq]
  exact h x hx

end Ideal
