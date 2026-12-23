/-
The bimodule of a homomorphism of algebras.
-/
import Canon.Morita.BimoduleCat

/-!
# The bimodule of a homomorphism of algebras

Let `h : A →ₐ[k] B` be a homomorphism of algebras over a commutative ring `k`.

`Morita.BimoduleCat.ofAlgHom h`: the `(B, A)`-bimodule `B_h` on the `k`-module `B`, on which `B`
acts on the left by multiplication and `A` acts on the right through `h`.
-/

universe u

open MulOpposite

namespace Morita

namespace BimoduleCat

variable {k : Type u} [CommRing k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- The bimodule `B_h` of a homomorphism `h : A → B` of algebras over a commutative ring `k`:
the `(B, A)`-bimodule whose underlying `k`-module is `B`, on which `B` acts on the left by
multiplication, `b · x = b * x`, and `A` acts on the right through `h`, `x · a = x * h a`.

See more: schommer-pries-thesis-2d-extended-tqft p.264
See more: schommer-pries-thesis-2d-extended-tqft p.264 -/
def ofAlgHom (h : A →ₐ[k] B) : BimoduleCat k B A :=
  of (X := B)
    { lsmul := Algebra.lsmul k k B
      rsmul := (Algebra.lsmul k k B).comp (AlgHom.op h)
      lsmul_rsmul := fun b a x => smul_comm b (AlgHom.op h a) x }

@[simp]
theorem ofAlgHom_lsmul_apply (h : A →ₐ[k] B) (b x : B) : (ofAlgHom h).str.lsmul b x = b * x :=
  rfl

@[simp]
theorem ofAlgHom_rsmul_apply (h : A →ₐ[k] B) (a : Aᵐᵒᵖ) (x : B) :
    (ofAlgHom h).str.rsmul a x = x * h a.unop :=
  rfl

end BimoduleCat

end Morita
