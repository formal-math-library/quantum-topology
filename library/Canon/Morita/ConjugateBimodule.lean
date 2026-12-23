/-
The conjugate of a bimodule between an algebra and its opposite.
-/
import Mathlib.Algebra.Algebra.Opposite
import Canon.Morita.Bimodule

/-!
# The conjugate of a bimodule between an algebra and its opposite

Let `A` be an algebra over a commutative ring `k`, with opposite algebra `Aᵒᵖ`.

`Morita.Bimodule.conj`: the conjugate of an `(A, Aᵒᵖ)`-bimodule, again an
`(A, Aᵒᵖ)`-bimodule on the same `k`-module.
-/

universe u

open MulOpposite

namespace Morita

namespace Bimodule

variable {k : Type u} [CommRing k] {A : Type*} [Ring A] [Algebra k A] {X : Type*}
  [AddCommGroup X] [Module k X]

/-- The *conjugate* `X̄` of an `(A, Aᵒᵖ)`-bimodule `X`: the `(A, Aᵒᵖ)`-bimodule on the same
`k`-module with the roles of the two actions exchanged. The new left action of `a : A` is the
given right action of `aᵒᵖ`, and the new right action of `aᵒᵖ` is the given left action of `a`.

See more: schommer-pries-thesis-2d-extended-tqft p.270
See more: schommer-pries-thesis-2d-extended-tqft p.270 -/
def conj (s : Bimodule k A Aᵐᵒᵖ X) : Bimodule k A Aᵐᵒᵖ X where
  lsmul := s.rsmul.comp (AlgEquiv.opOp k A).toAlgHom
  rsmul := s.lsmul.comp (AlgEquiv.opOp k A).symm.toAlgHom
  lsmul_rsmul _ _ x := (s.lsmul_rsmul _ _ x).symm

@[simp]
theorem conj_lsmul_apply (s : Bimodule k A Aᵐᵒᵖ X) (a : A) (x : X) :
    s.conj.lsmul a x = s.rsmul (op (op a)) x :=
  rfl

@[simp]
theorem conj_rsmul_apply (s : Bimodule k A Aᵐᵒᵖ X) (b : Aᵐᵒᵖᵐᵒᵖ) (x : X) :
    s.conj.rsmul b x = s.lsmul b.unop.unop x :=
  rfl

end Bimodule

end Morita
