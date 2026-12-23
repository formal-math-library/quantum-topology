/-
A bimodule as a 1-morphism of the Morita bicategory.
-/
import Canon.Morita.Bicategory

/-!
# A bimodule as a 1-morphism of the Morita bicategory

Let `A` and `B` be algebras over a commutative ring `k`, and let `M` be an `A`-`B`-bimodule: a
`k`-module with a left action of `A` and a right action of `B`, written as a left action of
`Bᵐᵒᵖ`, which commute and are compatible with the action of `k`.

`Morita.Alg2.ofBimodule k A B M`: the bimodule `M` as a 1-morphism from `A` to `B` of the Morita
bicategory of algebras, bimodules and intertwiners.
-/

universe u

open CategoryTheory MulOpposite

namespace Morita

namespace Alg2

variable (k : Type u) [CommRing k] (A B : Type u) [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- A bimodule `ₐM_B` as a 1-morphism from `A` to `B` of the Morita bicategory of algebras,
bimodules and intertwiners over a commutative ring `k`. Here `M` is a `k`-module on which `A`
acts on the left and `B` acts on the right, the right action of `b` being written as the left
action of `op b : Bᵐᵒᵖ`; the two actions commute and both extend the action of `k`. The
1-morphism has the underlying module `M`, the left action `a · x = a • x` and the right action
`x · b = op b • x`.

See more: dsps-dualizable-tensor-categories p.37
See more: dsps-dualizable-tensor-categories p.37 -/
def ofBimodule (M : Type u) [AddCommGroup M] [Module k M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] :
    of k A ⟶ of k B :=
  BimoduleCat.of (X := M)
    { lsmul := Algebra.lsmul k k M
      rsmul := Algebra.lsmul k k M
      lsmul_rsmul := fun a b x => smul_comm a b x }

variable (M : Type u) [AddCommGroup M] [Module k M] [Module A M] [Module Bᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]

@[simp]
theorem ofBimodule_lsmul_apply (a : A) (x : M) :
    (BimoduleCat.str (ofBimodule k A B M)).lsmul a x = a • x :=
  rfl

@[simp]
theorem ofBimodule_rsmul_apply (b : Bᵐᵒᵖ) (x : M) :
    (BimoduleCat.str (ofBimodule k A B M)).rsmul b x = b • x :=
  rfl

end Alg2

end Morita
