import Canon.Lemmas.Supplements.SymmetricBicategory.Skeletal
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Ring

/-!
# The braiding of the area form

The area form of the plane is antisymmetric. In the skeletal bicategory whose 1-cells are the
vectors of the plane it gives a braiding whose naturality squares are areas.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace Supplements.Skeletal

/-- The area form of the plane with integral coordinates. -/
def areaForm : ℤ × ℤ →+ ℤ × ℤ →+ ℤ :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => x.1 * y.2 - x.2 * y.1) fun y z => by
    simp only [Prod.fst_add, Prod.snd_add]
    ring) fun x y => AddMonoidHom.ext fun z => by
    show (x.1 + y.1) * z.2 - (x.2 + y.2) * z.1 = x.1 * z.2 - x.2 * z.1 + (y.1 * z.2 - y.2 * z.1)
    ring

theorem areaForm_apply (x y : ℤ × ℤ) : areaForm x y = x.1 * y.2 - x.2 * y.1 := rfl

/-- The braiding of the area form. Its components have the degree zero, its unit the label zero. -/
def areaBraiding :
    Bicategory.Equivalence (tensorAssociator areaForm (0 : ℤ → ℤ → ℤ → ℤ)).tensor
      ((Bicategory.Prod.swap _ _).toPseudofunctor.comp (tensorAssociator areaForm 0).tensor) :=
  braiding areaForm (fun x y => by simp only [areaForm_apply]; ring) 0 0 0

end Supplements.Skeletal
