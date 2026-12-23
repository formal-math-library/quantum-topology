import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.Braiding
import Canon.Other.Proofs.Lemmas.Category.Semisimple.Subcategory
import Canon.Other.Proofs.Lemmas.Category.Unitary.Functor

/-!
# The dagger of the extension by the odd objects

The dagger of the ambient category restricts to the extension: the products are split by
isometries, the scalar of the associator is real and the phase of the braiding has norm one, so the
deformed structure isomorphisms are unitary.

## Main definitions

* `Canon.OddAmbient.Coefficients.monoidalUnitary`: the dagger of the extension.
* `Canon.OddAmbient.Coefficients.unitary`: the same, with unitary braidings.

## Main results

* `Canon.OddAmbient.Coefficients.isPositiveDefinite_monoidalUnitary`
* `Canon.OddAmbient.Coefficients.dagger_braidHom`
* `Canon.OddAmbient.Coefficients.isUnitary`
-/

open CategoryTheory MonoidalCategory ComplexConjugate

noncomputable section

namespace Canon

universe v u

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RigidCategory B]

namespace OddAmbient

namespace Coefficients

variable {A : OddAmbient B} (K : A.Coefficients)

/-- The associator of the extension is unitary. -/
theorem dagger_assocHom (X Y W : A.carrier) :
    A.unitary.dagger (K.assocHom X Y W) = K.assocInv X Y W := by
  simp only [assocHom, assocInv, A.unitary.dagger_comp, A.dagger_prodι, A.dagger_prodπ,
    A.unitary.toMonoidalUnitaryStructure.dagger_whiskerRight,
    A.unitary.toMonoidalUnitaryStructure.dagger_whiskerLeft, A.dagger_oddScale₃,
    A.unitary.dagger_associator, K.conj_assocScalar, Category.assoc]

/-- The braiding of the extension is unitary. -/
theorem dagger_braidHom (X Y : A.carrier) :
    A.unitary.dagger (K.braidHom X Y) = K.braidInv X Y := by
  simp only [braidHom, braidInv, A.unitary.dagger_comp, A.dagger_prodι, A.dagger_prodπ,
    A.dagger_oddScale₂, A.unitary.dagger_braiding, Category.assoc]

/-- The dagger of the extension. -/
def monoidalUnitary : MonoidalUnitaryStructure K.Extension where
  dagger f := K.homMk (A.unitary.dagger f.hom)
  dagger_comp f g := K.hom_ext (A.unitary.dagger_comp f.hom g.hom)
  dagger_dagger f := K.hom_ext (A.unitary.dagger_dagger f.hom)
  dagger_add f g := K.hom_ext (A.unitary.dagger_add f.hom g.hom)
  dagger_smul z f := K.hom_ext (A.unitary.dagger_smul z f.hom)
  eq_zero_of_dagger_comp_self f h :=
    K.hom_ext (A.unitary.eq_zero_of_dagger_comp_self f.hom (congrArg InducedCategory.Hom.hom h))
  dagger_tensorHom f g := K.hom_ext (A.dagger_prodHom f.hom g.hom)
  dagger_associator X Y W := K.hom_ext (K.dagger_assocHom X.obj Y.obj W.obj)
  dagger_leftUnitor X := K.hom_ext (by
    simp [leftUnitorHom, A.unitary.dagger_comp, A.dagger_prodι, A.unitary.dagger_leftUnitor]
    rfl)
  dagger_rightUnitor X := K.hom_ext (by
    simp [rightUnitorHom, A.unitary.dagger_comp, A.dagger_prodι, A.unitary.dagger_rightUnitor]
    rfl)

/-- The dagger of the extension is positive definite. -/
theorem isPositiveDefinite_monoidalUnitary : K.monoidalUnitary.IsPositiveDefinite :=
  fun S X _ f r hr hf =>
    haveI : Simple S.obj := (simple_fullSubcategory_iff A.inExtension).1 ‹Simple S›
    A.isPositiveDefinite S.obj X.obj f.hom r (congrArg InducedCategory.Hom.hom hr)
      fun h => hf (K.hom_ext h)

/-- The dagger makes the braided extension unitary. -/
def unitary : UnitaryStructure K.Extension :=
  { K.monoidalUnitary with
    dagger_braiding := fun X Y => K.hom_ext (K.dagger_braidHom X.obj Y.obj) }

/-- The extension is unitary. -/
theorem isUnitary : IsUnitary K.Extension :=
  ⟨K.unitary⟩

end Coefficients

end OddAmbient

end Canon

end
