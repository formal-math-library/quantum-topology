import Canon.Lemmas.ModularExtension.Sixteen.ClassGroup
import Canon.ModularExtension.EquivalentExtension
import Canon.ModularExtension.Product
import Canon.TensorCat.DrinfeldCenter.Embedding

/-!
# The group of modular extensions of super vector spaces

The classes of modular extensions of the category `sVec` of super vector spaces form an abelian
group.  Two classes are multiplied by a product over `sVec` of representatives
(`TensorCat.IsProductOverSVec`): local modules over the condensed diagonal fermion in a Deligne
product.  Such a product exists, and its class does not depend on the representatives or on the
product chosen.  The unit is the class of the Drinfeld centre of `sVec`, with the linear
structure it inherits from `sVec` and with the embedding by the braiding.

The group laws are read off the braiding invariant, which is multiplicative under the product
(`TensorCat.Sixteen.invariant_eq_mul_of_isProductOverSVec`).

## Main definitions

* `TensorCat.Mext.productClass`: the class of a product of two classes.
* `TensorCat.Mext.centreClass`: the class of the Drinfeld centre.
* `TensorCat.Mext.productCommGroup`: the abelian group they form.
-/

noncomputable section

namespace TensorCat

open CategoryTheory Sixteen

/-- The product of two classes of modular extensions of `sVec`: the class of a product over
`sVec` of representatives.  It is the class of every such product
(`TensorCat.Mext.productClass_mk`). -/
def Mext.productClass : Mext SVec.1 → Mext SVec.1 → Mext SVec.1 :=
  Quot.lift₂ (fun E₁ E₂ => Mext.mk (exists_isProductOverSVec E₁ E₂).choose)
    (fun E E₁ E₂ h => (exists_isProductOverSVec E E₁).choose_spec.mk_eq_mk
      (exists_isProductOverSVec E E₂).choose_spec rfl (Quot.sound h))
    (fun E₁ E₂ E h => (exists_isProductOverSVec E₁ E).choose_spec.mk_eq_mk
      (exists_isProductOverSVec E₂ E).choose_spec (Quot.sound h) rfl)

/-- The product of two classes is the class of any product over `sVec` of representatives. -/
theorem Mext.productClass_mk {E₁ E₂ E₃ : ModularExtension SVec.1}
    (h : IsProductOverSVec E₁ E₂ E₃) :
    Mext.productClass (Mext.mk E₁) (Mext.mk E₂) = Mext.mk E₃ :=
  (exists_isProductOverSVec E₁ E₂).choose_spec.mk_eq_mk h rfl rfl

/-- The class of the Drinfeld centre `Z(sVec)`, with the linear structure inherited from `sVec`
and the embedding `X ↦ (X, c_{X,-})`: the class of a modular extension equivalent to it as an
extension of `sVec`.  It is the class of every such one
(`TensorCat.Mext.mk_eq_centreClass`). -/
def Mext.centreClass : Mext SVec.1 :=
  Mext.mk exists_isEquivalentExtension_ofBraided_sVec.choose

/-- Every modular extension equivalent to the Drinfeld centre of `sVec` as an extension has the
class of the centre. -/
theorem Mext.mk_eq_centreClass (E : ModularExtension SVec.1)
    (h : IsEquivalentExtension (DrinfeldCenter.ofBraided SVec.1) E.ι) :
    Mext.mk E = Mext.centreClass :=
  letI := classCommGroup
  (mk_eq_one_of_isEquivalentExtension_ofBraided (DrinfeldCenter.isInherited ℂ SVec.1) E h).trans
    (mk_eq_one_of_isEquivalentExtension_ofBraided (DrinfeldCenter.isInherited ℂ SVec.1) _
      exists_isEquivalentExtension_ofBraided_sVec.choose_spec).symm

/-- The product of classes multiplies the braiding invariants. -/
theorem Mext.classInvariant_productClass (x y : Mext SVec.1) :
    classInvariant (Mext.productClass x y) = classInvariant x * classInvariant y := by
  induction x using Quot.ind with | _ E₁ => ?_
  induction y using Quot.ind with | _ E₂ => ?_
  obtain ⟨E₃, h₃⟩ := exists_isProductOverSVec E₁ E₂
  refine Subtype.ext (Units.ext ?_)
  change ((classInvariant (Mext.productClass (Mext.mk E₁) (Mext.mk E₂)) : ℂˣ) : ℂ) =
    invariant E₁ * invariant E₂
  rw [Mext.productClass_mk h₃, classInvariant_mk, invariant_eq_mul_of_isProductOverSVec h₃]

/-- The braiding invariant of the class of the centre is `1`. -/
theorem Mext.classInvariant_centreClass : classInvariant Mext.centreClass = 1 :=
  Subtype.ext (Units.ext (invariant_eq_of_isInvariant
    ((isInvariant_ofBraided_sVec).of_isEquivalentExtension
      exists_isEquivalentExtension_ofBraided_sVec.choose_spec)))

/-- Every class has an inverse for the product over `sVec`. -/
theorem Mext.exists_productClass_eq_centreClass (x : Mext SVec.1) :
    ∃ y, Mext.productClass y x = Mext.centreClass := by
  obtain ⟨y, hy⟩ := classInvariant_bijective.2 (classInvariant x)⁻¹
  exact ⟨y, classInvariant_bijective.1 (by
    rw [Mext.classInvariant_productClass, Mext.classInvariant_centreClass, hy, inv_mul_cancel])⟩

/-- The product of classes is associative. -/
theorem Mext.productClass_assoc (x y z : Mext SVec.1) :
    Mext.productClass (Mext.productClass x y) z = Mext.productClass x (Mext.productClass y z) :=
  classInvariant_bijective.1 (by simp only [Mext.classInvariant_productClass, mul_assoc])

/-- The product of classes is commutative. -/
theorem Mext.productClass_comm (x y : Mext SVec.1) :
    Mext.productClass x y = Mext.productClass y x :=
  classInvariant_bijective.1 (by simp only [Mext.classInvariant_productClass, mul_comm])

/-- The class of the centre is a left unit. -/
theorem Mext.centreClass_productClass (x : Mext SVec.1) :
    Mext.productClass Mext.centreClass x = x :=
  classInvariant_bijective.1 (by
    rw [Mext.classInvariant_productClass, Mext.classInvariant_centreClass, one_mul])

/-- The class of the centre is a right unit. -/
theorem Mext.productClass_centreClass (x : Mext SVec.1) :
    Mext.productClass x Mext.centreClass = x :=
  (Mext.productClass_comm x _).trans (Mext.centreClass_productClass x)

/-- The abelian group `Mext(sVec)` of classes of modular extensions of super vector spaces:

* the product of the classes of `M` and `N` is the class of the category of local modules over
  `𝟙 ⊕ f ⊠ f` in `M ⊠ N`, with `sVec` embedded by free modules through `f ⊠ 𝟙`, that is, of
  any product of `M` and `N` over `sVec` (`TensorCat.Mext.productClass`);
* the unit is the class of the Drinfeld centre `Z(sVec)` with its canonical embedding
  (`TensorCat.Mext.centreClass`);
* the inverse of a class is the class, unique by the group laws, whose product with it is the
  unit.

See more: lan-kong-wen-modular-extensions p.16
See more: lan-kong-wen-modular-extensions p.22
See more: lan-kong-wen-modular-extensions p.16
Convention: classes are those of `TensorCat.Mext`, up to unitary braided equivalence, which over `sVec` are the classes up to braided equivalence of extensions; the centre carries no chosen unitary structure here, so it enters through the modular extensions equivalent to it as extensions, all of one class. -/
@[reducible]
def Mext.productCommGroup : CommGroup (Mext SVec.1) where
  mul := Mext.productClass
  one := Mext.centreClass
  inv x := (Mext.exists_productClass_eq_centreClass x).choose
  mul_assoc := Mext.productClass_assoc
  one_mul := Mext.centreClass_productClass
  mul_one := Mext.productClass_centreClass
  inv_mul_cancel x := (Mext.exists_productClass_eq_centreClass x).choose_spec
  mul_comm := Mext.productClass_comm

end TensorCat

end
