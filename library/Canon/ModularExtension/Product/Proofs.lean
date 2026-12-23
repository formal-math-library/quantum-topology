/-
Proof that the modular extensions of super vector spaces form a cyclic group of order sixteen
and that the modular extensions of a super-modular category form a torsor for it.
-/
import Canon.Lemmas.ModularExtension.Mext.ProductCharge
import Canon.Lemmas.ModularExtension.Mext.ProductExists
import Canon.Lemmas.ModularExtension.Mext.Torsor
import Canon.Lemmas.ModularExtension.Sixteen.ClassGroup
import Canon.Lemmas.ModularExtension.Sixteen.ProductExists
import Canon.Lemmas.ModularExtension.Sixteen.WittCharge
import Canon.Lemmas.ModularExtension.Sixteen.WittProduct
import Canon.ModularExtension.Product.Statements

/-!
# The group of modular extensions of super vector spaces and its torsors: proof

The theorem `TensorCat.mext_sVec_group_and_torsor_proved` is assembled from the lemmas of
`Canon/Lemmas/ModularExtension/Sixteen/` and `Canon/Lemmas/ModularExtension/Mext/`.  Two
numbers carry the argument.

* A modular extension of the category `sVec` of super vector spaces has a braiding invariant
  `TensorCat.Sixteen.invariant`, a sixteenth root of unity.  It separates the classes, every
  sixteenth root of unity occurs, and the invariant of a product over `sVec` is the product of
  the invariants.  So the invariant is a bijection of `Mext(sVec)` onto the sixteenth roots of
  unity, and the group law is the one transported along it; the Drinfeld centre of `sVec` has
  invariant `1`.
* A modular extension of a braided fusion category has a multiplicative central charge
  `TensorCat.ModularExtension.charge`, the central charge of its carrier for the ribbon
  structure of positive dimensions; for an extension of `sVec` it is the invariant.  The charge
  depends only on the Witt class of the carrier, because it is a quotient of two
  Frobenius–Perron Gauss sums, which are multiplicative on Deligne products and positive on
  Drinfeld centres.  For a super-modular category `B` the charge separates the classes of
  `Mext B`, the quotient of two of its values is a sixteenth root of unity, and the charge of a
  product over `sVec` is the product of the charges.

Products over `sVec` exist: the product of two extensions is the category of local modules
over the algebra `𝟙 ⊕ (ι₁ ψ ⊠ ι₂ f)` of the Deligne product of the carriers.  For a
super-modular category the local modules are identified with the centralizer of the Deligne
product in the Drinfeld centre of the category of modules, taken with the reverse braiding,
which has a unitary model and whose central charge is that of the Deligne product.  The same
centralizer gives the Witt equivalence of a product of two extensions of `sVec` with their
Deligne product: the centre of the category of modules is a Deligne product of the Deligne
product and the centralizer.
-/

universe u u₁

namespace TensorCat

open CategoryTheory

/-- **`Mext(sVec) ≅ ℤ/16` and `Mext(B)` is a torsor for `Mext(sVec)`** (Lan–Kong–Wen,
Theorems 1.1, 4.26 and 5.4).  Any two modular extensions of `sVec` have a product over `sVec`,
and `Mext(sVec)` has a group structure in which the product of two classes is the class of
every product of representatives; its unit is the class of the extensions equivalent to the
Drinfeld centre of `sVec` with its canonical embedding, and it is cyclic of order sixteen.
Two modular extensions of `sVec` have the same class exactly when they are Witt equivalent,
and a product of two of them is Witt equivalent to their Deligne product.  For a
super-modular category `B` with a modular extension, products of a modular extension of `B`
with one of `sVec` exist and give an action of `Mext(sVec)` on `Mext(B)` for which each ordered
pair of elements of `Mext(B)` is related by exactly one element of the group.

Route: Theorem 1.1 of the source is its Theorem 4.20 (the group) and Theorem 5.4 (the torsor), and
Theorem 4.26 quotes Theorem 4.25 ([Kit1, DGNO2]) and [DGNO2, DMNO, DNO]. What stands for them:

* Products (Lemma 4.11): `TensorCat.Sixteen.exists_isProductOverSVec` and, for a super-modular
  category, `TensorCat.ModularExtension.exists_isProductOverSVec`, by the local modules over the
  algebra `𝟙 ⊕ (ι₁ ψ ⊠ ι₂ f)` of a Deligne product. Departure: the unitary modular structure of the
  local modules is not quoted; they are the centralizer of the Deligne product in the Drinfeld
  centre of the category of modules, with the reverse braiding
  (`TensorCat.LocalMod.isEquivalentExtension_freeFunctor_centralRevCentralizer`).
* The group (Theorem 4.20, from Propositions 4.13 and 4.14 and Corollaries 4.17 and 4.19):
  `TensorCat.Sixteen.classCommGroup`. Departure: the laws are not proved one by one. The braiding
  invariant `TensorCat.Sixteen.invariant`, a sixteenth root of unity, separates the classes
  (`TensorCat.Sixteen.mk_eq_mk_iff_invariant_eq`), takes all sixteen values
  (`TensorCat.Sixteen.invariant_std`) and is multiplicative on products
  (`TensorCat.Sixteen.invariant_eq_mul_of_isProductOverSVec`), so the law is carried along it.
* The unit (Example 4.7, Corollary 4.19):
  `TensorCat.Sixteen.exists_isEquivalentExtension_ofBraided_sVec` and
  `TensorCat.Sixteen.mk_eq_one_of_isEquivalentExtension_ofBraided`.
* The cyclic group of order sixteen (Theorems 4.25 and 4.26):
  `TensorCat.Sixteen.nonempty_mulEquiv_zmod_sixteen`. Departure: the classification is not quoted
  from [Kit1, DGNO2]; an extension with invariant `ξ` is equivalent to a standard one built from
  matrices (`TensorCat.IsMinimalExtension.isEquivalentExtension_std`). Nor is the image in the Witt
  group quoted from [DGNO2, DMNO, DNO]; that the group is cyclic is read off the invariant, a
  bijection onto the sixteenth roots of unity.
* Classes and Witt classes ([DGNO2, DMNO]):
  `TensorCat.ModularExtension.mk_eq_mk_iff_isWittEquivalent`. Departure: that the central charge is
  a Witt invariant is not quoted from [DMNO]; it is a quotient of two Frobenius-Perron Gauss sums
  (`TensorCat.centralCharge_eq_of_isWittEquivalent`).
* A product is Witt equivalent to the Deligne product ([DGNO2, DMNO]):
  `TensorCat.Sixteen.isWittEquivalent_of_isProductOverSVec`. Departure: this is not quoted either;
  it comes from Müger's factorization of the centre of the modules
  (`TensorCat.ProjMod.isDeligneProduct_central_prod_centralizer`).
* The torsor (Theorem 5.4, from Proposition 4.14 and Corollary 4.19 for the action, and from Lemmas
  4.18, 5.1 and 5.3, Eq. (4.2), [FFRS, Theorem 5.20] and [Ko, Remark 2.8]):
  `TensorCat.Mext.exists_mulAction_of_isProductOverSVec`. Departure: none of these is used; the laws
  of the action, freeness and transitivity are identities between central charges, which separate
  the classes (`TensorCat.ModularExtension.mk_eq_mk_of_charge_eq`), differ by sixteenth roots of
  unity (`TensorCat.ModularExtension.charge_div_charge_pow_sixteen`) and are multiplicative on
  products (`TensorCat.ModularExtension.charge_eq_mul_of_isProductOverSVec`). -/
theorem mext_sVec_group_and_torsor_proved :
    ∃ _ : Group (Mext SVec.1),
      (∀ E₁ E₂ : ModularExtension SVec.1, ∃ E₃ : ModularExtension SVec.1,
        IsProductOverSVec E₁ E₂ E₃) ∧
      (∀ (x y : Mext SVec.1) (E₁ E₂ E₃ : ModularExtension SVec.1), Quot.mk _ E₁ = x →
        Quot.mk _ E₂ = y → IsProductOverSVec E₁ E₂ E₃ → x * y = Quot.mk _ E₃) ∧
      (∃ (_ : Preadditive (DrinfeldCenter SVec.1)) (_ : Linear ℂ (DrinfeldCenter SVec.1)),
        DrinfeldCenter.IsInherited ℂ SVec.1 ∧
          (∃ E : ModularExtension SVec.1,
            IsEquivalentExtension (DrinfeldCenter.ofBraided SVec.1) E.ι) ∧
          ∀ E : ModularExtension SVec.1,
            IsEquivalentExtension (DrinfeldCenter.ofBraided SVec.1) E.ι →
              Quot.mk _ E = (1 : Mext SVec.1)) ∧
      Nonempty (Mext SVec.1 ≃* Multiplicative (ZMod 16)) ∧
      (∀ E E' : ModularExtension SVec.1,
        (Quot.mk _ E : Mext SVec.1) = Quot.mk _ E' ↔ IsWittEquivalent ℂ E.carrier E'.carrier) ∧
      (∀ E₁ E₂ E₃ : ModularExtension SVec.1, IsProductOverSVec E₁ E₂ E₃ →
        ∀ (P : Type u₁) [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
          [MonoidalPreadditive P] [MonoidalLinear ℂ P] [BraidedCategory P]
          (T : E₁.carrier × E₂.carrier ⥤ P) [T.Monoidal],
          IsDeligneProduct ℂ T → IsProdBraided T → IsWittEquivalent ℂ E₃.carrier P) ∧
      ∀ (B : Type u) [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
        [BraidedCategory B] [RightRigidCategory B] [IsFusion ℂ B] [DaggerCategory B]
        [IsUnitaryBraidedFusion B] (θ : 𝟭 B ≅ 𝟭 B),
        IsSuperModular B θ → Nonempty (ModularExtension B) →
        ∃ _ : MulAction (Mext SVec.1) (Mext B),
          (∀ (E₁ : ModularExtension B) (E₂ : ModularExtension SVec.1),
            ∃ E₃ : ModularExtension B, IsProductOverSVec E₁ E₂ E₃) ∧
          (∀ (g : Mext SVec.1) (x : Mext B) (E₁ : ModularExtension B) (E₂ : ModularExtension SVec.1)
            (E₃ : ModularExtension B), Quot.mk _ E₁ = x → Quot.mk _ E₂ = g →
            IsProductOverSVec E₁ E₂ E₃ → g • x = Quot.mk _ E₃) ∧
          ∀ x y : Mext B, ∃! g : Mext SVec.1, g • x = y := by
  refine ⟨Sixteen.classCommGroup.toGroup, Sixteen.exists_isProductOverSVec, ?_, ?_,
    Sixteen.nonempty_mulEquiv_zmod_sixteen, ModularExtension.mk_eq_mk_iff_isWittEquivalent,
    ?_, ?_⟩
  · -- the product of two classes is the class of a product of representatives
    rintro x y E₁ E₂ E₃ rfl rfl h
    exact Sixteen.mk_mul_mk_eq_of_isProductOverSVec h
  · -- the unit is the class of the Drinfeld centre
    exact ⟨inferInstance, inferInstance, DrinfeldCenter.isInherited ℂ SVec.1,
      Sixteen.exists_isEquivalentExtension_ofBraided_sVec,
      fun E h => Sixteen.mk_eq_one_of_isEquivalentExtension_ofBraided
        (DrinfeldCenter.isInherited ℂ SVec.1) E h⟩
  · -- a product is Witt equivalent to the Deligne product
    intro E₁ E₂ E₃ h P _ _ _ _ _ _ _ T _ hT hb
    exact Sixteen.isWittEquivalent_of_isProductOverSVec h T hT hb
  · -- the torsor, from the charge
    intro B _ _ _ _ _ _ _ _ _ θ hB _
    obtain ⟨act, hsmul, htorsor⟩ := Mext.exists_mulAction_of_isProductOverSVec hB
      (ModularExtension.exists_isProductOverSVec hB)
      ModularExtension.charge_eq_mul_of_isProductOverSVec
    exact ⟨act, ModularExtension.exists_isProductOverSVec hB, hsmul, htorsor⟩

end TensorCat
