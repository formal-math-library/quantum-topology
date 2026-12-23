import Canon.ModularExtension.EquivalentExtension
import Canon.ModularExtension.Product
import Canon.TensorCat.DrinfeldCenter.Embedding
import Canon.TensorCat.Witt
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The group of modular extensions of super vector spaces and its torsors: statement

The modular extensions of `sVec` form, under the product of modular extensions, a cyclic group
of order sixteen, with the Drinfeld centre of `sVec` as unit; taking Witt classes embeds this
group in the Witt group; and the modular extensions of a super-modular category, if there are
any, form a torsor for this group.
-/

universe u u₁

namespace TensorCat

open CategoryTheory

/-- **`Mext(sVec) ≅ ℤ/16` and `Mext(B)` is a torsor for `Mext(sVec)`** (Lan–Kong–Wen,
Theorems 1.1, 4.26 and 5.4).  Any two modular extensions of `sVec` have a product, Deligne
product followed by condensation of the diagonal fermion, which is again a modular extension
of `sVec`; and the set `Mext(sVec)` of classes of unitary minimal modular extensions of `sVec`
has a group structure in which the product of two classes is the class of every product of
representatives.  With the additive and linear structure that the Drinfeld centre of `sVec`
inherits from `sVec`, some modular extension of `sVec` is equivalent, as an extension of
`sVec`, to the Drinfeld centre with its canonical embedding `ι₀`, and the class of every such
extension is the unit of the group.
The group is cyclic of order sixteen, and taking Witt classes is an injective homomorphism
from it to the Witt group: two modular extensions of `sVec` have the same class exactly when
they are Witt equivalent, and a product of two modular extensions is Witt equivalent to their
Deligne product.  For every
super-modular category `B`, with ribbon structure `θ`, that has a modular extension, a
modular extension of `B` and one
of `sVec` have a product, again a modular extension of `B`; on classes this is an action of
the group `Mext(sVec)` on `Mext(B)`, and for each ordered pair of elements of `Mext(B)`
exactly one element of `Mext(sVec)` carries the first to the second.

Catalogue: qt-thm-mext-svec-is-z16-and-mext-is-a-torsor

First proved or stated (we believe): Lan, Kong, Wen (2016), Modular extensions of unitary braided fusion categories and 2+1D topological/SPT orders with symmetries.
See more: lan-kong-wen-modular-extensions p.22

Convention: the group is stated with its identity element, the class of the modular extensions equivalent as extensions to `(Z(sVec), ι₀)`, and with the Witt classes of the source's Theorem 4.26: classes embed in the Witt group, and a product of two is Witt equivalent to their Deligne product. -/
theorem mext_sVec_group_and_torsor :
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
          ∀ x y : Mext B, ∃! g : Mext SVec.1, g • x = y := sorry

end TensorCat
