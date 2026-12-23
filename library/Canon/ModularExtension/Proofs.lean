/-
Proof that a super-modular category with a modular extension has exactly sixteen of them.
-/
import Canon.Lemmas.ModularExtension.Mext.Card
import Canon.Lemmas.ModularExtension.Mext.ChargeEquivalence
import Canon.Lemmas.ModularExtension.Mext.ChargeRatio
import Canon.Lemmas.ModularExtension.Mext.StepIsing
import Canon.ModularExtension.Statements

/-!
# Sixteen modular extensions once one exists: proof

The classes of modular extensions of a super-modular category `B` are counted by the
multiplicative central charge `TensorCat.ModularExtension.charge` of an extension, the central
charge of its carrier for the ribbon structure of positive dimensions.

* Equivalent extensions have the same charge.
* There is a primitive sixteenth root of unity `ζ` such that every extension `E` has an
  extension of charge `ζ` times that of `E`: the Deligne product of `E` with an Ising
  extension of the super vector spaces, condensed along the diagonal fermion.
* The quotient of the charges of two extensions `E` and `E'` is a sixteenth root of unity: it
  is the central charge of the product `P` of the carrier of `E` with the reverse braiding and
  the carrier of `E'`, and the commutant of `P` in the Drinfeld centre of the modules over the
  canonical algebra of `B` in `P` is a minimal extension of the super vector spaces with the
  inverse central charge.
* Two extensions with the same charge are equivalent: that minimal extension of the super
  vector spaces then has a boson, and the tensor product with the boson carries one copy of
  the two carriers in the modules over the canonical algebra to the other.

So the charge is injective on the classes, and its values are the sixteen products of one of
them with the sixteenth roots of unity.
-/

universe v u

namespace TensorCat

open CategoryTheory

/-- **Sixteen minimal modular extensions once one exists** (Rowell–Wang, §7.1.2).  Let `B`
be a super-modular category: a unitary pre-modular category, with its ribbon structure `θ` of
positive dimensions, whose Müger centre is braided equivalent to the category of super vector
spaces.  If `B` has a unitary minimal modular extension, then the set `Mext B` of its unitary
minimal modular extensions, taken up to equivalence of extensions, has exactly sixteen
elements.

Route: the source gives no argument: it quotes Lan–Kong–Wen, where the modular extensions of `B`
form a torsor (Theorem 5.4) for the group of the modular extensions of the super vector spaces, a
cyclic group of order sixteen (Theorem 4.26). Departures: neither the group nor its action is
constructed; the classes are counted by the multiplicative central charge of an extension,
`TensorCat.ModularExtension.charge`, through the counting lemma
`TensorCat.Mext.card_eq_sixteen_of_charge`. The charge is the same for equivalent extensions
(`TensorCat.ModularExtension.charge_eq_of_isEquivalentExtension`). The action of a generator of the
cyclic group (Prop. 4.14, Remark 4.19) is replaced by
`TensorCat.ModularExtension.exists_charge_eq_mul`: the product of an extension with an Ising
extension of the super vector spaces (`TensorCat.Mext.exists_isingModel`), condensed along the
diagonal fermion, is an extension whose charge is multiplied by a primitive sixteenth root of unity.
The map of Lemma 5.1, which sends two extensions `M`, `N` to the local modules over the canonical
algebra `L_C` in a product of `M` and `N`, an extension of the super vector spaces, is replaced by
`TensorCat.ModularExtension.charge_div_charge_pow_sixteen`: the commutant of the product of `M` with
the reverse braiding and `N` in the Drinfeld centre of the modules over the canonical algebra is a
minimal extension of the super vector spaces, so the quotient of the two charges is a sixteenth root
of unity, the classification (Theorems 4.25 and 4.26, after Kitaev and
Drinfeld–Gelaki–Nikshych–Ostrik) entering only through the central charge
(`TensorCat.IsMinimalExtension.centralCharge_pow_sixteen`). Freeness and transitivity (Theorem 5.4,
by Lemmas 4.18 and 5.3, Eq. (4.2) and [FFRS, Thm. 5.20]) are replaced by
`TensorCat.ModularExtension.mk_eq_mk_of_charge_eq`: when the two charges agree, that extension of
the super vector spaces has a boson, and the tensor product with it gives a braided equivalence
between `M` and `N` under `B`. -/
theorem card_mext_eq_sixteen_of_nonempty_proved {B : Type u} [Category.{v} B] [Preadditive B]
    [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B] [RightRigidCategory B]
    [IsFusion ℂ B] [DaggerCategory B] [IsUnitaryBraidedFusion B] (θ : 𝟭 B ≅ 𝟭 B)
    (hB : IsSuperModular B θ) (h : Nonempty (ModularExtension B)) :
    Nat.card (Mext B) = 16 := by
  obtain ⟨ζ, hζ, h2⟩ := ModularExtension.exists_charge_eq_mul θ hB
  exact Mext.card_eq_sixteen_of_charge ModularExtension.charge hζ
    (fun _ _ => ModularExtension.charge_eq_of_isEquivalentExtension) h2
    (ModularExtension.charge_div_charge_pow_sixteen θ hB)
    (ModularExtension.mk_eq_mk_of_charge_eq θ hB) h

end TensorCat
