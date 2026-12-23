/-
Proof that the central charge classifies the modular extensions of super vector spaces.
-/
import Canon.ModularExtension.CentralCharge.Statements
import Canon.Lemmas.ModularExtension.Sixteen.Assembly
import Canon.Lemmas.ModularExtension.Sixteen.CentralChargeOfInvariant
import Canon.Lemmas.ModularExtension.Sixteen.Classification
import Canon.Lemmas.ModularExtension.Sixteen.InvariantTransport
import Canon.Lemmas.ModularExtension.Sixteen.ProductExists
import Canon.Lemmas.ModularExtension.Sixteen.ProductInvariant
import Canon.Lemmas.ModularExtension.Sixteen.SphericalOfType
import Canon.Lemmas.ModularExtension.Sixteen.SphericalTransport
import Canon.Lemmas.ModularExtension.Sixteen.StandardClass

/-!
# The central charge of the modular extensions of super vector spaces: proof

The theorem `TensorCat.mext_sVec_addEquiv_additiveCentralCharge_proved` is assembled by
`TensorCat.Sixteen.Interface.assembly` from the lemmas of
`Canon/Lemmas/ModularExtension/Sixteen/`.  Its one tool is the braiding invariant of an
extension `ι` of the super vector spaces (`TensorCat.Sixteen.IsInvariant`): a complex number `ξ`
read off the braiding of an object that braids with the fermion by `-1`, with itself, which no
choice of a unitary or a spherical structure enters.

* A minimal extension has exactly one invariant, and it is a sixteenth root of unity; an
  equivalence of extensions preserves it.
* A minimal extension with invariant `ξ` is of type `ξ` (`TensorCat.Sixteen.HasType`): it is
  described by the F- and R-symbols of a standard form, Ising for `ξ ^ 8 = -1` and pointed
  on `ℤ/4` or `ℤ/2 × ℤ/2` for `ξ ^ 8 = 1`.  For each of the sixteen values a unitary modular
  extension `TensorCat.Sixteen.std ξ` of that type is built from matrices; two extensions of
  one type are equivalent, and two modular extensions of one type have the same class.
* An extension of type `ξ` has a positive spherical structure, and for every positive spherical
  structure its central charge is `ξ`.
* Two modular extensions have a product, the local modules over `𝟙 ⊕ ψ ⊠ ψ` in a Deligne
  product, and the invariant of a product is the product of the invariants.

So the class of a modular extension is determined by its invariant, the sixteen values occur,
and the group law of `(1/2)ℤ/8ℤ` is carried to `Mext(sVec)` along the central charge.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace TensorCat

open CategoryTheory

/-- **The central charge classifies the modular extensions of `sVec`** (Lan–Kong–Wen, after
Theorem 4.26; Kitaev's sixteen-fold way): a minimal extension of the super vector spaces is
equivalent to a modular extension and has a positive spherical structure with modular twist,
the classes in `Mext(sVec)` are the classes of equivalence of extensions, and the additive
central charge is an isomorphism of groups from `Mext(sVec)`, with the sum of two classes the
class of every product of representatives, onto the sixteen multiples of `1/2` in `ℚ/8ℤ`.

Route: the source gives no argument of its own. It quotes the list of the sixteen modular extensions
([Kit1], [DGNO2]; its Theorem 4.25), that they are pairwise inequivalent as non-degenerate braided
fusion categories and lie in sixteen Witt classes ([DGNO2], [DMNO]), that a product over `sVec` is
Witt equivalent to the Deligne product, so that taking Witt classes is an isomorphism of
`Mext(sVec)` onto the subgroup `ℤ/16` of the Witt group ([DGNO2], [DMNO], [DNO]; its Theorem 4.26),
that the central charge is a root of unity, and that it is multiplicative for Deligne products and
defines a homomorphism on the Witt group ([DMNO]).

Departures: none of these is quoted, the Witt group is not used, and no Frobenius–Perron dimension
is counted. All of them are replaced by one invariant of an extension `ι`, the number `ξ` of
`TensorCat.Sixteen.IsInvariant`, which is defined from the braiding alone. The list of Theorem 4.25
is replaced by: `TensorCat.IsMinimalExtension.exists_isInvariant` and
`TensorCat.IsMinimalExtension.isInvariant_unique` (a minimal extension has exactly one invariant;
this rests on the dichotomy `TensorCat.IsMinimalExtension.exists_ising_or_pointed`),
`TensorCat.IsMinimalExtension.pow_sixteen_of_isInvariant` (it is a sixteenth root of unity, in place
of the quoted fact that the central charge is a root of unity),
`TensorCat.IsMinimalExtension.hasType` (the F- and R-symbols of an extension with invariant `ξ` can
be brought to the standard form of type `ξ`; this replaces [DGNO2, Prop. B.5, Cor. B.12, B.13] and
the classification of pointed braided categories by metric groups), the sixteen extensions
`TensorCat.Sixteen.std` with `TensorCat.Sixteen.hasType_std` and
`TensorCat.Sixteen.HasType.isInvariant` (built as matrix models of the standard symbols, with their
unitary structure, in place of the quoted Ising categories and categories of metric groups),
`TensorCat.IsMinimalExtension.isEquivalentExtension_std` (an extension with invariant `ξ` is
equivalent to `std ξ`, through `TensorCat.Sixteen.HasType.isEquivalentExtension`), and
`TensorCat.Sixteen.HasType.mk_eq_mk` (two modular extensions of one type have the same class: the
equivalence can be made unitary). That the sixteen extensions are pairwise inequivalent, with or
without unitary structure, is `TensorCat.Sixteen.IsInvariant.of_isEquivalentExtension` (the
invariant is preserved by equivalences of extensions), in place of the sixteen Witt classes. The
positive spherical structure, which the source takes from unitarity, is
`TensorCat.Sixteen.HasType.exists_isPositiveSpherical`, carried to any choice of duals by
`TensorCat.exists_isPositiveSpherical_isModular_of_rightRigid`; that the multiplicative central
charge is the invariant is `TensorCat.IsMinimalExtension.centralCharge_eq_of_isInvariant`. Theorem
4.26 and the multiplicativity of the central charge from [DMNO] are replaced by
`TensorCat.Sixteen.exists_isProductOverSVec` (two modular extensions have a product: the local
modules over the algebra `𝟙 ⊕ ψ ⊠ ψ` of a Deligne product, which exists by
`TensorCat.Sixteen.HasType.exists_deligneProduct`, form a minimal extension by
`TensorCat.Sixteen.isMinimalExtension_freeFunctor_diagonal`) and
`TensorCat.Sixteen.isInvariant_mul_of_isProductOverSVec` (the invariant of a product is the product
of the invariants, from the trace formula
`TensorCat.IsMinimalExtension.selfBraidingTrace_add_eq_mul_sqrt` for the braiding of an odd object
with itself, instead of the invariance of the central charge under Witt equivalence). The statement
is then assembled in `TensorCat.Sixteen.Interface.assembly`: the group law of `Mext(sVec)` is the
one carried from `(1/2)ℤ/8ℤ` along the bijection given by the invariant. -/
theorem mext_sVec_addEquiv_additiveCentralCharge_proved :
    (∀ (M : Type 1) [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
        [BraidedCategory M] (ι : SVec.1 ⥤ M) [ι.Braided], IsMinimalExtension ι →
      (∃ E : ModularExtension SVec.1, IsEquivalentExtension E.ι ι) ∧
        ∀ [RightRigidCategory M], ∃ _ : PivotalCategoryB M,
          IsPositiveSpherical maxCyclotomicReal.toReal M ∧ IsModular ℂ (pivotalTwist M
            pivotalIso pivotalIso_naturality)) ∧
    (∀ E₁ E₂ : ModularExtension SVec.1, IsEquivalentExtension E₁.ι E₂.ι ↔
      (Quot.mk _ E₁ : Mext SVec.1) = Quot.mk _ E₂) ∧
    ∃ (_ : AddGroup (Mext SVec.1))
      (c : Mext SVec.1 ≃+ AddSubgroup.zmultiples (((1 / 2 : ℚ) : ℚ) : AddCircle (8 : ℚ))),
      (∀ E₁ E₂ : ModularExtension SVec.1, ∃ E₃ : ModularExtension SVec.1,
        IsProductOverSVec E₁ E₂ E₃) ∧
      (∀ (x y : Mext SVec.1) (E₁ E₂ E₃ : ModularExtension SVec.1), Quot.mk _ E₁ = x →
        Quot.mk _ E₂ = y → IsProductOverSVec E₁ E₂ E₃ → x + y = Quot.mk _ E₃) ∧
      ∀ (M : Type 1) [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
        [BraidedCategory M] (ι : SVec.1 ⥤ M) [ι.Braided] [RightRigidCategory M]
        [PivotalCategoryB M] (E : ModularExtension SVec.1), IsMinimalExtension ι →
        IsPositiveSpherical maxCyclotomicReal.toReal M → IsEquivalentExtension E.ι ι →
        (c (Quot.mk _ E) : AddCircle (8 : ℚ)) = additiveCentralCharge (pivotalTwist M
          pivotalIso pivotalIso_naturality) ∧
          ∀ q : ℚ, additiveCentralCharge (pivotalTwist M
            pivotalIso pivotalIso_naturality) = (q : AddCircle (8 : ℚ)) →
            centralCharge (RingHom.id ℂ) (pivotalTwist M pivotalIso pivotalIso_naturality) =
              Complex.exp (2 * Real.pi * Complex.I * q / 8) :=
  Sixteen.Interface.assembly
    { exists_inv := fun _ _ hι => hι.exists_isInvariant
      inv_unique := fun _ _ hι _ _ hξ hξ' => hι.isInvariant_unique hξ hξ'
      inv_pow := fun _ _ hι _ hξ => hι.pow_sixteen_of_isInvariant hξ
      inv_of_equiv := fun _ _ _ _ _ _ _ _ _ _ _ h _ hξ => hξ.of_isEquivalentExtension h
      std := Sixteen.std
      inv_std := fun ξ => (Sixteen.hasType_std ξ).isInvariant
      equiv_std := fun _ _ hι ξ hξ => hι.isEquivalentExtension_std ξ hξ
      mk_eq_std := fun E ξ hξ =>
        (E.isMinimalExtension.hasType hξ).mk_eq_mk (Sixteen.hasType_std ξ)
      spherical := fun ι _ hι r => by
        obtain ⟨ξ, hξ⟩ := hι.exists_isInvariant
        obtain ⟨r₀, P₀, h₀⟩ := (hι.hasType hξ).exists_isPositiveSpherical hι
        obtain ⟨P, hP, hmod, -⟩ :=
          exists_isPositiveSpherical_isModular_of_rightRigid hι.hasTrivialMugerCenter r₀ P₀ h₀ r
        exact ⟨P, hP, hmod⟩
      centralCharge_eq := fun _ _ _ _ hι hpos _ hξ => hι.centralCharge_eq_of_isInvariant hpos hξ
      prod_inv := fun _ _ _ h _ _ h₁ h₂ => Sixteen.isInvariant_mul_of_isProductOverSVec h h₁ h₂
      prod_exists := Sixteen.exists_isProductOverSVec }

end TensorCat
