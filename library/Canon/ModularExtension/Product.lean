import Canon.Lemmas.CategoryTheory.ConstMonoidal
import Canon.ModularExtension.Basic
import Canon.TensorCat.Condensable
import Canon.TensorCat.Deligne
import Canon.TensorCat.LocalModule.Braided
import Canon.TensorCat.ProdBraided

/-!
# The product of modular extensions over super vector spaces

Let `B` be a braided category whose Müger centre is the category of super vector spaces, with
transparent fermion `ψ`, and let `f` be the fermion of `sVec`.  A modular extension `(M, ι)` of
`B` and a modular extension `(K, ι')` of `sVec` have a product, again a modular extension of
`B`: in the Deligne product `M ⊠ K` the object `𝟙 ⊕ (ι ψ ⊠ ι' f)` is a condensable algebra
`A`, the diagonal fermion being a boson; the product is the category of local `A`-modules in
`M ⊠ K`, in which `B` is embedded by `c ↦ (ι c ⊠ 𝟙) ⊗ A`.  For `B = sVec` this is the
multiplication of modular extensions of `sVec`, and in general it is the action of the
modular extensions of `sVec` on those of `B`.

The product is given here as a relation between three modular extensions: neither a Deligne
product nor a unitary structure on a category of local modules is constructed.

## Main definitions

* `TensorCat.IsDiagonalCondensation ι ι' j ψ`: the braided category `Z` with the functor
  `j : B ⥤ Z` is the category of local modules over the algebra `𝟙 ⊕ (ι ψ ⊠ ι' f)` in a
  Deligne product of `M` and `K`, with `B` embedded by free modules.
* `TensorCat.IsProductOverSVec E₁ E₂ E₃`: the modular extension `E₃` of `B` is a product of
  the modular extension `E₁` of `B` and the modular extension `E₂` of `sVec`.
-/

universe u u₁ u₂ u₃

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

variable {B : Type u} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

section Unbundled

variable {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {K : Type u₂} [Category.{0} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [BraidedCategory K]
  {Z : Type u₃} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]

open MonObj in
/-- The braided category `Z` with the monoidal functor `j : B ⥤ Z` is obtained from the braided
category `M` with the monoidal functor `ι : B ⥤ M` and the braided category `K` with the
functor `ι' : sVec ⥤ K` by Deligne product followed by condensation of the diagonal object
`X = ι ψ ⊠ ι' f`, where `ψ` is an object of `B` and `f` is the fermion of `sVec`.  That is,
there are

* a Deligne product `P` of `M` and `K`: a braided `ℂ`-linear monoidal category with bilinear
  tensor product and a monoidal functor `T : M × K ⥤ P`, braided for the product braiding,
  that exhibits `P` as the Deligne product of the linear categories `M` and `K`; moreover `P`
  has coequalizers and its tensor product preserves them in each variable;
* a condensable algebra `A` in `P` that is the algebra `𝟙 ⊕ X` for `X = T (ι ψ, ι' f)`: its
  underlying object is a direct sum of the unit object and `X`, its unit is the inclusion of
  the summand `𝟙`, and its multiplication on `X ⊗ X` is an isomorphism `X ⊗ X ≅ 𝟙` followed by
  the unit;
* a `ℂ`-linear braided monoidal equivalence `H` from `Z` to the category of local `A`-modules
  in `P` under which `j` becomes the free module functor `c ↦ T (ι c, 𝟙) ⊗ A`: there is a
  monoidal natural transformation `u` from `c ↦ T (ι c, 𝟙)` to the underlying object of
  `H (j c)` such that the module map `T (ι c, 𝟙) ⊗ A ⟶ H (j c)` induced by `u` is an
  isomorphism for every `c`. -/
def IsDiagonalCondensation (ι : B ⥤ M) [ι.Monoidal] (ι' : SVec.1 ⥤ K) (j : B ⥤ Z)
    [j.Monoidal] (ψ : B) : Prop :=
  ∃ (P : Type (max u₁ u₂)) (_ : Category.{0} P) (_ : Preadditive P) (_ : Linear ℂ P)
    (_ : MonoidalCategory P) (_ : BraidedCategory P) (_ : MonoidalPreadditive P)
    (_ : MonoidalLinear ℂ P) (_ : HasCoequalizers P)
    (_ : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
    (_ : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X))
    (T : M × K ⥤ P) (_ : T.Monoidal),
    IsDeligneProduct ℂ T ∧ IsProdBraided T ∧
    ∃ (A : P) (_ : MonObj A) (_ : IsCommMonObj A),
      IsCondensable ℂ A ∧
      (∃ (b : BinaryBicone (𝟙_ P) (T.obj (ι.obj ψ, ι'.obj SVec.fermion))) (e : A ≅ b.pt),
        Nonempty b.IsBilimit ∧ η[A] ≫ e.hom = b.inl ∧
        ∃ φ : T.obj (ι.obj ψ, ι'.obj SVec.fermion) ⊗ T.obj (ι.obj ψ, ι'.obj SVec.fermion) ≅ 𝟙_ P,
          ((b.inr ≫ e.inv) ⊗ₘ (b.inr ≫ e.inv)) ≫ μ[A] = φ.hom ≫ η[A]) ∧
      ∃ (H : Z ⥤ LocalMod A) (_ : H.Braided),
        H.IsEquivalence ∧ H.Additive ∧ H.Linear ℂ ∧
        letI := Functor.constUnitMonoidalB B (D := K)
        ∃ u : Functor.prod' ι ((Functor.const B).obj (𝟙_ K)) ⋙ T ⟶
            j ⋙ H ⋙ LocalMod.forget A,
          NatTrans.IsMonoidal u ∧ ∀ c : B, IsIso (u.app c ▷ A ≫ ((j ⋙ H).obj c).act)

end Unbundled

/-- The modular extension `E₃` of the braided category `B` is a product over `sVec` of the
modular extension `E₁` of `B` and the modular extension `E₂` of `sVec`: the Deligne product
of `E₁` and `E₂` followed by condensation of the diagonal fermion.  Write `(M, ι)`, `(K, ι')`
and `(Z, j)` for `E₁`, `E₂` and `E₃`.  There are

* a braided full embedding `η : sVec ⥤ B` (`ℂ`-linear, full and faithful) whose essential
  image is the Müger centre of `B`, so that `B` is a non-degenerate braided category over
  `sVec`, with transparent fermion `ψ = η f`, where `f` is the fermion of `sVec`;
* a Deligne product `P` of `M` and `K`, with product functor `T : M × K ⥤ P`;
* the condensable algebra `A = 𝟙 ⊕ X` in `P` for the diagonal fermion `X = T (ι ψ, ι' f)`,
  with unit the inclusion of `𝟙` and multiplication `X ⊗ X ≅ 𝟙`;
* a `ℂ`-linear braided monoidal equivalence from `Z` to the category of local `A`-modules in
  `P` under which `j` becomes the free module functor `c ↦ T (ι c, 𝟙) ⊗ A`;

the last three as in `TensorCat.IsDiagonalCondensation ι ι' j ψ`.

The isomorphism `X ⊗ X ≅ 𝟙` is determined up to a scalar, and all choices give isomorphic
algebras.  A braided monoidal equivalence between unitary fusion categories is monoidally
isomorphic to a unitary one.  The `Hom` sets of all categories lie in the universe of those
of `sVec`.

Convention: the source's product over a symmetric fusion category `E`, in the case `E = D = sVec`: `L_E` is `𝟙 ⊕ f ⊠ f` with multiplication `f ⊠ f ⊗ f ⊠ f ≅ 𝟙`, `C ⊠_E E` is identified with `C` by free modules, and the equivalence with the local modules is not asked to be unitary (they carry no dagger).

See more: lan-kong-wen-modular-extensions p.23
See more: lan-kong-wen-modular-extensions p.15 -/
def IsProductOverSVec (E₁ : ModularExtension B) (E₂ : ModularExtension SVec.1)
    (E₃ : ModularExtension B) : Prop :=
  ∃ (η : SVec.1 ⥤ B) (_ : η.Braided),
    η.Additive ∧ η.Linear ℂ ∧ η.Full ∧ η.Faithful ∧ mugerCenter B = η.essImage ∧
      IsDiagonalCondensation E₁.ι E₂.ι E₃.ι (η.obj SVec.fermion)

end TensorCat
