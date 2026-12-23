import Canon.ModularExtension.Product

/-!
# The relative product over super vector spaces of extensions without unitary structure

Let `B` be a braided category whose Müger centre is a copy of `sVec`, with transparent fermion
`ψ`.  An extension `(M, ι)` of `B` and an extension `(N, κ)` of `sVec` have a relative product
over `sVec`: the category of local modules over the algebra `𝟙 ⊕ (ι ψ ⊠ κ f)` in the Deligne
product `M ⊠ N`, in which `B` is embedded by `X ↦ (ι X ⊠ 𝟙) ⊗ A`.  Neither unitary nor
spherical structure enters.

## Main definition

* `TensorCat.IsRelativeProductOverSVec ι κ j`: the extension `(Z, j)` of `B` is a relative
  product over `sVec` of the extensions `(M, ι)` and `(N, κ)`.
-/

universe u u₁ u₂ u₃

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The extension `(Z, j)` of the braided category `B` is a relative product over `sVec` of the
extension `(M, ι)` of `B` and the extension `(N, κ)` of `sVec`.  Here `ι` and `κ` are
`ℂ`-linear braided full embeddings, so that `κ f` is the fermion of `sVec` inside `N`, and `j`
is braided.  The relation says that there are

* a `ℂ`-linear braided full embedding `η : sVec ⥤ B` whose essential image is the Müger centre
  of `B`, with fermion `ψ = η f` for the odd line `f` of `sVec`;
* a Deligne product of `M` and `N` with product functor `T`, in it a connected étale algebra
  `A` on the direct sum of `𝟙` and `X = T (ι ψ, κ f)`, with unit the inclusion of `𝟙` and
  multiplication on `X ⊗ X` an isomorphism onto the unit;
* a `ℂ`-linear braided equivalence of `Z` with the category of local `A`-modules under which
  `j` becomes the free module functor `X ↦ T (ι X, 𝟙) ⊗ A`

(the last two are `TensorCat.IsDiagonalCondensation ι κ j ψ`).  The categories carry no dagger,
twist or spherical structure; between unitary modular extensions the relation is
`TensorCat.IsProductOverSVec`.

Convention: the source's product for `D = E = sVec`, so `C ⊠_E D` is `C` and its embedding is the free module functor; that `j` is then a full embedding is proved, not assumed. A relation, as products and local modules are fixed up to equivalence; `Hom` sets share the universe of those of `sVec`.

See more: lan-kong-wen-modular-extensions p.15
See more: lan-kong-wen-modular-extensions p.23 -/
def IsRelativeProductOverSVec {B : Type u} [Category.{0} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B]
    {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
    [BraidedCategory M]
    {N : Type u₂} [Category.{0} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
    [BraidedCategory N]
    {Z : Type u₃} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
    [BraidedCategory Z]
    (ι : B ⥤ M) [ι.Braided] [ι.Additive] [ι.Linear ℂ] [ι.Full] [ι.Faithful]
    (κ : SVec.1 ⥤ N) [κ.Braided] [κ.Additive] [κ.Linear ℂ] [κ.Full] [κ.Faithful]
    (j : B ⥤ Z) [j.Braided] : Prop :=
  ∃ (η : SVec.1 ⥤ B) (_ : η.Braided),
    η.Additive ∧ η.Linear ℂ ∧ η.Full ∧ η.Faithful ∧ mugerCenter B = η.essImage ∧
      IsDiagonalCondensation ι κ j (η.obj SVec.fermion)

end TensorCat
