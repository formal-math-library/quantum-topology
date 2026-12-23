import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.Data.Complex.Basic

/-!
# Equivalence of extensions of a braided category

An extension of a braided category `B` is a braided category `M` with a braided functor
`ι : B ⥤ M`.  Two extensions `(M, ι)` and `(N, ι')` of `B` are equivalent when a braided
monoidal equivalence from `M` to `N` carries `ι` to `ι'`, up to a monoidal natural
isomorphism.  No unitary structure enters: this is the relation that compares the
non-degenerate extensions of a braided fusion category, its minimal extensions without
unitary structure.  For modular extensions, which are unitary, Lan, Kong and Wen ask the
equivalence to be unitary as well; that finer relation is
`TensorCat.ModularExtension.Equivalent`.

## Main definitions

* `TensorCat.IsEquivalentExtension ι ι'`: the braided functors `ι : B ⥤ M` and `ι' : B ⥤ N`
  are equivalent extensions of `B`.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- Two braided monoidal functors `ι : B ⥤ M` and `ι' : B ⥤ N` into braided `ℂ`-linear
monoidal categories, seen as extensions `(M, ι)` and `(N, ι')` of the braided category `B`,
are equivalent when there is a braided monoidal equivalence `F : M ⥤ N` that carries `ι` to
`ι'`: a `ℂ`-linear braided monoidal functor that is an equivalence of categories, together
with a monoidal natural isomorphism between the functors `ι ⋙ F` and `ι'`.  The categories
carry no dagger and `F` is not asked to be unitary: this is the relation between extensions
without unitary structure, such as the non-degenerate extensions of a braided fusion
category.  Between modular extensions it follows from `TensorCat.ModularExtension.Equivalent`,
which asks in addition that the equivalence be unitary; the converse is not claimed.

Convention: the relation is stated for extensions without unitary structure (the non-degenerate extensions of Remark 4.2), so the equivalence `F` is `ℂ`-linear and braided but not unitary, and `ι ⋙ F ≅ ι'` is a monoidal natural isomorphism; the two functors need not be minimal extensions.

See more: lan-kong-wen-modular-extensions p.14
See more: standard textbooks
See more: jones-morrison-nikshych-rowell-g-crossed p.2 -/
def IsEquivalentExtension {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]
    [BraidedCategory B] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
    [MonoidalCategory M] [BraidedCategory M] {N : Type u₃} [Category.{v₃} N] [Preadditive N]
    [Linear ℂ N] [MonoidalCategory N] [BraidedCategory N] (ι : B ⥤ M) [ι.Braided]
    (ι' : B ⥤ N) [ι'.Braided] : Prop :=
  ∃ (F : M ⥤ N) (_ : F.Braided), F.IsEquivalence ∧ F.Additive ∧ F.Linear ℂ ∧
    ∃ e : ι ⋙ F ≅ ι', NatTrans.IsMonoidal e.hom

end TensorCat
