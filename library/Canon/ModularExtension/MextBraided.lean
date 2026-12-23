import Canon.ModularExtension.Basic
import Canon.ModularExtension.EquivalentExtension

/-!
# Modular extensions up to braided equivalence

Two modular extensions `(M, ι)` and `(M', ι')` of a braided category `B` are equivalent when a
braided monoidal equivalence `F : M ⥤ M'` carries `ι` to `ι'`, up to a monoidal natural
isomorphism `ι ⋙ F ≅ ι'`. The classes of modular extensions for this relation form the set
`Mext(B)`.

* `TensorCat.MextBraided B`: the set of classes of the (unitary, minimal) modular extensions
  of `B`.
* `TensorCat.MextBraided.mk E`: the class of the modular extension `E`.

The relation is `TensorCat.IsEquivalentExtension`; the quotient by the finer relation that asks
the equivalence to be unitary is `TensorCat.Mext`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The set `Mext(B)` of the unitary minimal modular extensions of `B` up to equivalence: the
quotient of the type `TensorCat.ModularExtension B` of the pairs `(M, ι)`, where `M` is a unitary
modular category and `ι : B ⥤ M` a braided full embedding that is a minimal extension, by the
relation that makes `(M, ι)` and `(M', ι')` equivalent when there are a braided monoidal
equivalence `F : M ⥤ M'` and a monoidal natural isomorphism `ι ⋙ F ≅ ι'`. The relation is
`TensorCat.IsEquivalentExtension`; the quotient by the unitary equivalences is `TensorCat.Mext`.

See more: standard textbooks
Convention: `B` may be any braided `ℂ`-linear monoidal category, a unitary premodular category in the source; every extension `(M, ι)` is unitary (`M` is a unitary modular category), in the universes of `B`; the equivalence `F` is `ℂ`-linear and, as in the source, is not asked to be unitary. -/
def MextBraided (B : Type u) [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B] : Type (max (u + 1) (v + 1)) :=
  Quot fun E₁ E₂ : ModularExtension B => IsEquivalentExtension E₁.ι E₂.ι

/-- The class in `MextBraided B` of a modular extension of `B`. -/
def MextBraided.mk {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] (E : ModularExtension B) : MextBraided B :=
  Quot.mk _ E

end TensorCat
