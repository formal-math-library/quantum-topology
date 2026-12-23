import Canon.Other.Proofs.Category.Fusion.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braided fusion categories, bundled

A braided fusion category is a fusion category with a braiding. The bundled notion serves to speak
of the collection of all braided fusion categories over a field.
-/

universe w v u

namespace Canon

open CategoryTheory

/-- A braided fusion category over `k`, bundled with all of its structure.

-/
structure BraidedFusionCat (k : Type w) [Field k] extends FusionCat.{w, v, u} k where
  /-- The braiding. -/
  [braided : BraidedCategory toFusionCat.carrier]

instance BraidedFusionCat.instBraidedCategory (k : Type w) [Field k]
    (S : BraidedFusionCat.{w, v, u} k) :
    BraidedCategory S.carrier :=
  S.braided

end Canon
