/-
Metaplectic modular categories, the parameter not fixed.
-/
import Canon.Metaplectic.Basic
import Canon.TensorCat.FPdim

/-!
# Metaplectic modular categories

A unitary modular category is metaplectic when, for some odd integer `N > 1`, its fusion rules
are those of `SO(N)₂`: up to isomorphism its simple objects are `1`, `Z`, `X₁`, `X₂` and
`Y₁, …, Y_m` with `m = (N - 1) / 2`, of dimensions `1`, `1`, `√N`, `√N` and `2`, and they
multiply by the rules `Metaplectic.fusionCoeff N`.

## Main definitions

* `CategoryTheory.BraidedCategory.IsMetaplectic C`: the braided fusion category `C` over `ℂ`,
  with a given dagger, is a metaplectic modular category.

The notion with the parameter fixed is `Metaplectic.IsMetaplectic N C`.
-/

universe v u

namespace CategoryTheory.BraidedCategory

open MonoidalCategory TensorCat

/-- A braided fusion category `C` over `ℂ` with a dagger is a **metaplectic modular category**
when it is `N`-metaplectic for some natural number `N`: the number `N > 1` is odd, `C` is a
unitary modular category, and the fusion rules of `C` are those of `SO(N)₂`, for a labelling of
the simple objects in which `1` and `Z` have dimension `1`, the `X a` dimension `√N` and the
`Y i` dimension `2`.

Convention: in a unitary fusion category the categorical dimensions, for the positive spherical structure, are the Frobenius–Perron dimensions, so the listed dimensions are read as `TensorCat.FPdim`.

See more: ardonne-cheng-rowell-wang-metaplectic p.3
See more: ardonne-cheng-rowell-wang-metaplectic p.1
See more: gustafson-rowell-ruan-metaplectic-property-f p.1
See more: ardonne-cheng-rowell-wang-metaplectic p.3 -/
def IsMetaplectic (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] : Prop :=
  ∃ (N : ℕ) (hN : Odd N), Metaplectic.IsMetaplectic N C ∧ ∃ L : Metaplectic.Label N hN → C,
    HasFusionRules ℂ (Metaplectic.fusionCoeff N) L ∧ FPdim (L .one) = 1 ∧ FPdim (L .Z) = 1 ∧
      (∀ a, FPdim (L (.X a)) = Real.sqrt N) ∧ ∀ i hi, FPdim (L (.Y i hi)) = 2

end CategoryTheory.BraidedCategory
