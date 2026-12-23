import Canon.Lemmas.Subfactor.HilbertEven.Linear
import Canon.Lemmas.Subfactor.HilbertGraph.Graph
import Canon.Lemmas.TensorCat.UnitarySubcategory

/-!
# The even part of a subfactor by bimodules of Hilbert spaces

Let `N ≤ M` be factors of type II₁ of finite index. The Hilbert space `L²(M)` is a bimodule over
`N`. The bimodules over `N` that it generates form a tensor category with adjoints, the even part of
the subfactor.

## Main definitions

* `Subfactor.standardOver hNM S T`: `L²(M)` as an `N`-`N` bimodule.
* `Subfactor.HilbertEvenPart hNM S T`: the category of the bimodules that it generates.
-/

universe u

open CategoryTheory MonoidalCategory

noncomputable section

namespace Subfactor

open VonNeumannAlgebra VonNeumannAlgebra.Bimodule BimoduleBicategory

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- `L²(M)` as an `N`-`N` bimodule. -/
abbrev standardOver (hNM : N ≤ M) (S : StandardForm N) (T : StandardForm M) : of S ⟶ of S :=
  pullLeft (Bimodule.inclusion hNM) (rightInclusion hNM S T)

-- The derived instances are those of the full subcategory themselves, not wrapped copies.
set_option backward.inferInstanceAs.wrap false in
/-- The even part of a subfactor `N ≤ M` as the category of the bimodules of Hilbert spaces over
`N` that `L²(M)` generates: the direct summands of finite direct sums of relative tensor powers
`L²(M) ⊠ ⋯ ⊠ L²(M)` over `N`, with the relative tensor product as tensor product and the bounded
maps of bimodules as morphisms. The standard forms `S` and `T` are the Hilbert spaces `L²(N)` and
`L²(M)` with their actions.

See more: egno-tensor-categories p.210 -/
def HilbertEvenPart (hNM : N ≤ M) (S : StandardForm N) (T : StandardForm M) : Type (u + 1) :=
  (SummandOfPowers (standardOver hNM S T)).FullSubcategory
deriving Category, Preadditive, Linear ℂ, MonoidalCategory

/-- The dagger of a map of bimodules is the adjoint operator. -/
instance (hNM : N ≤ M) (S : StandardForm N) (T : StandardForm M) :
    TensorCat.DaggerCategory (HilbertEvenPart hNM S T) :=
  TensorCat.daggerFullSubcategory _

end Subfactor
