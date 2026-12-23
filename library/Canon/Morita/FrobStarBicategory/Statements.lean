/-
The classification of two-dimensional unoriented extended topological field theories.
-/
import Canon.Bordism.Unoriented.BordismBicat
import Canon.CategoryTheory.Bicategory.Transformation
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomBicategory
import Canon.Morita.FrobStarBicategory
import Canon.Morita.SymmetricMonoidal

/-!
# Unoriented extended field theories in dimension two and stellar Frobenius algebras

* `Morita.exists_equivalence_symBicat_frobStar`: over a commutative ring `k`, the bicategory
  of symmetric monoidal homomorphisms from the unoriented bordism bicategory in dimension two
  to the symmetric monoidal Morita bicategory `Morita.Alg2.symMonBicat k` is equivalent to the
  bicategory `Frob*` of stellar separable symmetric Frobenius algebras.
-/

open CategoryTheory CategoryTheory.Bicategory

namespace Morita

/-- Two-dimensional unoriented extended topological field theories with values in the Morita
bicategory are classified by stellar separable symmetric Frobenius algebras. Let `k` be a
commutative ring. There is a homomorphism from the bicategory of symmetric monoidal homomorphisms
from the unoriented bordism bicategory `Unoriented.BordismBicat 0` (compact 0-manifolds,
unoriented 1-dimensional bordisms between them and classes of unoriented 2-dimensional bordisms
with corners between those, under disjoint union) to the symmetric monoidal Morita bicategory
(`k`-algebras, bimodules and maps of bimodules under the tensor product over `k`), symmetric
monoidal transformations and symmetric monoidal modifications to the bicategory `Frob*` of
stellar separable symmetric Frobenius algebras over `k` which is an equivalence of bicategories.

Catalogue: qt-thm-classification-of-2d-extended-unoriented-tqfts-via-stellar-s
Convention: the source builds Bord_2 from chosen collars; here it is `Unoriented.BordismBicat 0`, where a bordism carries collars as part of its data.
First proved or stated (we believe): Schommer-Pries (2009), The Classification of Two-Dimensional Extended Topological Field Theories [first version of the statement]; Schommer-Pries (2014), The Classification of Two-Dimensional Extended Topological Field Theories [revised version, Theorem 3.54, this form]. -/
theorem exists_equivalence_symBicat_frobStar.{u} (k : Type u) [CommRing k] :
    ∃ Φ : Pseudofunctor
        (SymmetricMonoidalHomomorphism (Unoriented.BordismBicat 0) (Alg2.symMonBicat k))
        (FrobStar k),
      Φ.IsEquivalence :=
  sorry

end Morita
