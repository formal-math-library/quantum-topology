import Canon.Subfactor.EvenPartAlgebra
import Canon.Lemmas.Subfactor.EvenBimodule
import Canon.Lemmas.PrTensor.GeneratorDuals
import Canon.Lemmas.Subfactor.BimoduleClasses
import Canon.Lemmas.Subfactor.EvenPartPowers
import Canon.Lemmas.Subfactor.HasDualsIn
import Canon.Lemmas.Subfactor.SubalgebraPairing
import Canon.Lemmas.TensorCat.FullSubcategory
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duals in the even part of a subfactor

Let `N` be a subalgebra of an algebra `M` with a map `E : M → N` of `N`-`N`-bimodules and a finite
dual basis `b`, `bs` of `M` over `N`: `∑ j, b j * E (bs j * x) = x` and
`∑ j, E (x * b j) * bs j = x` for all `x`. Then the bimodule `M` is its own dual in the tensor
category of bimodules over `N` (`Subfactor.subalgebraBimod.exactPairing`), and every even
bimodule, being a direct summand of a finite direct sum of tensor powers of `M`, has a right and
a left dual that are even bimodules. So the category of the even bimodules is rigid.

## Main results

* `Subfactor.summandOfPowers_of_isEvenBimodule`: every even bimodule is a direct summand of a
  finite direct sum of tensor powers of `M`.
* `Subfactor.nonempty_rigidCategory_evenBimod`: the category of the even bimodules is rigid.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct MulOpposite
  ModuleCat.Algebra

universe w v u

namespace Subfactor

section Even

variable {k : Type w} [CommRing k] {M : Type u} [Ring M] [Algebra k M] (N : Subalgebra k M)

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Every even bimodule is a direct summand of a finite direct sum of tensor powers of `M`
over `N`. -/
theorem summandOfPowers_of_isEvenBimodule {X : BimodCatB k N} (hX : IsEvenBimodule N X) :
    SummandOfPowers (inclusionBimodule N) X :=
  hX _ (summandOfPowers_isMonoidal _) (summandOfPowers_isClosedUnderFiniteProducts _)
    (summandOfPowers_isStableUnderRetracts _) (summandOfPowers_self _)

variable {E : M →ₗ[k] M} (hEN : ∀ x, E x ∈ N) (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x)
  (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a) {ι : Type*} [Fintype ι] (b bs : ι → M)
  (hb : ∀ x, ∑ j, b j * E (bs j * x) = x) (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)

include hEN hEl hEr hb hbs in
/-- For a map `E : M → N` of bimodules over `N` and a finite dual basis of `M` over `N`, every
even bimodule has a right dual and a left dual that are even bimodules. -/
theorem hasDualsIn_of_isEvenBimodule {X : BimodCatB k N} (hX : IsEvenBimodule N X) :
    HasDualsIn (IsEvenBimodule N) X := by
  have := isEvenBimodule_isClosedUnderFiniteProducts N
  have := isEvenBimodule_isStableUnderRetracts N
  have hG : HasDualsIn (IsEvenBimodule N) (inclusionBimodule N) :=
    ⟨⟨_, isEvenBimodule_inclusionBimodule N,
        ⟨subalgebraBimod.exactPairing N hEN hEl hEr b bs hb hbs⟩⟩,
      ⟨_, isEvenBimodule_inclusionBimodule N,
        ⟨subalgebraBimod.exactPairing N hEN hEl hEr b bs hb hbs⟩⟩⟩
  exact hasDualsIn_of_summandOfPowers (IsEvenBimodule N) hG
    (summandOfPowers_of_isEvenBimodule N hX)

include hEN hEl hEr hb hbs in
/-- **The category of the even bimodules is rigid.** For a map `E : M → N` of bimodules over `N`
and a finite dual basis of `M` over `N`, every object of the category of the even bimodules of
`N` in `M` has a right dual and a left dual. -/
theorem nonempty_rigidCategory_evenBimod : Nonempty (RigidCategory (EvenBimod N)) :=
  nonempty_rigidCategory_fullSubcategory (IsEvenBimodule N) fun _ hX =>
    hasDualsIn_of_isEvenBimodule N hEN hEl hEr b bs hb hbs hX

end Even

end Subfactor
