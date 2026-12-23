import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Hopf subalgebras over a Dedekind domain

Let `B` be a Dedekind domain with fraction field `K` and `H` a Hopf algebra over `K`. A Hopf
subalgebra of `H` over `B` is a `B`-subalgebra `A` that the counit maps to `B`, the antipode to
itself and the comultiplication to the image of `A ⊗ A`. Such an `A` is torsion free, hence flat,
so that `A ⊗ A` embeds in `H ⊗ H` and `A` is a Hopf algebra over `B` with the restricted operations.

## Main definitions

* `Canon.HopfSubalgebra.includeTensor`: the map `A ⊗[B] A → H ⊗[K] H`.
* `Canon.IsHopfSubalgebra`: the subalgebra is closed under the three operations.
-/

noncomputable section

open TensorProduct

namespace Canon

variable {B K H : Type*} [CommRing B] [Field K] [Algebra B K] [IsFractionRing B K] [Ring H]
  [HopfAlgebra K H] [Algebra B H] [IsScalarTower B K H]

variable (K) in
/-- The map `A ⊗[B] A → H ⊗[K] H`. -/
def HopfSubalgebra.includeTensor (A : Subalgebra B H) : A ⊗[B] A →ₐ[B] H ⊗[K] H :=
  (((IsLocalization.algebraTensorEquiv (nonZeroDivisors B) K H H).symm.restrictScalars B
    : H ⊗[B] H ≃ₐ[B] H ⊗[K] H) : H ⊗[B] H →ₐ[B] H ⊗[K] H).comp
      (Algebra.TensorProduct.map A.val A.val)

lemma HopfSubalgebra.includeTensor_tmul (A : Subalgebra B H) (a b : A) :
    includeTensor K A (a ⊗ₜ b) = (a : H) ⊗ₜ[K] (b : H) :=
  rfl

/-- For a Dedekind domain `B` with fraction field `K`, a `B`-subalgebra `A` of a Hopf algebra `H`
over `K` is a Hopf subalgebra over `B` when it is closed under the comultiplication, the counit and
the antipode. It is then a Hopf algebra over `B` with the restricted operations.


-/
structure IsHopfSubalgebra {B : Type*} (K : Type*) {H : Type*} [CommRing B] [IsDedekindDomain B]
    [Field K] [Algebra B K] [IsFractionRing B K] [Ring H] [HopfAlgebra K H] [Algebra B H]
    [IsScalarTower B K H] (A : Subalgebra B H) : Prop where
  /-- The comultiplication maps `A` to the image of `A ⊗ A`. -/
  comul_mem : ∀ a ∈ A, Coalgebra.comul (R := K) a ∈ (HopfSubalgebra.includeTensor K A).range
  /-- The counit maps `A` to `B`. -/
  counit_mem : ∀ a ∈ A, Coalgebra.counit (R := K) a ∈ (algebraMap B K).range
  /-- The antipode maps `A` to itself. -/
  antipode_mem : ∀ a ∈ A, HopfAlgebra.antipode K a ∈ A

end Canon

end
