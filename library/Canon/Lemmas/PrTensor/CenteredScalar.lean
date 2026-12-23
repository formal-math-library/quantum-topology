/-
Scalars as 4-morphisms of the Morita theory of braided tensor categories.
-/
import Canon.Lemmas.PrTensor.Bimodule
import Canon.Lemmas.PrTensor.LinearFunctorExamples
import Canon.PrTensor.Centered

/-!
# Scalar transformations of the identity functor of a centered bimodule category

A centered bimodule functor is a bimodule functor, and the 4-morphisms of the Morita theory
of braided tensor categories are the bimodule transformations. So the scalar multiples of the
identity, `PrTensor.BimodCatB.scalar`, are 4-morphisms as well.

* `PrTensor.CenteredBimod.scalar M z`: the scalar `z` as a 4-endomorphism of the identity
  3-morphism of a centered bimodule category `M`.
* `PrTensor.CenteredBimod.scalar_one`, `PrTensor.CenteredBimod.scalar_mul`: the scalar `1` is
  the identity and scalars multiply.
* `PrTensor.CenteredBimod.scalar_injective`: distinct scalars give distinct transformations
  as soon as `M` has an object that is not a zero object.
* `PrTensor.CenteredBimod.existsUnique_scalar_eq_vect`: on the identity centered bimodule
  category of a regular central algebra structure on the category of vector spaces, every
  transformation of the identity functor is the scalar transformation of exactly one scalar.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

universe u

namespace CenteredBimod

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B}

/-- The scalar `z`, as a bimodule transformation of the identity functor of a centered
bimodule category `M`: the natural transformation with components `z • 𝟙 m`. It is a
4-morphism of the Morita theory of braided tensor categories, from the identity 3-morphism of
`M` to itself. -/
def scalar (M : CenteredBimod C D) (z : k) : (𝟙 M : M ⟶ M) ⟶ 𝟙 M :=
  BimodCatB.scalar M.toBimodCatB z

/-- The scalar transformation has the components `z • 𝟙 m`. -/
theorem scalar_val_app (M : CenteredBimod C D) (z : k) (m : M.carrier) :
    (scalar M z).1.app m = z • 𝟙 m :=
  rfl

/-- The scalar `1` is the identity transformation of the identity functor. -/
theorem scalar_one (M : CenteredBimod C D) : scalar M 1 = 𝟙 (𝟙 M) :=
  BimodCatB.scalar_one M.toBimodCatB

/-- Scalar transformations compose as the scalars multiply. -/
theorem scalar_mul (M : CenteredBimod C D) (z z' : k) :
    scalar M (z * z') = scalar M z ≫ scalar M z' :=
  BimodCatB.scalar_mul M.toBimodCatB z z'

/-- On a centered bimodule category with an object that is not a zero object, distinct
scalars give distinct transformations of the identity functor. -/
theorem scalar_injective (M : CenteredBimod C D) {m : M.carrier} (hm : 𝟙 m ≠ 0) :
    Function.Injective (scalar M) := by
  intro z z' h
  have h1 : z • 𝟙 m = z' • 𝟙 m := congrArg (fun η => η.1.app m) h
  have h2 : (z - z') • 𝟙 m = 0 := by rw [sub_smul, h1, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hm)

/-- On the identity centered bimodule category of a regular central algebra structure on the
category of vector spaces, distinct scalars give distinct transformations of the identity
functor: they differ at the one-dimensional space `k`. -/
theorem scalar_injective_vect (R : CentralAlg.Regular (BrTensCat.vect k)) :
    Function.Injective (scalar (CenteredBimod.regular R.toCentralAlg)) :=
  scalar_injective (CenteredBimod.regular R.toCentralAlg)
    (PrTensorLemmas.id_moduleCat_unit_ne_zero k)

/-- On the identity centered bimodule category of a regular central algebra structure on the
category of vector spaces, every bimodule transformation of the identity functor is a scalar:
the 4-endomorphisms of the identity 3-morphism of the identity 2-morphism of the identity
1-morphism of the unit object are the scalars. -/
theorem exists_scalar_eq_vect (R : CentralAlg.Regular (BrTensCat.vect k))
    (η : (𝟙 (CenteredBimod.regular R.toCentralAlg) : CenteredBimod.regular R.toCentralAlg ⟶ _) ⟶
      𝟙 (CenteredBimod.regular R.toCentralAlg)) :
    ∃ z : k, η = scalar (CenteredBimod.regular R.toCentralAlg) z :=
  BimodCatB.exists_scalar_eq_vect η

/-- On the identity centered bimodule category of a regular central algebra structure on the
category of vector spaces, every bimodule transformation of the identity functor is the
scalar transformation of exactly one scalar. -/
theorem existsUnique_scalar_eq_vect (R : CentralAlg.Regular (BrTensCat.vect k))
    (η : (𝟙 (CenteredBimod.regular R.toCentralAlg) : CenteredBimod.regular R.toCentralAlg ⟶ _) ⟶
      𝟙 (CenteredBimod.regular R.toCentralAlg)) :
    ∃! z : k, η = scalar (CenteredBimod.regular R.toCentralAlg) z := by
  obtain ⟨z, hz⟩ := exists_scalar_eq_vect R η
  exact ⟨z, hz, fun z' hz' => scalar_injective_vect R (hz'.symm.trans hz)⟩

end CenteredBimod

end PrTensor
