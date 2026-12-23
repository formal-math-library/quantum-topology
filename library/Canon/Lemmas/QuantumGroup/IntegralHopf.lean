/-
The Hopf algebra structures on Lusztig's integral form over the integral Laurent polynomials, for
a Cartan datum of finite type, and on the restricted quantum group over any commutative ring.
-/
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Canon.QuantumGroup.Restricted
import Canon.QuantumGroup.IntegralFormHopf
import Canon.Lemmas.QuantumGroup.IntegralFormHopf
import Canon.Lemmas.QuantumGroup.IntegralFree.Free
import Canon.Lemmas.QuantumGroup.LusztigRep.TensorRep
import Canon.Lemmas.QuantumGroup.RestrictedHopf

/-!
# Lusztig's integral form over `ℤ[X, X⁻¹]` as a Hopf algebra

For a Cartan datum of finite type, Lusztig's integral form `U_A = Uq.lusztigForm ℤ ℚ R` of the
generic quantum group over `ℚ(X)` is a free module over `A = ℤ[X, X⁻¹]`
(`Uq.free_lusztigForm`).  Hence its tensor square over `A` embeds into the tensor square of the
quantum group, and the coproduct, the counit and the antipode of the quantum group restrict to
it: `U_A` is a Hopf algebra over `A`.  By base change, the restricted quantum group at a unit
`ζ` of any commutative ring `B`, of any characteristic, is a Hopf algebra over `B`.

## Main definitions

* `QuantumGroup.Uq.lusztigFormHopfAlgebraOfIsFiniteType R hC`: the Hopf algebra structure over
  `ℤ[X, X⁻¹]` of the integral form.
* `QuantumGroup.RestrictedUq.hopfAlgebraOfIsFiniteType R B ζ hC`: the Hopf algebra structure over
  `B` of the restricted quantum group at `ζ`.

## Main results

* `Uq.coe_antipode_lusztigFormOfIsFiniteType`, `Uq.algebraMap_counit_lusztigFormOfIsFiniteType`,
  `Uq.tensorVal_comul_lusztigFormOfIsFiniteType`: the structure maps of the integral form are
  the restrictions of those of the generic quantum group.
* `RestrictedUq.antipode_tmul_ofIsFiniteType`, `RestrictedUq.counit_tmul_ofIsFiniteType`,
  `RestrictedUq.comul_tmul_ofIsFiniteType`: the structure maps of the restricted quantum group
  on `b ⊗ x`, computed from those of `x` in the generic quantum group.
* `RestrictedUq.comul_ofIsFiniteType_eq`, `RestrictedUq.counit_ofIsFiniteType_eq`,
  `RestrictedUq.antipode_ofIsFiniteType_eq`: over an algebra over the rational numbers the
  structure is `RestrictedUq.hopfAlgebra`, carried over from the integral form with rational
  coefficients.
-/

open scoped TensorProduct

namespace HopfAlgebra

open Coalgebra TensorProduct

variable {R S A : Type*} [CommRing R] [CommRing S] [Algebra R S] [Ring A] [HopfAlgebra R A]

/-- The comultiplication of a base change `S ⊗[R] A` of a Hopf algebra: if `Δ a = ∑ i, u i ⊗ v i`
in `A ⊗[R] A`, then `Δ (b ⊗ a) = ∑ i, (b ⊗ u i) ⊗ (1 ⊗ v i)`. -/
theorem comul_baseChange_tmul {ι : Type*} (s : Finset ι) (u v : ι → A) {a : A}
    (h : comul (R := R) a = ∑ i ∈ s, u i ⊗ₜ[R] v i) (b : S) :
    comul (R := S) (b ⊗ₜ[R] a : S ⊗[R] A) =
      ∑ i ∈ s, (b ⊗ₜ[R] u i : S ⊗[R] A) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] v i : S ⊗[R] A) := by
  rw [TensorProduct.comul_tmul, h, tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [CommSemiring.comul_apply, AlgebraTensorModule.tensorTensorTensorComm_tmul]
  have h₁ : b ⊗ₜ[R] v i = b • ((1 : S) ⊗ₜ[R] v i) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have h₂ : b ⊗ₜ[R] u i = b • ((1 : S) ⊗ₜ[R] u i) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h₁, h₂, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- The counit of a base change `S ⊗[R] A` of a Hopf algebra: `ε (b ⊗ a) = ε a • b`. -/
theorem counit_baseChange_tmul (b : S) (a : A) :
    counit (R := S) (b ⊗ₜ[R] a : S ⊗[R] A) = counit (R := R) a • b := by
  rw [TensorProduct.counit_tmul]
  rfl

/-- The antipode of a base change `S ⊗[R] A` of a Hopf algebra: `S (b ⊗ a) = b ⊗ S a`. -/
theorem antipode_baseChange_tmul (b : S) (a : A) :
    antipode S (b ⊗ₜ[R] a : S ⊗[R] A) = b ⊗ₜ[R] antipode R a :=
  rfl

end HopfAlgebra

namespace QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
  (R : LatticeDatum C Λ)

/-- Lusztig's integral form `U_A` of the generic quantum group of a Cartan datum of finite type,
over the ring `A = ℤ[X, X⁻¹]` of Laurent polynomials with integer coefficients, as a Hopf algebra
over `A`: the coproduct, the counit and the antipode are the restrictions of those of the quantum
group `U_q(𝔤)` over `ℚ(X)` at `q = X`.  That is, the antipode of the quantum group maps `U_A` to
itself, its counit maps `U_A` to `A`, and its coproduct maps `U_A` into `U_A ⊗_A U_A`, which
embeds into `U_q(𝔤) ⊗ U_q(𝔤)` because `U_A` is a free `A`-module. -/
@[reducible]
noncomputable def Uq.lusztigFormHopfAlgebraOfIsFiniteType (hC : C.IsFiniteType) :
    HopfAlgebra (laurentSubalgebra ℤ ℚ) (Uq.lusztigForm ℤ ℚ R) :=
  haveI := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  haveI := Uq.free_lusztigForm hC R
  (Uq.lusztigForm ℤ ℚ R).hopfAlgebraOfFractionRing (K := RatFunc ℚ)
    (Uq.comul_mem_range_tensorVal_lusztigForm (val_mem_range_algebraMap_laurentSubalgebra ℤ ℚ)
      (val_inv_mem_range_algebraMap_laurentSubalgebra ℤ ℚ))
    Uq.counit_mem_range_lusztigForm
    (Uq.antipode_mem_lusztigForm (val_mem_range_algebraMap_laurentSubalgebra ℤ ℚ)
      (val_inv_mem_range_algebraMap_laurentSubalgebra ℤ ℚ))

/-- The Hopf algebra structure of the restricted quantum group `U_ζ^res = B ⊗_A U_A` at a unit
`ζ` of an arbitrary commutative ring `B`, for a Cartan datum of finite type: the base change to
`B`, along `X ↦ ζ`, of the Hopf algebra structure of Lusztig's integral form `U_A` over
`A = ℤ[X, X⁻¹]`.  So the coproduct of `1 ⊗ x` is the image of the coproduct of `x`, its counit is
the counit of `x` evaluated at `X = ζ`, and its antipode is `1 ⊗ S x`.  The ring `B` may have any
characteristic and `ζ` may be a root of unity.  Over an algebra over the rational numbers this is
the structure `RestrictedUq.hopfAlgebra` (`RestrictedUq.comul_ofIsFiniteType_eq`,
`RestrictedUq.counit_ofIsFiniteType_eq`, `RestrictedUq.antipode_ofIsFiniteType_eq`). -/
@[reducible]
noncomputable def RestrictedUq.hopfAlgebraOfIsFiniteType (B : Type*) [CommRing B] (ζ : Bˣ)
    (hC : C.IsFiniteType) : HopfAlgebra B (RestrictedUq R B ζ) :=
  letI := specializationAlgebra B ζ
  letI := Uq.lusztigFormHopfAlgebraOfIsFiniteType R hC
  (inferInstance : HopfAlgebra B (B ⊗[laurentSubalgebra ℤ ℚ] Uq.lusztigForm ℤ ℚ R))

variable (hC : C.IsFiniteType)

namespace Uq

/-- The antipode of the integral form over `ℤ[X, X⁻¹]` is the restriction of the antipode of the
generic quantum group over `ℚ(X)`. -/
theorem coe_antipode_lusztigFormOfIsFiniteType (x : lusztigForm ℤ ℚ R) :
    letI := lusztigFormHopfAlgebraOfIsFiniteType R hC
    ((HopfAlgebra.antipode (laurentSubalgebra ℤ ℚ) x : lusztigForm ℤ ℚ R) :
        Uq (RatFunc ℚ) (genericParameter ℚ) R) =
      HopfAlgebra.antipode (RatFunc ℚ) (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) :=
  rfl

/-- The counit of the integral form over `ℤ[X, X⁻¹]` is the restriction of the counit of the
generic quantum group over `ℚ(X)`. -/
theorem algebraMap_counit_lusztigFormOfIsFiniteType (x : lusztigForm ℤ ℚ R) :
    letI := lusztigFormHopfAlgebraOfIsFiniteType R hC
    algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)
        (Coalgebra.counit (R := laurentSubalgebra ℤ ℚ) x) =
      Coalgebra.counit (R := RatFunc ℚ) (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) := by
  have := isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  exact Subalgebra.algebraMap_counitOfFractionRing (lusztigForm ℤ ℚ R)
    counit_mem_range_lusztigForm x

/-- The coproduct of the integral form over `ℤ[X, X⁻¹]` is the restriction of the coproduct of
the generic quantum group over `ℚ(X)`: the canonical map from the tensor square of the integral
form to the tensor square of the quantum group carries one to the other. -/
theorem tensorVal_comul_lusztigFormOfIsFiniteType (x : lusztigForm ℤ ℚ R) :
    letI := lusztigFormHopfAlgebraOfIsFiniteType R hC
    haveI := isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
    (lusztigForm ℤ ℚ R).tensorVal (K := RatFunc ℚ)
        (Coalgebra.comul (R := laurentSubalgebra ℤ ℚ) x) =
      Coalgebra.comul (R := RatFunc ℚ) (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) := by
  have := isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  have := free_lusztigForm hC R
  exact Subalgebra.tensorVal_comulOfFractionRing (lusztigForm ℤ ℚ R)
    (comul_mem_range_tensorVal_lusztigForm (val_mem_range_algebraMap_laurentSubalgebra ℤ ℚ)
      (val_inv_mem_range_algebraMap_laurentSubalgebra ℤ ℚ)) x

/-- The coproduct of the integral form over `ℤ[X, X⁻¹]` is characterised by the map `Uq.comul`
of the generic quantum group: an element `y` of the tensor square of the integral form whose
image in the tensor square of the quantum group is `Uq.comul x` is the coproduct of `x`. -/
theorem comul_lusztigFormOfIsFiniteType_eq_of_tensorVal (x : lusztigForm ℤ ℚ R)
    (y : lusztigForm ℤ ℚ R ⊗[laurentSubalgebra ℤ ℚ] lusztigForm ℤ ℚ R)
    (h : haveI := isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
      (lusztigForm ℤ ℚ R).tensorVal (K := RatFunc ℚ) y =
        Uq.comul (RatFunc ℚ) (genericParameter ℚ) R x) :
    letI := lusztigFormHopfAlgebraOfIsFiniteType R hC
    Coalgebra.comul (R := laurentSubalgebra ℤ ℚ) x = y := by
  have := isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  have := free_lusztigForm hC R
  apply (lusztigForm ℤ ℚ R).tensorVal_injective (K := RatFunc ℚ)
  rw [tensorVal_comul_lusztigFormOfIsFiniteType R hC, h]
  rfl

/-- A coproduct in the integral form over `ℤ[X, X⁻¹]` can be read off in the generic quantum
group: if the coproduct of `x` in `U_q(𝔤) ⊗ U_q(𝔤)` is `∑ i, u i ⊗ v i` with `u i`, `v i` in the
integral form, then this is its coproduct in the integral form. -/
theorem comul_lusztigFormOfIsFiniteType_eq_sum {ι : Type*} (s : Finset ι)
    (u v : ι → lusztigForm ℤ ℚ R) (x : lusztigForm ℤ ℚ R)
    (h : Coalgebra.comul (R := RatFunc ℚ) (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) =
      ∑ i ∈ s, (u i : Uq (RatFunc ℚ) (genericParameter ℚ) R) ⊗ₜ[RatFunc ℚ]
        (v i : Uq (RatFunc ℚ) (genericParameter ℚ) R)) :
    letI := lusztigFormHopfAlgebraOfIsFiniteType R hC
    Coalgebra.comul (R := laurentSubalgebra ℤ ℚ) x =
      ∑ i ∈ s, u i ⊗ₜ[laurentSubalgebra ℤ ℚ] v i := by
  have := isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  have := free_lusztigForm hC R
  apply (lusztigForm ℤ ℚ R).tensorVal_injective (K := RatFunc ℚ)
  rw [tensorVal_comul_lusztigFormOfIsFiniteType R hC, h, map_sum]
  rfl

end Uq

namespace RestrictedUq

variable (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The antipode of the restricted quantum group over any commutative ring on `b ⊗ x`: it is
`b ⊗ y` as soon as `y` is the antipode of `x` in `U_q(𝔤)`. -/
theorem antipode_tmul_ofIsFiniteType (b : B) (x y : Uq.lusztigForm ℤ ℚ R)
    (h : HopfAlgebra.antipode (RatFunc ℚ) (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) = y) :
    letI := specializationAlgebra B ζ
    letI := hopfAlgebraOfIsFiniteType R B ζ hC
    HopfAlgebra.antipode B (A := RestrictedUq R B ζ) (b ⊗ₜ[laurentSubalgebra ℤ ℚ] x) =
      b ⊗ₜ[laurentSubalgebra ℤ ℚ] y := by
  let _ := specializationAlgebra B ζ
  let _ := Uq.lusztigFormHopfAlgebraOfIsFiniteType R hC
  refine (HopfAlgebra.antipode_baseChange_tmul (R := laurentSubalgebra ℤ ℚ) b x).trans ?_
  congr 1
  exact Subtype.ext h

/-- The counit of the restricted quantum group over any commutative ring on `b ⊗ x`: it is `b`
times the value at `X = ζ` of the counit of `x` in `U_q(𝔤)`, which is a Laurent polynomial `a`
with integer coefficients. -/
theorem counit_tmul_ofIsFiniteType (b : B) (x : Uq.lusztigForm ℤ ℚ R)
    (a : laurentSubalgebra ℤ ℚ)
    (h : Coalgebra.counit (R := RatFunc ℚ) (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) = a) :
    letI := specializationAlgebra B ζ
    letI := hopfAlgebraOfIsFiniteType R B ζ hC
    Coalgebra.counit (R := B) (A := RestrictedUq R B ζ) (b ⊗ₜ[laurentSubalgebra ℤ ℚ] x) =
      algebraMap (laurentSubalgebra ℤ ℚ) B a * b := by
  let _ := specializationAlgebra B ζ
  let _ := Uq.lusztigFormHopfAlgebraOfIsFiniteType R hC
  refine (HopfAlgebra.counit_baseChange_tmul (R := laurentSubalgebra ℤ ℚ) b x).trans ?_
  rw [Algebra.smul_def]
  congr 2
  exact Subtype.ext ((Uq.algebraMap_counit_lusztigFormOfIsFiniteType R hC x).trans h)

/-- The coproduct of the restricted quantum group over any commutative ring on `b ⊗ x`: if the
coproduct of `x` in `U_q(𝔤) ⊗ U_q(𝔤)` is `∑ i, u i ⊗ v i` with `u i`, `v i` in the integral form,
then the coproduct of `b ⊗ x` is `∑ i, (b ⊗ u i) ⊗ (1 ⊗ v i)`. -/
theorem comul_tmul_ofIsFiniteType {ι : Type*} (s : Finset ι) (u v : ι → Uq.lusztigForm ℤ ℚ R)
    (b : B) (x : Uq.lusztigForm ℤ ℚ R)
    (h : Coalgebra.comul (R := RatFunc ℚ) (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) =
      ∑ i ∈ s, (u i : Uq (RatFunc ℚ) (genericParameter ℚ) R) ⊗ₜ[RatFunc ℚ]
        (v i : Uq (RatFunc ℚ) (genericParameter ℚ) R)) :
    letI := specializationAlgebra B ζ
    letI := hopfAlgebraOfIsFiniteType R B ζ hC
    Coalgebra.comul (R := B) (A := RestrictedUq R B ζ) (b ⊗ₜ[laurentSubalgebra ℤ ℚ] x) =
      ∑ i ∈ s, (b ⊗ₜ[laurentSubalgebra ℤ ℚ] u i : RestrictedUq R B ζ) ⊗ₜ[B]
        ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] v i : RestrictedUq R B ζ) := by
  let _ := specializationAlgebra B ζ
  let _ := Uq.lusztigFormHopfAlgebraOfIsFiniteType R hC
  exact HopfAlgebra.comul_baseChange_tmul (R := laurentSubalgebra ℤ ℚ) s u v
    (Uq.comul_lusztigFormOfIsFiniteType_eq_sum R hC s u v x h) b

/-! ### Agreement with the structure over algebras over the rational numbers -/

section Rational

variable [Algebra ℚ B]

/-- Over an algebra over the rational numbers, the antipode of the restricted quantum group built
from the integral form over `ℤ[X, X⁻¹]` is the antipode of `RestrictedUq.hopfAlgebra`. -/
theorem antipode_ofIsFiniteType_eq (z : RestrictedUq R B ζ) :
    (letI := hopfAlgebraOfIsFiniteType R B ζ hC; HopfAlgebra.antipode B z) =
      HopfAlgebra.antipode B z := by
  let _ := specializationAlgebra B ζ
  induction z using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | tmul b x =>
    have hx := Uq.antipode_mem_lusztigForm (val_mem_range_algebraMap_laurentSubalgebra ℤ ℚ)
      (val_inv_mem_range_algebraMap_laurentSubalgebra ℤ ℚ) x
    exact (antipode_tmul_ofIsFiniteType R hC B ζ b x ⟨_, hx⟩ rfl).trans
      (antipode_tmul R B ζ b x ⟨_, hx⟩ rfl).symm
  | add z w hz hw =>
    exact (map_add _ z w).trans ((congrArg₂ (· + ·) hz hw).trans (map_add _ z w).symm)

/-- Over an algebra over the rational numbers, the counit of the restricted quantum group built
from the integral form over `ℤ[X, X⁻¹]` is the counit of `RestrictedUq.hopfAlgebra`. -/
theorem counit_ofIsFiniteType_eq (z : RestrictedUq R B ζ) :
    (letI := hopfAlgebraOfIsFiniteType R B ζ hC; Coalgebra.counit (R := B) z) =
      Coalgebra.counit (R := B) z := by
  let _ := specializationAlgebra B ζ
  induction z using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | tmul b x =>
    obtain ⟨a, ha⟩ := Uq.counit_mem_range_lusztigForm x
    exact (counit_tmul_ofIsFiniteType R hC B ζ b x a ha.symm).trans
      (counit_tmul R B ζ b x a ha.symm).symm
  | add z w hz hw =>
    exact (map_add _ z w).trans ((congrArg₂ (· + ·) hz hw).trans (map_add _ z w).symm)

/-- Over an algebra over the rational numbers, the coproduct of the restricted quantum group
built from the integral form over `ℤ[X, X⁻¹]` is the coproduct of `RestrictedUq.hopfAlgebra`. -/
theorem comul_ofIsFiniteType_eq (z : RestrictedUq R B ζ) :
    (letI := hopfAlgebraOfIsFiniteType R B ζ hC; Coalgebra.comul (R := B) z) =
      Coalgebra.comul (R := B) z := by
  let _ := specializationAlgebra B ζ
  have := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  induction z using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | tmul b x =>
    obtain ⟨t, ht⟩ := Uq.comul_mem_range_tensorVal_lusztigForm
      (val_mem_range_algebraMap_laurentSubalgebra ℤ ℚ)
      (val_inv_mem_range_algebraMap_laurentSubalgebra ℤ ℚ) x
    obtain ⟨s, hs⟩ := TensorProduct.exists_finset t
    have h : Coalgebra.comul (R := RatFunc ℚ) (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) =
        ∑ i ∈ s, (i.1 : Uq (RatFunc ℚ) (genericParameter ℚ) R) ⊗ₜ[RatFunc ℚ]
          (i.2 : Uq (RatFunc ℚ) (genericParameter ℚ) R) := by
      rw [← ht, hs, map_sum]
      rfl
    exact (comul_tmul_ofIsFiniteType R hC B ζ s Prod.fst Prod.snd b x h).trans
      (comul_tmul R B ζ s Prod.fst Prod.snd b x h).symm
  | add z w hz hw =>
    exact (map_add _ z w).trans ((congrArg₂ (· + ·) hz hw).trans (map_add _ z w).symm)

end Rational

end RestrictedUq

end QuantumGroup
