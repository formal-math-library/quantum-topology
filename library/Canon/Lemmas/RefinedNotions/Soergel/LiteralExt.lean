import Canon.Lemmas.AdditionalLemmas.Mellit.SourceComplex
import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting

/-!
# The `Ext` of the polynomial ring by itself over `R ⊗_{R^S} R`

Let `R = k[x_1, …, x_n]` and let `R^S` be the symmetric polynomials. A linear map over `R ⊗_{R^S} R`
from the kernel of the multiplication `R ⊗_{R^S} R → R` to `R` is a derivation of `R` that kills the
symmetric polynomials. Every `x_i` is a simple root of the polynomial with the roots `x_1, …, x_n`,
whose coefficients are symmetric, so there is no such derivation but zero, and the group `Ext¹` of
`R` by `R` over `R ⊗_{R^S} R` vanishes, for every number of variables.

## Main results

* `RefinedNotions.Soergel.subsingleton_ext_one`: this group `Ext¹` is zero.
-/

open CategoryTheory Abelian Soergel Supplements.Mellit MvPolynomial

noncomputable section

namespace RefinedNotions.Soergel

variable {k : Type} [CommRing k] {n : ℕ}

attribute [local instance] AdditionalLemmas.Mellit.bimoduleRingAlgebra

/-- The multiplication `R ⊗_{R^S} R → R` sends `f ⊗ g` to `f g`. -/
theorem algebraMap_toBimoduleRing (a : MellitRing k n) :
    algebraMap (BimoduleRing k n) (MvPolynomial (Fin n) k) (toBimoduleRing k n a) =
      multiplication k n a := by
  induction a using MellitRing.induction_on with
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | tmul f g => exact Algebra.TensorProduct.lmul'_apply_tmul f g

variable (k n) in
/-- The kernel of the multiplication `R ⊗_{R^S} R → R`. -/
abbrev multiplicationKernel : Submodule (BimoduleRing k n) (BimoduleRing k n) :=
  LinearMap.ker (Algebra.linearMap (BimoduleRing k n) (MvPolynomial (Fin n) k))

/-- The element `a - 1 ⊗ μ(a)` of the kernel of the multiplication `μ`. -/
def kernelPart (a : MellitRing k n) : multiplicationKernel k n :=
  ⟨toBimoduleRing k n (a - .tmul 1 (multiplication k n a)), by
    rw [LinearMap.mem_ker, Algebra.linearMap_apply, algebraMap_toBimoduleRing, map_sub,
      multiplication_tmul, one_mul, sub_self]⟩

/-- A linear map over `R ⊗_{R^S} R` from the kernel of the multiplication to `R` is zero. -/
theorem eq_zero_of_multiplicationKernel [IsDomain k]
    (φ : multiplicationKernel k n →ₗ[BimoduleRing k n] MvPolynomial (Fin n) k) : φ = 0 := by
  have hsmul (a : MellitRing k n) (z : multiplicationKernel k n) :
      φ (toBimoduleRing k n a • z) = multiplication k n a * φ z := by
    rw [map_smul, Algebra.smul_def, algebraMap_toBimoduleRing]
  -- `a ↦ φ (a - 1 ⊗ μ(a))` is a derivation
  have hadd (a b : MellitRing k n) :
      φ (kernelPart (a + b)) = φ (kernelPart a) + φ (kernelPart b) := by
    rw [← map_add]
    refine congrArg φ (Subtype.ext ?_)
    change toBimoduleRing k n _ = toBimoduleRing k n _ + toBimoduleRing k n _
    rw [← map_add, map_add (multiplication k n), tmul_add, add_sub_add_comm]
  have hmul (a b : MellitRing k n) : φ (kernelPart (a * b)) =
      multiplication k n a * φ (kernelPart b) + multiplication k n b * φ (kernelPart a) := by
    have hb : multiplication k n b * φ (kernelPart a) =
        φ (toBimoduleRing k n (.tmul 1 (multiplication k n b)) • kernelPart a) := by
      rw [hsmul, multiplication_tmul, one_mul]
    rw [← hsmul, hb, ← map_add]
    refine congrArg φ (Subtype.ext ?_)
    change toBimoduleRing k n _ = toBimoduleRing k n _ * toBimoduleRing k n _ +
      toBimoduleRing k n _ * toBimoduleRing k n _
    rw [← map_mul, ← map_mul, ← map_add, map_mul (multiplication k n), mul_sub, mul_sub,
      tmul_mul_tmul, one_mul, mul_comm (.tmul 1 (multiplication k n b)) a, sub_add_sub_cancel,
      mul_comm (multiplication k n b)]
  have hright (g : MvPolynomial (Fin n) k) : φ (kernelPart (.tmul 1 g)) = 0 := by
    have h : kernelPart (.tmul 1 g : MellitRing k n) = 0 := Subtype.ext <| by
      change toBimoduleRing k n _ = 0
      rw [multiplication_tmul, one_mul, sub_self, map_zero]
    rw [h, map_zero]
  -- it kills the variables, since `x_i` is a simple root of a polynomial over the symmetric ones
  have hX (i : Fin n) : φ (kernelPart (.tmul (X i) 1)) = 0 := by
    obtain ⟨s, hs, hs'⟩ := exists_mul_difference_eq_zero (k := k) i
    refine (mul_eq_zero.1 ((hsmul s _).symm.trans ?_)).resolve_left hs'
    have h : toBimoduleRing k n s • kernelPart (.tmul (X i) 1 : MellitRing k n) = 0 :=
      Subtype.ext <| by
        change toBimoduleRing k n _ * toBimoduleRing k n _ = 0
        rw [← map_mul, multiplication_tmul, mul_one, hs]
    rw [h, map_zero]
  have hleft (f : MvPolynomial (Fin n) k) : φ (kernelPart (.tmul f 1)) = 0 := by
    induction f using MvPolynomial.induction_on with
    | C c =>
      have h : (.tmul (C c) 1 : MellitRing k n) = .tmul 1 (C c) :=
        tmul_one_eq (Subalgebra.algebraMap_mem _ c)
      rw [h, hright]
    | add f g hf hg => rw [add_tmul, hadd, hf, hg, add_zero]
    | mul_X f i hf =>
      have h : (.tmul (f * X i) 1 : MellitRing k n) = .tmul f 1 * .tmul (X i) 1 := by
        rw [tmul_mul_tmul, mul_one]
      rw [h, hmul, hf, hX, mul_zero, mul_zero, add_zero]
  have hall (a : MellitRing k n) : φ (kernelPart a) = 0 := by
    induction a using MellitRing.induction_on with
    | add a b ha hb => rw [hadd, ha, hb, add_zero]
    | tmul f g =>
      have h : (.tmul f g : MellitRing k n) = .tmul f 1 * .tmul 1 g := by
        rw [tmul_mul_tmul, mul_one, one_mul]
      rw [h, hmul, hleft, hright, mul_zero, mul_zero, add_zero]
  refine LinearMap.ext fun z => ?_
  obtain ⟨a, ha⟩ := toBimoduleRing_surjective k n z.1
  have h0 : multiplication k n a = 0 := by
    rw [← algebraMap_toBimoduleRing, ha]
    exact LinearMap.mem_ker.1 z.2
  have h : z = kernelPart a := Subtype.ext <| by
    change _ = toBimoduleRing k n _
    rw [h0, show (.tmul 1 0 : MellitRing k n) = 0 from TensorProduct.tmul_zero _ _, sub_zero, ha]
  exact (congrArg φ h).trans (hall a)

variable (k n) in
/-- The group `Ext¹` of `R` by `R` over `R ⊗_{R^S} R` is zero, for the polynomial ring `R` in any
number of variables. -/
theorem subsingleton_ext_one [IsDomain k] :
    Subsingleton (Ext (ModuleCat.of (BimoduleRing k n) (MvPolynomial (Fin n) k))
      (ModuleCat.of (BimoduleRing k n) (MvPolynomial (Fin n) k)) 1) := by
  let μ := Algebra.linearMap (BimoduleRing k n) (MvPolynomial (Fin n) k)
  have hμ : Function.Surjective μ := fun f => ⟨toBimoduleRing k n (.tmul f 1), by
    rw [Algebra.linearMap_apply, algebraMap_toBimoduleRing, multiplication_tmul, mul_one]⟩
  have : Projective μ.shortComplexKer.X₂ :=
    inferInstanceAs (Projective (ModuleCat.of (BimoduleRing k n) (BimoduleRing k n)))
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := precomp_extClass_surjective_of_projective_X₂ _
    (LinearMap.shortExact_shortComplexKer hμ) 0 x
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
  rw [show f = 0 from ModuleCat.hom_ext (eq_zero_of_multiplicationKernel f.hom), Ext.mk₀_zero,
    map_zero]

end RefinedNotions.Soergel
