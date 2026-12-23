import Canon.Lemmas.Supplements.Mellit.NotExact
import Canon.Lemmas.Soergel.Demazure
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
import Mathlib.RingTheory.Kaehler.Basic

/-!
# The polynomial ring has no `Ext¹` with itself over its square over the symmetric polynomials

Let `R^S` be the symmetric polynomials in `R = k[x_1, …, x_n]`. A linear map to `R` from the kernel
of the multiplication `R ⊗_{R^S} R → R` is a derivation of `R` over `R^S`, and there is none but
zero. So `Ext¹(R, R)` over `R ⊗_{R^S} R` is zero.

Mellit's paper calls the Hochschild cohomology of a bimodule its `Ext` over this ring, and computes it
with a complex that does not resolve `R`. On `R` itself the value that the paper finds and uses in
degree one is the sum of `n - 1` copies of `R`. For two or more strands this is not the `Ext¹`.

## Main definitions

* `Supplements.Mellit.bimoduleMultiplication k n`: the multiplication `R ⊗_{R^S} R → R`.
* `Supplements.Mellit.unitModule k n`: the polynomial ring `R` as a module over `R ⊗_{R^S} R`.

## Main results

* `Supplements.Mellit.subsingleton_ext_one_unitModule`: `Ext¹(R, R)` is zero.
-/

open MvPolynomial CategoryTheory Soergel TensorProduct

noncomputable section

namespace Supplements.Mellit

variable (k : Type) [CommRing k] (n : ℕ)

/-- The multiplication `f ⊗ g ↦ f g` of `R ⊗_{R^S} R`. -/
def bimoduleMultiplication : BimoduleRing k n →+* MvPolynomial (Fin n) k :=
  (Algebra.TensorProduct.lmul' (symmetricSubalgebra (Fin n) k)).toRingHom

/-- The polynomial ring `R` as a module over `R ⊗_{R^S} R`: the element `f ⊗ g` acts as the
multiplication by `f g`. -/
def unitModule : ModuleCat (BimoduleRing k n) :=
  (ModuleCat.restrictScalars (bimoduleMultiplication k n)).obj (.of _ (MvPolynomial (Fin n) k))

variable {k n}

/-- The multiplications of `R ⊗_{R^S} R` and of the tensor product over the polynomials in the sum of
the variables agree. -/
theorem bimoduleMultiplication_toBimoduleRing (s : MellitRing k n) :
    bimoduleMultiplication k n (toBimoduleRing k n s) = multiplication k n s := by
  induction s using MellitRing.induction_on with
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]
  | tmul f g => exact Algebra.TensorProduct.lmul'_apply_tmul f g

/-- A linear map to `R` from the kernel of the multiplication of `R ⊗_{R^S} R` is zero. On the elements
`1 ⊗ f - f ⊗ 1` it is a derivation of `R`, and it vanishes at `x_i`, because the product of the
`x_i - x'_j` with `j ≠ i` kills `x_i - x'_i`. -/
theorem eq_zero_of_ker_bimoduleMultiplication
    (φ : RingHom.ker (bimoduleMultiplication k n) →ₗ[BimoduleRing k n] unitModule k n) : φ = 0 := by
  let d (f : MvPolynomial (Fin n) k) : RingHom.ker (bimoduleMultiplication k n) :=
    ⟨toBimoduleRing k n (.tmul 1 f - .tmul f 1),
      KaehlerDifferential.one_smul_sub_smul_one_mem_ideal (symmetricSubalgebra (Fin n) k) f⟩
  have hd (f) : φ (d f) = 0 := by
    induction f using MvPolynomial.induction_on with
    | C c =>
      have : d (C c) = 0 := Subtype.ext <| by
        change toBimoduleRing k n _ = 0
        rw [map_sub, toBimoduleRing_tmul_one (IsSymmetric.C c), sub_self]
      rw [this, map_zero]
    | add f g hf hg =>
      have : d (f + g) = d f + d g := Subtype.ext <| by
        change toBimoduleRing k n _ = toBimoduleRing k n _ + toBimoduleRing k n _
        rw [← map_add, tmul_add, add_tmul, add_sub_add_comm]
      rw [this, map_add, hf, hg, add_zero]
    | mul_X f i hf =>
      have hX : φ (d (X i)) = 0 := by
        let s : MellitRing k n := ∏ j ∈ Finset.univ.erase i, (.tmul (X i) 1 - .tmul 1 (X j))
        have hs : toBimoduleRing k n s • d (X i) = 0 := Subtype.ext <| by
          change toBimoduleRing k n _ * toBimoduleRing k n _ = 0
          rw [← map_mul, ← neg_sub, mul_neg, map_neg, Finset.prod_erase_mul _ _ (Finset.mem_univ i),
            map_prod, prod_toBimoduleRing, neg_zero]
        have hreg : IsRegular (multiplication k n s) := by
          rw [map_prod]
          refine Finset.prod_induction _ _ (fun _ _ => .mul) isRegular_one fun j hj => ?_
          rw [map_sub, multiplication_tmul, multiplication_tmul, mul_one, one_mul]
          exact isRegular_X_sub_X (Finset.ne_of_mem_erase hj).symm
        let w : MvPolynomial (Fin n) k := φ (d (X i))
        have h : bimoduleMultiplication k n (toBimoduleRing k n s) * w = 0 :=
          (φ.map_smul (toBimoduleRing k n s) (d (X i))).symm.trans
            ((congrArg φ hs).trans (map_zero φ))
        rw [bimoduleMultiplication_toBimoduleRing] at h
        exact hreg.left (h.trans (mul_zero _).symm)
      have : d (f * X i) = toBimoduleRing k n (.tmul 1 (X i)) • d f +
          toBimoduleRing k n (.tmul f 1) • d (X i) := Subtype.ext <| by
        change toBimoduleRing k n _ = toBimoduleRing k n _ * toBimoduleRing k n _ +
          toBimoduleRing k n _ * toBimoduleRing k n _
        rw [← map_mul, ← map_mul, ← map_add, mul_sub, mul_sub]
        simp only [tmul_mul_tmul, one_mul, mul_one]
        rw [mul_comm (X i) f, sub_add_sub_cancel]
      rw [this, map_add, map_smul, map_smul, hf, hX, smul_zero, smul_zero, add_zero]
  refine LinearMap.ext fun ⟨z, hz⟩ => ?_
  have hz' : z ∈ Ideal.span (Set.range fun f => (d f : BimoduleRing k n)) :=
    (KaehlerDifferential.span_range_eq_ideal (symmetricSubalgebra (Fin n) k)
      (MvPolynomial (Fin n) k)).ge hz
  obtain ⟨w, hw, rfl⟩ := (Ideal.span_le (I := (LinearMap.ker φ).map (Submodule.subtype _))).2
    (by rintro _ ⟨f, rfl⟩; exact ⟨d f, hd f, rfl⟩) hz'
  exact hw

variable (k n) in
/-- The `Ext` of degree one of `R` by `R` over `R ⊗_{R^S} R` is zero, for every number of
variables. -/
theorem subsingleton_ext_one_unitModule :
    Subsingleton (Abelian.Ext (unitModule k n) (unitModule k n) 1) := by
  let g : BimoduleRing k n →ₗ[BimoduleRing k n] unitModule k n :=
    { toFun := bimoduleMultiplication k n
      map_add' := map_add _
      map_smul' := map_mul (bimoduleMultiplication k n) }
  have hg : Function.Surjective g := fun f =>
    ⟨toBimoduleRing k n (.tmul f 1), (bimoduleMultiplication_toBimoduleRing _).trans (mul_one _)⟩
  have hS := LinearMap.shortExact_shortComplexKer hg
  have : Projective g.shortComplexKer.X₂ :=
    inferInstanceAs (Projective (ModuleCat.of (BimoduleRing k n) (BimoduleRing k n)))
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := precomp_extClass_surjective_of_projective_X₂ _ hS 0 x
  obtain ⟨f, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 y
  have hf : f = 0 := ModuleCat.hom_ext (eq_zero_of_ker_bimoduleMultiplication f.hom)
  rw [hf, Abelian.Ext.mk₀_zero, map_zero]

end Supplements.Mellit

end
