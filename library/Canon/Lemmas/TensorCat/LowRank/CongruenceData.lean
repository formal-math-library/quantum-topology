import Canon.Lemmas.LowRank.Data
import Canon.Lemmas.TensorCat.PremodularData
import Canon.Lemmas.TensorCat.ModularUnitary
import Canon.Lemmas.TensorCat.ModularRelations
import Canon.Lemmas.TensorCat.FPdimNat
import Canon.Lemmas.ModularData.Integrality

/-!
# The numbers of a modular category over the complex numbers

The fusion rule, the `S`-matrix, the dimensions and the twists of a modular category over `ℂ`
form the data of `ModularData.IsCongruenceData`, once a square root `D` of the global dimension
and a cube root `γ` of the quotient of the Gauss sum by `D` are chosen and the Galois symmetry of
the normalised matrices is known for them.

* `TensorCat.IsRibbon.exists_sq_eq_and_cube_mul_eq`: the numbers `D` and `γ` exist, and `D` is
  not zero.
* `TensorCat.IsModular.isCongruenceData_of_galois`: the data of a modular category are
  congruence data, given the Galois symmetry.
* `TensorCat.IsModular.exists_isCongruenceData_of_galois`: the same with `D` and `γ` chosen.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C] [Fintype (SimpleClass C)]
  [DecidableEq (SimpleClass C)]

omit [DecidableEq (SimpleClass C)] in
/-- The sum of the squares of the dimensions of the simple objects of a pre-modular category
over `ℂ` is not zero. -/
theorem IsRibbon.sum_ribbonScalarDim_sq_ne_zero {θ : 𝟭 C ≅ 𝟭 C} (hR : IsRibbon θ) :
    ∑ x : SimpleClass C, ribbonScalarDim ℂ θ x.out ^ 2 ≠ 0 := by
  have hpre := hR.isPremodularData ℂ
  have hmul := ModularData.dim_mul_dim_eq_sum
    (N := fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
    (one := SimpleClass.unit ℂ C) (S := sMatrix ℂ θ)
    (sMatrix_mul_sMatrix ℂ θ hR.1) (sMatrix_symm ℂ θ) (sMatrix_unit_right ℂ θ)
    (ribbonScalarDim_unit_out ℂ θ hR.1)
  exact ModularData.sum_dim_sq_ne_zero_of_charZero
    (N := fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
    (dual := SimpleClass.dual ℂ) (one := SimpleClass.unit ℂ C)
    hpre.hdual hpre.hfrob hpre.hcomm hmul hpre.hddual hpre.hd1

omit [DecidableEq (SimpleClass C)] in
/-- For a pre-modular category over `ℂ` there are a square root `D` of the global dimension,
which is not zero, and a cube root `γ` of the quotient of the Gauss sum by `D`. -/
theorem IsRibbon.exists_sq_eq_and_cube_mul_eq {θ : 𝟭 C ≅ 𝟭 C} (hR : IsRibbon θ) :
    ∃ D γ : ℂ, D ≠ 0 ∧ D ^ 2 = ∑ x : SimpleClass C, ribbonScalarDim ℂ θ x.out ^ 2 ∧
      γ ^ 3 * D =
        ∑ x : SimpleClass C, ribbonScalarDim ℂ θ x.out ^ 2 * twistScalar ℂ θ x.out := by
  obtain ⟨D, hD⟩ := IsAlgClosed.exists_pow_nat_eq
    (∑ x : SimpleClass C, ribbonScalarDim ℂ θ x.out ^ 2) (n := 2) (by norm_num)
  have hD0 : D ≠ 0 := fun h0 => hR.sum_ribbonScalarDim_sq_ne_zero (by rw [← hD, h0]; ring)
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq
    ((∑ x : SimpleClass C, ribbonScalarDim ℂ θ x.out ^ 2 * twistScalar ℂ θ x.out) / D)
    (n := 3) (by norm_num)
  exact ⟨D, γ, hD0, hD, by rw [hγ, div_mul_cancel₀ _ hD0]⟩

/-- The fusion rule, the `S`-matrix, the dimensions and the twists of a modular category over
`ℂ`, with a square root `D` of the global dimension and a cube root `γ` of the quotient of the
Gauss sum by `D`, are congruence data as soon as the Galois symmetry holds for `D` and `γ`:
every field automorphism `σ` of `ℂ` permutes the rows of `S / D` up to signs and `σ²` permutes
the numbers `θ / γ` in the same way. -/
theorem IsModular.isCongruenceData_of_galois {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ θ) {D γ : ℂ}
    (hD : D ^ 2 = ∑ x : SimpleClass C, ribbonScalarDim ℂ θ x.out ^ 2)
    (hγ : γ ^ 3 * D =
      ∑ x : SimpleClass C, ribbonScalarDim ℂ θ x.out ^ 2 * twistScalar ℂ θ x.out)
    (hgal : ∀ σ : ℂ ≃+* ℂ, ∃ (π : Equiv.Perm (SimpleClass C)) (ε : SimpleClass C → ℂ),
      (∀ x, ε x = 1 ∨ ε x = -1) ∧
      (∀ x y, σ (sMatrix ℂ θ x y / D) = ε x * (sMatrix ℂ θ (π x) y / D)) ∧
      ∀ x, σ (σ (twistScalar ℂ θ x.out / γ)) = twistScalar ℂ θ (π x).out / γ) :
    ModularData.IsCongruenceData
      (fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
      (SimpleClass.dual ℂ) (SimpleClass.unit ℂ C) (sMatrix ℂ θ)
      (fun x => ribbonScalarDim ℂ θ x.out) (fun x => twistScalar ℂ θ x.out) D γ where
  pre := h.1.2.isPremodularData ℂ
  det := h.isUnit_det_sMatrix ℂ
  sq := hD
  cube := hγ
  twist x := h.exists_twistScalar_pow_eq_one ℂ x
  fp := ⟨fun x => FPdim x.out,
    fun x => FrobeniusPerron.one_le_FPdim ℂ x.out (Simple.not_isZero _),
    fun x y => FrobeniusPerron.FPdim_out_mul_out ℂ x y⟩
  galois := hgal

/-- The numbers of a modular category over `ℂ` are congruence data for some square root `D` of
the global dimension and some cube root `γ` of the quotient of the Gauss sum by `D`, as soon as
the Galois symmetry holds for every such pair `D`, `γ`. -/
theorem IsModular.exists_isCongruenceData_of_galois {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ θ)
    (hgal : ∀ D γ : ℂ, D ^ 2 = ∑ x : SimpleClass C, ribbonScalarDim ℂ θ x.out ^ 2 →
      γ ^ 3 * D =
        ∑ x : SimpleClass C, ribbonScalarDim ℂ θ x.out ^ 2 * twistScalar ℂ θ x.out →
      ∀ σ : ℂ ≃+* ℂ, ∃ (π : Equiv.Perm (SimpleClass C)) (ε : SimpleClass C → ℂ),
        (∀ x, ε x = 1 ∨ ε x = -1) ∧
        (∀ x y, σ (sMatrix ℂ θ x y / D) = ε x * (sMatrix ℂ θ (π x) y / D)) ∧
        ∀ x, σ (σ (twistScalar ℂ θ x.out / γ)) = twistScalar ℂ θ (π x).out / γ) :
    ∃ D γ : ℂ, ModularData.IsCongruenceData
      (fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
      (SimpleClass.dual ℂ) (SimpleClass.unit ℂ C) (sMatrix ℂ θ)
      (fun x => ribbonScalarDim ℂ θ x.out) (fun x => twistScalar ℂ θ x.out) D γ := by
  obtain ⟨D, γ, -, hD, hγ⟩ := h.1.2.exists_sq_eq_and_cube_mul_eq
  exact ⟨D, γ, h.isCongruenceData_of_galois hD hγ (hgal D γ hD hγ)⟩

end TensorCat
