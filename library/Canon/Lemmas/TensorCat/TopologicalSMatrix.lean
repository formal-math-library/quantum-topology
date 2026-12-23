import Canon.TensorCat.TopologicalSMatrix
import Canon.Lemmas.TensorCat.GaussSumPositive
import Canon.Lemmas.TensorCat.ModularRep
import Canon.Lemmas.TensorCat.ModularUnitary
import Canon.Lemmas.TensorCat.VecG.DimensionSum
import Canon.Lemmas.QuantumSl2.IsingDimensions

/-!
# The topological S-matrix: first properties

The topological S-matrix `TensorCat.topologicalSMatrix θ` has the entries
`s_{a b} = D⁻¹ Tr(c_{b^*, a} ∘ c_{a, b^*})` with `D = √(∑ d_c ^ 2)`.  The lemmas are stated for
a real number `D ≥ 0` with `D ^ 2 = ∑ d_c ^ 2`; in a pre-modular category over `ℂ` there is
exactly such a number and it is positive.

* `TensorCat.topologicalSMatrix_eq_inv_mul_dualSMatrix`: `s_{a b} = D⁻¹ s_{b^*, a}`, the entry
  of `TensorCat.dualSMatrix`.
* `TensorCat.IsPremodular.topologicalSMatrix_symm`, `topologicalSMatrix_unit_left`,
  `topologicalSMatrix_eq_sum`, `topologicalSMatrix_mul_topologicalSMatrix`: the symmetry, the
  row of the unit `s_{1 x} = d_x / D`, the expansion over fusion channels and the rule
  `s_{a x} s_{b x} = s_{1 x} ∑ N_{a b}^c s_{c x}`.
* `TensorCat.IsModular.topologicalSMatrix_mem_unitaryGroup`: in a modular category the matrix
  is unitary.
* `TensorCat.VecG.topologicalSMatrix_twist`: the entries for the graded vector spaces of a
  finite abelian group with an abelian 3-cocycle, `(√|G|)⁻¹ c(g, h⁻¹) c(h⁻¹, g)`.
* `QuantumSl2.FundamentalQuotient.topologicalSMatrix_eq_of_eq_exp_sixteenth`: for quantum `sl₂`
  at `s = exp (2 π i / 16)` the total quantum dimension is `2`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Fintype (SimpleClass C)]

/-- The entry of the topological S-matrix, with the trace of the double braiding written as
`TensorCat.sPairing`. -/
theorem topologicalSMatrix_apply (θ : 𝟭 C ≅ 𝟭 C) (a b : SimpleClass C) :
    topologicalSMatrix θ a b =
      ((Real.sqrt (∑ c : SimpleClass C, ribbonScalarDim ℂ θ c.out ^ 2).re : ℝ) : ℂ)⁻¹ *
        endScalar ℂ (sPairing θ a.out (b.outᘁ : C)) :=
  rfl

/-- A real number `D ≥ 0` whose square is the sum of the squares of the dimensions is the
square root in the definition of the topological S-matrix. -/
theorem sqrt_re_sum_ribbonScalarDim_sq (θ : 𝟭 C ≅ 𝟭 C) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : (D : ℂ) ^ 2 = ∑ c : SimpleClass C, ribbonScalarDim ℂ θ c.out ^ 2) :
    Real.sqrt (∑ c : SimpleClass C, ribbonScalarDim ℂ θ c.out ^ 2).re = D := by
  rw [← hD, ← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_sq hD0]

/-- The entry `s_{a b}` of the topological S-matrix is `D⁻¹ s_{b^*, a}`, for the matrix
`(s_{x^*, y})` of `TensorCat.dualSMatrix` and the real number `D ≥ 0` with
`D ^ 2 = ∑ d_c ^ 2`. -/
theorem topologicalSMatrix_eq_inv_mul_dualSMatrix (θ : 𝟭 C ≅ 𝟭 C) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : (D : ℂ) ^ 2 = ∑ c : SimpleClass C, ribbonScalarDim ℂ θ c.out ^ 2)
    (a b : SimpleClass C) :
    topologicalSMatrix θ a b = (D : ℂ)⁻¹ * dualSMatrix ℂ θ b a := by
  rw [topologicalSMatrix_apply, sqrt_re_sum_ribbonScalarDim_sq θ hD0 hD, sPairing_symm,
    dualSMatrix_apply]

/-- In a pre-modular category over `ℂ` the sum of the squares of the dimensions of the simple
objects is the square of a positive real number. -/
theorem IsPremodular.exists_pos_sq_eq_sum {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular ℂ θ) :
    ∃ D : ℝ, 0 < D ∧ (D : ℂ) ^ 2 = ∑ c : SimpleClass C, ribbonScalarDim ℂ θ c.out ^ 2 := by
  obtain ⟨r, hr0, hr⟩ := h.exists_pos_map_premodularDim (RingHom.id ℂ)
  refine ⟨Real.sqrt r, Real.sqrt_pos.2 hr0, ?_⟩
  rw [← Complex.ofReal_pow, Real.sq_sqrt hr0.le, ← hr, RingHom.id_apply,
    IsPremodular.premodularDim_eq_sum ℂ h]

end General

section Premodular

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Fintype (SimpleClass C)] [IsFusion ℂ C]
  {θ : 𝟭 C ≅ 𝟭 C}

/-- In a fusion category the entry `s_{a b}` of the topological S-matrix is
`D⁻¹ s_{a, b^*}`, for the S-matrix `(s_{x, y})` of `TensorCat.sMatrix`, the dual class `b^*`
and the real number `D ≥ 0` with `D ^ 2 = ∑ d_c ^ 2`. -/
theorem topologicalSMatrix_eq_inv_mul_sMatrix (θ : 𝟭 C ≅ 𝟭 C) {D : ℝ}
    (hD0 : 0 ≤ D) (hD : (D : ℂ) ^ 2 = ∑ c : SimpleClass C, ribbonScalarDim ℂ θ c.out ^ 2)
    (a b : SimpleClass C) :
    topologicalSMatrix θ a b = (D : ℂ)⁻¹ * sMatrix ℂ θ a (SimpleClass.dual ℂ b) := by
  rw [topologicalSMatrix_eq_inv_mul_dualSMatrix θ hD0 hD, dualSMatrix_apply_eq_sMatrix,
    sMatrix_symm]

/-- The topological S-matrix of a pre-modular category is symmetric. -/
theorem IsRibbon.topologicalSMatrix_symm (h : IsRibbon θ) (a b : SimpleClass C) :
    topologicalSMatrix θ a b = topologicalSMatrix θ b a := by
  obtain ⟨D, hD0, hD⟩ := IsPremodular.exists_pos_sq_eq_sum (θ := θ) ⟨inferInstance, h⟩
  rw [topologicalSMatrix_eq_inv_mul_dualSMatrix θ hD0.le hD,
    topologicalSMatrix_eq_inv_mul_dualSMatrix θ hD0.le hD, h.dualSMatrix_symm ℂ]

/-- The topological S-matrix of a pre-modular category is unchanged when both labels are
replaced by their duals. -/
theorem IsRibbon.topologicalSMatrix_dual_dual (h : IsRibbon θ) (a b : SimpleClass C) :
    topologicalSMatrix θ (SimpleClass.dual ℂ a) (SimpleClass.dual ℂ b) =
      topologicalSMatrix θ a b := by
  obtain ⟨D, hD0, hD⟩ := IsPremodular.exists_pos_sq_eq_sum (θ := θ) ⟨inferInstance, h⟩
  rw [topologicalSMatrix_eq_inv_mul_sMatrix θ hD0.le hD,
    topologicalSMatrix_eq_inv_mul_sMatrix θ hD0.le hD, SimpleClass.dual_dual,
    ← h.sMatrix_dual_dual ℂ a (SimpleClass.dual ℂ b), SimpleClass.dual_dual]

/-- The row of the unit of the topological S-matrix of a pre-modular category:
`s_{1 x} = d_x / D`. -/
theorem IsRibbon.topologicalSMatrix_unit_left (h : IsRibbon θ) {D : ℝ}
    (hD0 : 0 ≤ D) (hD : (D : ℂ) ^ 2 = ∑ c : SimpleClass C, ribbonScalarDim ℂ θ c.out ^ 2)
    (x : SimpleClass C) :
    topologicalSMatrix θ (SimpleClass.unit ℂ C) x = ribbonScalarDim ℂ θ x.out / D := by
  rw [topologicalSMatrix_eq_inv_mul_dualSMatrix θ hD0 hD, h.dualSMatrix_unit_right ℂ,
    div_eq_inv_mul]

/-- The expansion of the topological S-matrix of a pre-modular category over the fusion
channels: `s_{a b} = D⁻¹ ∑_c N_{a b^*}^c d_c θ_c / (θ_a θ_b)`. -/
theorem IsRibbon.topologicalSMatrix_eq_sum (h : IsRibbon θ) {D : ℝ}
    (hD0 : 0 ≤ D) (hD : (D : ℂ) ^ 2 = ∑ c : SimpleClass C, ribbonScalarDim ℂ θ c.out ^ 2)
    (a b : SimpleClass C) :
    topologicalSMatrix θ a b =
      (D : ℂ)⁻¹ * ∑ c : SimpleClass C,
        (fusionCoeff ℂ a.out (SimpleClass.dual ℂ b).out c.out : ℂ) *
          ribbonScalarDim ℂ θ c.out * twistScalar ℂ θ c.out /
            (twistScalar ℂ θ a.out * twistScalar ℂ θ b.out) := by
  have ha : twistScalar ℂ θ a.out ≠ 0 := twistScalar_out_ne_zero ℂ θ a
  have hb : twistScalar ℂ θ b.out ≠ 0 := twistScalar_out_ne_zero ℂ θ b
  have key := h.1.twistScalar_mul_twistScalar_mul_sMatrix ℂ a (SimpleClass.dual ℂ b)
  rw [h.twistScalar_dual_out ℂ b] at key
  rw [topologicalSMatrix_eq_inv_mul_sMatrix θ hD0 hD, ← Finset.sum_div]
  congr 1
  rw [eq_div_iff (mul_ne_zero ha hb), mul_comm, key]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- The rows of the topological S-matrix of a pre-modular category are, up to the factor
`s_{1 x}`, characters of the fusion rules: `s_{a x} s_{b x} = s_{1 x} ∑_c N_{a b}^c s_{c x}`. -/
theorem IsRibbon.topologicalSMatrix_mul_topologicalSMatrix (h : IsRibbon θ)
    (a b x : SimpleClass C) :
    topologicalSMatrix θ a x * topologicalSMatrix θ b x =
      topologicalSMatrix θ (SimpleClass.unit ℂ C) x *
        ∑ c : SimpleClass C, (fusionCoeff ℂ a.out b.out c.out : ℂ) * topologicalSMatrix θ c x := by
  obtain ⟨D, hD0, hD⟩ := IsPremodular.exists_pos_sq_eq_sum (θ := θ) ⟨inferInstance, h⟩
  have key := sMatrix_mul_sMatrix ℂ θ h.1 (SimpleClass.dual ℂ x) a b
  rw [h.ribbonScalarDim_dual_out ℂ x] at key
  simp only [topologicalSMatrix_eq_inv_mul_dualSMatrix θ hD0.le hD, dualSMatrix_apply_eq_sMatrix]
  rw [sMatrix_unit_right, h.ribbonScalarDim_dual_out ℂ x, mul_mul_mul_comm, key]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

end Premodular

section Modular

/-- The matrix of an involution of the labels is unitary. -/
theorem ModularData.dualMatrix_mem_unitaryGroup {I : Type*} [Fintype I] [DecidableEq I]
    {dual : I → I} (hdual : Function.Involutive dual) :
    ModularData.dualMatrix ℂ dual ∈ Matrix.unitaryGroup I ℂ := by
  have hstar : star (ModularData.dualMatrix ℂ dual) = ModularData.dualMatrix ℂ dual := by
    ext x y
    rw [Matrix.star_apply, ModularData.dualMatrix_apply, ModularData.dualMatrix_apply]
    by_cases h : y = dual x
    · rw [if_pos h, if_pos (by rw [h, hdual x]), star_one]
    · rw [if_neg h, if_neg (fun h' => h (by rw [h', hdual y])), star_zero]
  rw [Matrix.mem_unitaryGroup_iff, hstar, ModularData.dualMatrix_mul_self hdual]

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Fintype (SimpleClass C)]
  [DecidableEq (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C}

/-- The topological S-matrix of a modular category over `ℂ` is unitary: it is the unitary matrix
`D⁻¹ (s_{x, y})` multiplied by the matrix of the duality of the labels. -/
theorem IsModular.topologicalSMatrix_mem_unitaryGroup (h : IsModular ℂ θ) :
    topologicalSMatrix θ ∈ Matrix.unitaryGroup (SimpleClass C) ℂ := by
  have := h.1.1
  obtain ⟨D, hD0, hD⟩ := IsPremodular.exists_pos_sq_eq_sum h.1
  have hS := h.inv_smul_sMatrix_mem_unitaryGroup hD
  have hP := ModularData.dualMatrix_mem_unitaryGroup (SimpleClass.dual_involutive ℂ (C := C))
  have hEq : topologicalSMatrix θ =
      ((D : ℂ)⁻¹ • sMatrix ℂ θ) * ModularData.dualMatrix ℂ (SimpleClass.dual ℂ) := by
    ext a b
    rw [ModularData.mul_dualMatrix_apply, Matrix.smul_apply, smul_eq_mul,
      topologicalSMatrix_eq_inv_mul_sMatrix θ hD0.le hD]
  rw [hEq]
  exact mul_mem hS hP

end Modular

namespace VecG

open groupCohomology groupCohomology.mulAbelianCocycles₃

variable {G : Type v} [CommGroup G] [Fintype G] (ζ : mulAbelianCocycles₃ G ℂˣ)
  [Fintype (SimpleClass (VecG ℂ (toCocycle ζ)))]

/-- The total quantum dimension of the graded vector spaces of a finite abelian group `G` is
`√|G|`: the topological S-matrix is `(√|G|)⁻¹` times the transpose of the matrix
`(s_{x^*, y})`. -/
theorem topologicalSMatrix_twist_eq (a b : SimpleClass (VecG ℂ (toCocycle ζ))) :
    topologicalSMatrix (twist ζ) a b =
      ((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ * dualSMatrix ℂ (twist ζ) b a := by
  have hD : ((Real.sqrt (Fintype.card G) : ℝ) : ℂ) ^ 2 =
      ∑ c : SimpleClass (VecG ℂ (toCocycle ζ)), ribbonScalarDim ℂ (twist ζ) c.out ^ 2 := by
    rw [sum_ribbonScalarDim_sq_twist, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  exact topologicalSMatrix_eq_inv_mul_dualSMatrix (twist ζ) (Real.sqrt_nonneg _) hD a b

/-- The topological S-matrix of the graded vector spaces of a finite abelian group `G` with the
braiding `c` of an abelian 3-cocycle: the entry at the classes of `g` and `h` is
`(√|G|)⁻¹ c(h⁻¹, g) c(g, h⁻¹)`. -/
theorem topologicalSMatrix_twist (g h : G) :
    topologicalSMatrix (twist ζ) (simpleClassEquiv ℂ (toCocycle ζ) g)
        (simpleClassEquiv ℂ (toCocycle ζ) h) =
      ((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ * ((ζ.1.2 h⁻¹ g : ℂ) * (ζ.1.2 g h⁻¹ : ℂ)) := by
  rw [topologicalSMatrix_twist_eq, dualSMatrix_apply, endScalar_sPairing_twist_rightDual_out]

end VecG

end TensorCat

namespace QuantumSl2

namespace FundamentalQuotient

open CategoryTheory MonoidalCategory TensorCat

/-- The total quantum dimension of the quotient category of quantum `sl₂` at
`s = exp (2 π i / 16)` is `2`: the topological S-matrix is one half of the transpose of the
matrix `(s_{x^*, y})`. -/
theorem topologicalSMatrix_eq_of_eq_exp_sixteenth {s : ℂˣ}
    [Fintype (SimpleClass (FundamentalQuotient s))]
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 16))
    (a b : SimpleClass (FundamentalQuotient s)) :
    topologicalSMatrix (twist s) a b = (2 : ℂ)⁻¹ * dualSMatrix ℂ (twist s) b a := by
  have hD : (((2 : ℝ) : ℂ)) ^ 2 =
      ∑ c : SimpleClass (FundamentalQuotient s), ribbonScalarDim ℂ (twist s) c.out ^ 2 := by
    rw [sum_ribbonScalarDim_sq_of_four (isPrimitiveRoot_pow_four_of_eq_exp_sixteenth hs)]
    norm_num
  have h := topologicalSMatrix_eq_inv_mul_dualSMatrix (twist s) zero_le_two hD a b
  rwa [Complex.ofReal_ofNat] at h

end FundamentalQuotient

end QuantumSl2
