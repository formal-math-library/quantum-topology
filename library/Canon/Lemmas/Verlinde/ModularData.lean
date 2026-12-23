/-
The S-matrix of the category of a quantum group by the alternants of Kac and Peterson.
-/
import Canon.Lemmas.FurtherProofs.PushPull.Verlinde.RowOrthogonality
import Canon.Lemmas.Verlinde.SMatrix
import Canon.TensorCat.ModularTensorCategory

/-!
# The category of a quantum group as a modular tensor category

Let `C` be the Cartan datum of a simple Lie algebra, `k` a level and `ℓ = k + h^∨`.  The entries of
the `S`-matrix of the category of the quantum group are the quotients of the alternants of Kac and
Peterson by the alternant of `ρ` and `ρ`.  By the orthogonality of the alternants the matrix is
invertible, so the category is a modular tensor category.

## Main results

* `Verlinde.exists_equiv_alternant`
-/

open CategoryTheory MonoidalCategory QuantumGroup Matrix

universe v

namespace Verlinde

open AlcoveComplex

variable {I : Type v} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- **The modular data of the category of a quantum group at level `k`**: the simple classes are
labelled by the weights of level `k`, the twist of `x` is `q ^ (x, x + 2ρ)`, the dimensions and the
entries of the S-matrix are quotients of alternants, and the category is a modular tensor category. -/
theorem exists_equiv_alternant (hC : C.IsSimple) (k : ℕ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index)))
    [BraidedCategory (Tilting.quantumGroupCategory C (s ^ C.index))]
    [RightRigidCategory (Tilting.quantumGroupCategory C (s ^ C.index))]
    {θ : 𝟭 (Tilting.quantumGroupCategory C (s ^ C.index)) ≅
      𝟭 (Tilting.quantumGroupCategory C (s ^ C.index))}
    (hθ : Tilting.quantumGroupCategory.IsRMatrixRibbon C s θ) (hrib : TensorCat.IsRibbon θ) :
    ∃ e : {σ // σ ∈ levelWeights C k} ≃
        TensorCat.SimpleClass (Tilting.quantumGroupCategory C (s ^ C.index)),
      TensorCat.IsModularTensorCategory ℂ θ ∧
      (∀ x, TensorCat.twistScalar ℂ θ (e x).out =
        ((s ^ (C.scaledWeightForm x.1 x.1 + 2 * C.scaledWeightForm x.1 C.rho) : ℂˣ) : ℂ)) ∧
      (∀ x, TensorCat.ribbonScalarDim ℂ θ (e x).out =
        alternant C (k + C.dualCoxeterNumber) (x.1 + C.rho) C.rho /
          alternant C (k + C.dualCoxeterNumber) C.rho C.rho) ∧
      ∀ x y, TensorCat.sMatrix ℂ θ (e x) (e y) =
        alternant C (k + C.dualCoxeterNumber) (x.1 + C.rho) (y.1 + C.rho) /
          alternant C (k + C.dualCoxeterNumber) C.rho C.rho := by
  classical
  obtain ⟨e, hd, ht, hS⟩ := exists_equiv_scalars_eq C hC k hs hθ
  have hle : C.dualCoxeterNumber ≤ k + C.dualCoxeterNumber := Nat.le_add_left _ _
  have hfus := (Tilting.quantumGroupCategory.isFusion_of_eq_exp C hC hle
    (by rw [hs, Nat.cast_add])).1
  have hsimp := fun x y => simpleClass_mul_alternant hC (k := k) x y
  set ℓ := k + C.dualCoxeterNumber
  have hℓ : 0 < ℓ := Nat.add_pos_right k (Nat.succ_pos _)
  have hs0 : (C.sinWeylProduct (C.lacingNumber * ℓ) C.rho : ℂ) ≠ 0 := by
    have h := hC.sinWeylProduct_add_rho_pos (fun i => (hC.d_dvd_lacingNumber i).mul_right ℓ)
      (Tilting.zero_mem_alcove_lacingNumber_mul hC hle)
    rw [zero_add] at h
    exact Complex.ofReal_ne_zero.2 h.ne'
  have h0 : alternant C ℓ C.rho C.rho ≠ 0 := by
    rw [alternant_rho_eq_sinWeylProduct hC hℓ]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)) hs0
  have hdim : ∀ x, TensorCat.ribbonScalarDim ℂ θ (e x).out =
      alternant C ℓ (x.1 + C.rho) C.rho / alternant C ℓ C.rho C.rho := fun x => by
    rw [hd, eq_div_iff h0, alternant_comm ℓ (x.1 + C.rho), alternant_rho_eq_sinWeylProduct hC hℓ,
      alternant_rho_eq_sinWeylProduct hC hℓ, CartanDatum.sinWeylDim, Complex.ofReal_div]
    field_simp
  have hent : ∀ x y, TensorCat.sMatrix ℂ θ (e x) (e y) =
      alternant C ℓ (x.1 + C.rho) (y.1 + C.rho) / alternant C ℓ C.rho C.rho := fun x y => by
    rw [hS, eq_div_iff h0, alternant_comm ℓ (x.1 + C.rho), ← hsimp,
      alternant_rho_eq_sinWeylProduct hC hℓ, alternant_rho_eq_sinWeylProduct hC hℓ,
      CartanDatum.sinWeylDim, Complex.ofReal_div]
    field_simp
  let _ := Fintype.ofEquiv _ e
  refine ⟨e, ⟨⟨hfus, hrib⟩, inferInstance, ?_⟩, ht, hdim, hent⟩
  -- by the orthogonality relations the matrix times its adjoint is a scalar
  set M := (TensorCat.sMatrix ℂ θ).submatrix e e
  obtain ⟨c, hc, hM⟩ : ∃ c : ℂ, c ≠ 0 ∧ M * Mᴴ = c • 1 := by
    refine ⟨classNumber C k / (alternant C ℓ C.rho C.rho *
      (starRingEnd ℂ) (alternant C ℓ C.rho C.rho)), div_ne_zero (classNumber_ne_zero hC k)
        (mul_ne_zero h0 ((map_ne_zero _).2 h0)), ?_⟩
    ext x y
    have h := sum_alternant_mul_conj hC hle (mem_levelWeights_iff_mem_alcove hC) x.2 y.2
    rw [← Finset.sum_coe_sort] at h
    simp only [M, mul_apply, submatrix_apply, conjTranspose_apply, hent, Matrix.smul_apply,
      one_apply, star_div₀, div_mul_div_comm, ← Finset.sum_div, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    refine (congrArg (· / _) h).trans ?_
    simp only [ite_div, zero_div, Subtype.ext_iff]
    rfl
  refine (isUnit_submatrix_equiv e e).1 (IsUnit.of_mul_eq_one (c⁻¹ • Mᴴ)
    ((Matrix.mul_smul M c⁻¹ Mᴴ).trans ?_))
  rw [hM, smul_smul, inv_mul_cancel₀ hc, one_smul]

end Verlinde
