/-
The Gauss sum of the category of quantum `so(2n + 1)` at a level.
-/
import Canon.Hopf.FRT.Classical.Datum
import Canon.Lemmas.QuantumGroup.LevelParameter
import Canon.Lemmas.TensorCat.OrthogonalLevel.GaussSumAlcove
import Canon.Lemmas.Tilting.LowRank.FrobeniusPerron
import Canon.Lemmas.Tilting.LowRank.Twist

/-!
# The Gauss sum of quantum `so(2n + 1)` at a level

At `q = exp(πi/(dκ))` the Gauss sum of the category of a quantum group is a sum over the Weyl
alcove.  For `so(2n + 1)`, `n ≥ 2`, at level `k`, where `κ = k + 2n - 1`, it is a positive multiple
of `exp (2πi c / 8)` with the central charge `c = k n (2n + 1) / κ`.  At the level `k = 2n + 1` this
is `c = (2n + 1)² / 4`, so the sixteenth power of the Gauss sum is negative.

## Main results

* `TensorCat.OrthogonalLevel.isPositiveTwist_levelRMatrixRoot`: the dimensions are positive.
* `TensorCat.OrthogonalLevel.gaussSum_eq_finsum`: the Gauss sum as a sum over the alcove.
* `TensorCat.OrthogonalLevel.exists_pos_gaussSum_typeB`: the central charge of `so(2n + 1)`.
* `TensorCat.OrthogonalLevel.exists_neg_gaussSum_pow`: the sixteenth power at the level `2n + 1`.
-/

open CategoryTheory MonoidalCategory
open QuantumGroup QuantumGroup.CartanDatum QuantumGroup.CartanDatum.FiniteTypes
open Metaplectic (typeBSineProduct)
open Tilting

universe v

namespace TensorCat.OrthogonalLevel

section General

variable {I : Type v} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The twist of the R-matrix is a ribbon structure for every choice of the duals. -/
theorem isRibbon_of_isRMatrixRibbon {s : ℂˣ}
    [BraidedCategory (quantumGroupCategory C (s ^ C.index))]
    [r : RightRigidCategory (quantumGroupCategory C (s ^ C.index))]
    {θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))}
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ) : IsRibbon θ := by
  obtain ⟨r', h⟩ := hθ.exists_isRibbon
  exact (isRibbon_iff_of_rightRigid r' r θ).1 h

/-- The category of a simple Lie algebra at a level has positive dimensions. -/
theorem isPositiveTwist_levelRMatrixRoot (hC : C.IsSimple) (k : ℕ)
    [BraidedCategory (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index))]
    [RightRigidCategory (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index))]
    {Θ : 𝟭 (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)) ≅
      𝟭 (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index))}
    (hΘ : quantumGroupCategory.IsRMatrixRibbon C (C.levelRMatrixRoot k) Θ) :
    IsPositiveTwist (RingHom.id ℂ) Θ :=
  quantumGroupCategory.isPositiveTwist C hC (Nat.le_add_left _ k)
    ((C.levelRMatrixRoot_val k).trans (by push_cast; rfl)) hΘ (isRibbon_of_isRMatrixRibbon hΘ)

/-- **The Gauss sum of the category of a quantum group.**  At `q = exp(πi/(dκ))` the Gauss sum of
the ribbon structure of the R-matrix is the sum over the weights `x` of the Weyl alcove of the
twists `q ^ (x, x + 2ρ)` times the squares of Weyl's quotients. -/
theorem gaussSum_eq_finsum (hC : C.IsSimple) {κ : ℕ} (hκ : C.dualCoxeterNumber ≤ κ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index)))
    [BraidedCategory (quantumGroupCategory C (s ^ C.index))]
    [RightRigidCategory (quantumGroupCategory C (s ^ C.index))]
    {θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))}
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ) :
    gaussSum ℂ θ 1 = ∑ᶠ x ∈ C.alcove (C.lacingNumber * κ),
      ((s ^ (C.scaledWeightForm x x + 2 * C.scaledWeightForm x C.rho) : ℂˣ) : ℂ) *
        (C.sinWeylDim (C.lacingNumber * κ) x : ℂ) ^ 2 := by
  have hord := (orderOf_of_eq_exp C hC hκ hs).2
  obtain ⟨hfus, hex, -, -⟩ := quantumGroupCategory.isFusion_of_eq_exp C hC hκ hs
  obtain ⟨φ, hφ⟩ : ∃ φ : C.alcove (C.lacingNumber * κ) ≃
      SimpleClass (quantumGroupCategory C (s ^ C.index)),
      ∀ (x : C.alcove (C.lacingNumber * κ))
        (T : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory),
        IsIndecomposableTilting C (s ^ C.index) x.1 T.obj →
          Nonempty ((φ x).out ≅ (quantumGroupCategory.functor C (s ^ C.index)).obj T) := by
    have h := quantumGroupCategory.exists_equiv_simpleClass C (s ^ C.index) hC
      (fun hn => absurd (hord ▸ Dvd.intro κ rfl) hn)
      (fun _ => by rw [hord, Nat.mul_div_cancel_left κ hC.lacingNumber_pos]; exact hκ)
    rw [hord] at h
    exact h
  rw [IsPremodular.gaussSum_eq ⟨hfus, isRibbon_of_isRMatrixRibbon hθ⟩, gaussSumAux,
    ← finsum_comp_equiv φ, ← finsum_set_coe_eq_finsum_mem]
  refine finsum_congr fun x => ?_
  obtain ⟨T, hT⟩ := (hex x.1 x.2).1
  obtain ⟨e⟩ := hφ x T hT
  have h0 : 𝟙 ((quantumGroupCategory.functor C (s ^ C.index)).obj T) ≠ 0 := fun h =>
    id_nonzero (φ x).out (by
      rw [← e.hom_inv_id, ← Category.comp_id e.hom, h, Limits.comp_zero, Limits.zero_comp])
  rw [Units.val_one, zpow_one, twistScalar_eq_of_iso ℂ θ e, ribbonScalarDim_eq_of_iso ℂ θ e,
    quantumGroupCategory.twistScalar_functor_obj C s hC hθ (by rw [hord]; exact x.2) hT h0,
    quantumGroupCategory.ribbonScalarDim_functor_obj_eq_sinWeylDim C hC hκ hs hθ x.2 hT]

end General

variable {n κ : ℕ}

/-- The invariant form of type `B` on the weights in orthogonal coordinates. -/
theorem two_mul_scaledWeightForm_typeB (x y : Fin n → ℤ) :
    2 * (typeB n).scaledWeightForm x y =
      (typeB n).index * ∑ a, weightCoord x a * weightCoord y a := by
  set D := (typeB n).index with hD
  have hD0 : D ≠ 0 := (typeB n).index_ne_zero (isFiniteType_typeB n)
  have h1 := (typeB n).scaledWeightForm_toWeight_left ((typeB n).cartan.adjugate.mulVec x) y
  have h2 : ∀ a, 2 * epsCoord ((typeB n).cartan.adjugate.mulVec x) a = D * weightCoord x a :=
    fun a => by
    rw [← weightCoord_toWeight, toWeight_adjugate_mulVec, ← hD]
    simp only [weightCoord, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  rw [toWeight_adjugate_mulVec, scaledWeightForm_smul_left, form_typeB, ← hD] at h1
  rw [mul_left_cancel₀ hD0 h1, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [← mul_assoc, h2, mul_assoc]

/-- **The Gauss sum of quantum `so(2n + 1)`.**  At the level `k` it is a positive multiple of
`exp (2πi c / 8)` for the central charge `c = k N (2N + 1) / κ`, with `N = n + 2` the rank and
`κ = k + 2N - 1`. -/
theorem exists_pos_gaussSum_typeB (hκ : 2 * n + 3 ≤ κ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      ((typeB (n + 2)).lacingNumber * κ * (typeB (n + 2)).index)))
    [BraidedCategory (quantumGroupCategory (typeB (n + 2)) (s ^ (typeB (n + 2)).index))]
    [RightRigidCategory (quantumGroupCategory (typeB (n + 2)) (s ^ (typeB (n + 2)).index))]
    {θ : 𝟭 (quantumGroupCategory (typeB (n + 2)) (s ^ (typeB (n + 2)).index)) ≅
      𝟭 (quantumGroupCategory (typeB (n + 2)) (s ^ (typeB (n + 2)).index))}
    (hθ : quantumGroupCategory.IsRMatrixRibbon (typeB (n + 2)) s θ) : ∃ R : ℝ, 0 < R ∧
    gaussSum ℂ θ 1 = R * Complex.exp (Real.pi * Complex.I *
      ((κ - (2 * ((n + 2 : ℕ) : ℂ) - 1)) * (n + 2 : ℕ) * (2 * ((n + 2 : ℕ) : ℂ) + 1) / κ) / 4) := by
  obtain ⟨R, hR, h⟩ := exists_pos_finsum_alcove_eq hκ
  have hC := isSimple_typeB (n := n)
  have hκ' : (typeB (n + 2)).dualCoxeterNumber ≤ κ := by rw [dualCoxeterNumber_typeB]; exact hκ
  have hκ0 : (κ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hD0 : ((typeB (n + 2)).index : ℂ) ≠ 0 :=
    Int.cast_ne_zero.2 ((typeB (n + 2)).index_ne_zero hC.1)
  set P := typeBSineProduct κ (weightCoord (typeB (n + 2)).rho) with hP
  have hW : ∀ y : Fin (n + 2) → ℤ,
      (typeB (n + 2)).sinWeylProduct ((typeB (n + 2)).lacingNumber * κ) y =
        typeBSineProduct κ (weightCoord y) := fun y => by
    rw [sinWeylProduct_typeB, lacingNumber_typeB, typeBSineProduct,
      show ((2 * κ : ℕ) : ℝ) = 2 * (κ : ℝ) by push_cast; rfl]
    rfl
  have hPpos : 0 < P := by
    have h := hC.sinWeylProduct_add_rho_pos (fun i => (hC.d_dvd_lacingNumber i).mul_right κ)
      (zero_mem_alcove_lacingNumber_mul hC hκ')
    rwa [zero_add, hW] at h
  have hρ : ∑ a, (weightCoord (typeB (n + 2)).rho a : ℂ) ^ 2 =
      (n + 2 : ℕ) * (4 * ((n + 2 : ℕ) : ℂ) ^ 2 - 1) / 3 := by
    rw [← sum_sq_odd, ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := a.isLt
    rw [weightCoord_rho, Fin.revPerm_apply, Fin.val_rev, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hterm : ∀ x : Fin (n + 2) → ℤ,
      ((s ^ ((typeB (n + 2)).scaledWeightForm x x +
        2 * (typeB (n + 2)).scaledWeightForm x (typeB (n + 2)).rho) : ℂˣ) : ℂ) *
        ((typeB (n + 2)).sinWeylDim ((typeB (n + 2)).lacingNumber * κ) x : ℂ) ^ 2 =
      Complex.exp (-(Real.pi * Complex.I *
        ((n + 2 : ℕ) * (4 * ((n + 2 : ℕ) : ℂ) ^ 2 - 1) / 3) / (4 * κ))) / (P : ℂ) ^ 2 *
        levelTerm κ (weightCoord (x + (typeB (n + 2)).rho)) := fun x => by
    have h1 := two_mul_scaledWeightForm_typeB x x
    have h2 := two_mul_scaledWeightForm_typeB x (typeB (n + 2)).rho
    have h3 : ∑ a, (weightCoord (x + (typeB (n + 2)).rho) a : ℂ) ^ 2 =
        ∑ a, (weightCoord x a : ℂ) ^ 2 +
          2 * ∑ a, (weightCoord x a : ℂ) * weightCoord (typeB (n + 2)).rho a +
          ∑ a, (weightCoord (typeB (n + 2)).rho a : ℂ) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [weightCoord_add]
      push_cast
      ring
    have h4 : ((s ^ ((typeB (n + 2)).scaledWeightForm x x +
        2 * (typeB (n + 2)).scaledWeightForm x (typeB (n + 2)).rho) : ℂˣ) : ℂ) =
        Complex.exp (-(Real.pi * Complex.I *
          ((n + 2 : ℕ) * (4 * ((n + 2 : ℕ) : ℂ) ^ 2 - 1) / 3) / (4 * κ))) *
        Complex.exp (Real.pi * Complex.I *
          (∑ a, (weightCoord (x + (typeB (n + 2)).rho) a : ℂ) ^ 2) / (4 * κ)) := by
      have h1' := congrArg (fun z : ℤ => (z : ℂ)) h1
      have h2' := congrArg (fun z : ℤ => (z : ℂ)) h2
      push_cast [← sq] at h1' h2'
      rw [Units.val_zpow_eq_zpow_val, hs, ← Complex.exp_int_mul, ← Complex.exp_add, h3, hρ,
        lacingNumber_typeB]
      congr 1
      push_cast
      field_simp
      linear_combination (6 : ℂ) * h1' + 12 * h2'
    rw [h4, levelTerm, sinWeylDim, hW, hW, ← hP]
    push_cast
    ring
  refine ⟨R / P ^ 2, by positivity, ?_⟩
  rw [gaussSum_eq_finsum hC hκ' hs hθ, finsum_mem_congr rfl fun x _ => hterm x,
    ← mul_finsum_mem, h]
  push_cast
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_left_comm, ← Complex.exp_add]
  congr 3
  field_simp
  ring

/-- The Cartan datum of a simple Lie algebra of type `B`. -/
theorem eq_typeB {C : CartanDatum (Fin (n + 2))} (hC : C.IsSimple)
    (hcartan : C.cartan = (typeB (n + 2)).cartan) : C = typeB (n + 2) := by
  rw [cartan_typeB] at hcartan
  refine eq_typeB_of_cartan_eq_C hcartan ?_
  obtain ⟨-, -, i, hi⟩ := hC
  rw [d_eq_of_cartan_eq_C hcartan i] at hi
  split_ifs at hi <;> omega

/-- The sixteenth power of the Gauss sum of `so(2n + 5)` at the level `2n + 5`. -/
theorem exists_neg_gaussSum_typeB_pow {C : CartanDatum (Fin (n + 2))} (hC : C.IsSimple)
    (hcartan : C.cartan = (typeB (n + 2)).cartan)
    [BraidedCategory (quantumGroupCategory C (C.levelRMatrixRoot (2 * (n + 2) + 1) ^ C.index))]
    [RightRigidCategory (quantumGroupCategory C (C.levelRMatrixRoot (2 * (n + 2) + 1) ^ C.index))]
    {Θ : 𝟭 (quantumGroupCategory C (C.levelRMatrixRoot (2 * (n + 2) + 1) ^ C.index)) ≅
      𝟭 (quantumGroupCategory C (C.levelRMatrixRoot (2 * (n + 2) + 1) ^ C.index))}
    (hΘ : quantumGroupCategory.IsRMatrixRibbon C (C.levelRMatrixRoot (2 * (n + 2) + 1)) Θ) :
    ∃ r : ℝ, r < 0 ∧ gaussSum ℂ Θ 1 ^ 16 = r := by
  obtain rfl := eq_typeB hC hcartan
  obtain ⟨R, hR, h⟩ := exists_pos_gaussSum_typeB (n := n) (κ := 4 * (n + 2)) (by omega)
    (s := (typeB (n + 2)).levelRMatrixRoot (2 * (n + 2) + 1)) (by
      rw [levelRMatrixRoot_val, dualCoxeterNumber_typeB]
      congr 4
      push_cast
      ring) hΘ
  refine ⟨-R ^ 16, by have := pow_pos hR 16; linarith, ?_⟩
  have hn : ((n : ℂ) + 2) ≠ 0 := by
    exact_mod_cast (show n + 2 ≠ 0 by omega)
  have e : ((16 : ℕ) : ℂ) * (Real.pi * Complex.I * (((4 * (n + 2) : ℕ) -
      (2 * ((n + 2 : ℕ) : ℂ) - 1)) * (n + 2 : ℕ) * (2 * ((n + 2 : ℕ) : ℂ) + 1) /
        (4 * (n + 2) : ℕ)) / 4) =
      ((2 * (n + 2) + 1) ^ 2 : ℕ) * (Real.pi * Complex.I) := by
    push_cast
    field_simp
    ring
  rw [h, mul_pow, ← Complex.exp_nat_mul, e, Complex.exp_nat_mul, Complex.exp_pi_mul_I,
    Odd.neg_one_pow (Odd.pow ⟨n + 2, rfl⟩)]
  push_cast
  ring

/-- **The Gauss sum of `so(2n + 1)` at the level `2n + 1`.**  For `n ≥ 2` its sixteenth power is a
negative real number: the central charge is `(2n + 1)² / 4`. -/
theorem exists_neg_gaussSum_pow {n : ℕ} (hn : 1 < n)
    {C : CartanDatum (Fin (ClassicalSeries.B.rank n))}
    (hcartan : C.cartan = ClassicalSeries.B.cartanMatrix n) (hC : C.IsSimple)
    [br : BraidedCategory (quantumGroupCategory C (C.levelRMatrixRoot (2 * n + 1) ^ C.index))]
    [rr : RightRigidCategory (quantumGroupCategory C (C.levelRMatrixRoot (2 * n + 1) ^ C.index))]
    {Θ : 𝟭 (quantumGroupCategory C (C.levelRMatrixRoot (2 * n + 1) ^ C.index)) ≅
      𝟭 (quantumGroupCategory C (C.levelRMatrixRoot (2 * n + 1) ^ C.index))}
    (hΘ : quantumGroupCategory.IsRMatrixRibbon C (C.levelRMatrixRoot (2 * n + 1)) Θ) :
    ∃ r : ℝ, r < 0 ∧ gaussSum ℂ Θ 1 ^ 16 = r := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact @exists_neg_gaussSum_typeB_pow m C hC hcartan br rr Θ hΘ

end TensorCat.OrthogonalLevel
