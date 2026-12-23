/-
An irreducible representation in `SU(3)` from the clock and shift matrices.
-/
import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Canon.Geometry.Manifold.FlatConnection.Toeplitz
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The clock and shift representation in genus two

The diagonal matrix of the powers of a cube root of unity and the cyclic permutation of the
coordinates have a central commutator.  On the first handle of a surface of genus two they give an
irreducible representation in `SU(3)` of degree one, whose adjoint action has order three.

## Main definitions

* `QuantumRep.SUn.ClockShift.value`: the values of the representation.

## Main results

* `QuantumRep.SUn.ClockShift.value_irreducible`: the representation is irreducible.
* `QuantumRep.SUn.ClockShift.value_mul_diagonal_mul_star`: diagonal eigenvectors of the adjoint
  action.
-/

noncomputable section

namespace QuantumRep.SUn.ClockShift

open FlatConnection Matrix Complex
open scoped Real

/-- The complex conjugate of a cube root of unity is its square. -/
theorem star_eq_sq {ω : ℂ} (hω : ω ^ 3 = 1) : star ω = ω ^ 2 := by
  rw [star_def, ← Complex.inv_eq_conj (norm_eq_one_of_pow_eq_one hω (by simp))]
  exact inv_eq_of_mul_eq_one_right ((pow_succ' ω 2).symm.trans hω)

/-- The cube root of unity `exp(2πi/3)`. -/
def root : ℂ :=
  exp (2 * π * I / 3)

/-- It is a primitive cube root of unity. -/
theorem isPrimitiveRoot_root : IsPrimitiveRoot root 3 :=
  Complex.isPrimitiveRoot_exp 3 (by simp)

/-- The diagonal matrix of the powers of a cube root of unity. -/
def clock : specialUnitaryGroup (Fin 3) ℂ :=
  ⟨diagonal ![1, root ^ 2, root], by
    have h := isPrimitiveRoot_root.pow_eq_one
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    refine ⟨?_, by simp [Fin.prod_univ_three, ← pow_succ, h]⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [star_eq_conjTranspose, star_eq_sq h]
    · linear_combination (root ^ 3 + 1) * h
    · linear_combination h⟩

/-- The cyclic permutation of the coordinates. -/
def shift : specialUnitaryGroup (Fin 3) ℂ :=
  ⟨!![0, 1, 0; 0, 0, 1; 1, 0, 0], by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    refine ⟨?_, by simp [det_fin_three]⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩

/-- The values of the representation: `a₁` goes to the diagonal matrix, `b₁` to the cyclic
permutation and the second handle to `1`. -/
def value : Option (Fin 2 × Fin 2) → specialUnitaryGroup (Fin 3) ℂ
  | none => (specialUnitaryCentre 3 1).1
  | some (0, 0) => clock
  | some (0, 1) => shift
  | some (1, _) => 1

/-- The central holonomy is the cube root of unity. -/
theorem centre_val : ((specialUnitaryCentre 3 1).1 : Matrix (Fin 3) (Fin 3) ℂ) = root • 1 := by
  show exp (((2 * π * ((ZMod.val (1 : ZMod 3) : ℕ) : ℝ) / ((3 : ℕ) : ℝ) : ℝ) : ℂ) * I) •
      (1 : Matrix (Fin 3) (Fin 3) ℂ) = root • 1
  rw [show ZMod.val (1 : ZMod 3) = 1 from rfl, root]
  congr 2
  push_cast
  ring

/-- The values have the relation of the surface. -/
theorem value_mem : value ∈ centralHolonomyVariety 2 _ (specialUnitaryCentre 3 1) := by
  refine ⟨fun r hr => ?_, rfl⟩
  rcases hr with rfl | ⟨x, rfl⟩
  · rw [FreeGroup.map.mk, map_mul, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_mk,
      mul_inv_eq_one]
    have hq : clock * shift * clock⁻¹ * shift⁻¹ = (specialUnitaryCentre 3 1).1 := by
      refine Subtype.ext ?_
      rw [centre_val]
      show diagonal ![1, root ^ 2, root] * !![0, 1, 0; 0, 0, 1; 1, 0, 0] *
        star (diagonal ![1, root ^ 2, root]) * star !![(0 : ℂ), 1, 0; 0, 0, 1; 1, 0, 0] = root • 1
      have h := isPrimitiveRoot_root.pow_eq_one
      have hs : (starRingEnd ℂ) root = root ^ 2 := star_eq_sq h
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three, hs] <;>
        linear_combination root * h
    simpa [surfaceWord, List.finRange_succ, value, mul_assoc] using hq
  · have h : value none * value (some x) = value (some x) * value none :=
      (Subgroup.mem_center_iff.1 (specialUnitaryCentre 3 1).2 _).symm
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, h]
    group

/-- The representation is irreducible. -/
theorem value_irreducible : IsIrreducible value := by
  refine ⟨by simp, fun W hW => or_iff_not_imp_left.2 fun hne => ?_⟩
  have hC : ∀ u ∈ W, (![u 0, root ^ 2 * u 1, root * u 2] : Fin 3 → ℂ) ∈ W := fun u hu => by
    convert hW (some (0, 0)) u hu using 1
    ext i
    fin_cases i <;> simp [value, clock, mulVec_diagonal]
  have hS : ∀ u ∈ W, (![u 1, u 2, u 0] : Fin 3 → ℂ) ∈ W := fun u hu => by
    convert hW (some (0, 1)) u hu using 1
    ext i
    fin_cases i <;> simp [value, shift, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ W, w 0 ≠ 0 := by
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
    fin_cases i
    exacts [⟨w, hw, hi⟩, ⟨_, hS _ hw, hi⟩, ⟨_, hS _ (hS _ hw), hi⟩]
  have h0 : (![1, 0, 0] : Fin 3 → ℂ) ∈ W := by
    convert W.smul_mem (3 * w 0)⁻¹ (W.add_mem (W.add_mem hw (hC _ hw)) (hC _ (hC _ hw))) using 1
    have h := isPrimitiveRoot_root.pow_eq_one
    have hg : 1 + root + root ^ 2 = 0 := by
      simpa [Finset.sum_range_succ] using isPrimitiveRoot_root.geom_sum_eq_zero (by simp)
    ext i
    fin_cases i <;> simp [vecHead, vecTail]
    · field_simp
      norm_num
    · exact Or.inr (by linear_combination w 1 * hg + root * w 1 * h)
    · exact Or.inr (by linear_combination w 2 * hg)
  have h2 := hS _ h0
  have h1 := hS _ h2
  refine eq_top_iff.2 fun u _ => ?_
  convert W.add_mem (W.add_mem (W.smul_mem (u 0) h0) (W.smul_mem (u 1) h1))
    (W.smul_mem (u 2) h2) using 1
  ext i
  fin_cases i <;> simp

/-- The adjoint action on the diagonal matrix of the powers of a cube root of unity: `b₁`
multiplies it with the root, and the other generators fix it. -/
theorem value_mul_diagonal_mul_star {ω : ℂ} (hω : ω ^ 3 = 1) (x : Fin 2 × Fin 2) :
    (value (some x) : Matrix (Fin 3) (Fin 3) ℂ) * diagonal ![1, ω, ω ^ 2] *
      star (value (some x) : Matrix (Fin 3) (Fin 3) ℂ) =
        (if x = (0, 1) then ω else 1) • diagonal ![1, ω, ω ^ 2] := by
  obtain ⟨i, v⟩ := x
  fin_cases i <;> fin_cases v
  · have h : (clock : Matrix (Fin 3) (Fin 3) ℂ) * star (clock : Matrix (Fin 3) (Fin 3) ℂ) = 1 :=
      mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 clock.2).1
    change (clock : Matrix (Fin 3) (Fin 3) ℂ) * _ * star (clock : Matrix (Fin 3) (Fin 3) ℂ) = _
    rw [show (clock : Matrix (Fin 3) (Fin 3) ℂ) * diagonal ![1, ω, ω ^ 2] =
      diagonal ![1, ω, ω ^ 2] * clock from (commute_diagonal _ _).eq, mul_assoc, h]
    simp
  · ext k l
    fin_cases k <;> fin_cases l <;>
      simp [value, shift, vecMul, dotProduct, Fin.sum_univ_three, pow_two]
    linear_combination -hω
  all_goals simp [value]

end QuantumRep.SUn.ClockShift

end
