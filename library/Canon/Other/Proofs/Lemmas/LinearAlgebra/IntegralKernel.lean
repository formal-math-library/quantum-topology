import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Data.Real.Basic

/-!
# Integral bases of the kernel of an integral matrix

The integral kernel of an integral matrix is a direct summand, so it has a basis with dual
integral vectors, and this basis spans the real kernel.
-/

noncomputable section

open Module Matrix

namespace Canon

/-- The kernel of an integral matrix has integral vectors with integral duals that span the real
kernel. -/
theorem exists_integral_kernel_basis {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℤ) :
    ∃ (b : ℕ) (x y : Fin b → Fin m → ℤ), (∀ i, B *ᵥ x i = 0) ∧
      (∀ i j, y i ⬝ᵥ x j = if i = j then 1 else 0) ∧
      ∀ v : Fin m → ℝ, B.map Int.cast *ᵥ v = 0 →
        v ∈ Submodule.span ℝ (Set.range fun i k => (x i k : ℝ)) := by
  classical
  let T := B.mulVecLin
  obtain ⟨b, e⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin m)) (LinearMap.ker T)
  obtain ⟨c, er⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) (LinearMap.range T)
  have := Module.Projective.of_basis er
  obtain ⟨s, hs⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  let π : (Fin m → ℤ) →ₗ[ℤ] LinearMap.ker T :=
    (LinearMap.id - s.comp T.rangeRestrict).codRestrict (LinearMap.ker T) fun v => by
      have h := congrArg Subtype.val (LinearMap.congr_fun hs (T.rangeRestrict v))
      show T (v - s (T.rangeRestrict v)) = 0
      rw [map_sub, sub_eq_zero]
      exact h.symm
  have hπ : ∀ v : LinearMap.ker T, π v = v := fun v => Subtype.ext (by
    show (v : Fin m → ℤ) - s (T.rangeRestrict v) = v
    rw [show T.rangeRestrict v = 0 from Subtype.ext v.2, map_zero, sub_zero])
  let x : Fin b → Fin m → ℤ := fun i => e i
  let y : Fin b → Fin m → ℤ := fun i k => e.repr (π (Pi.single k 1)) i
  have hy : ∀ i v, y i ⬝ᵥ v = e.repr (π v) i := fun i v => by
    conv_rhs => rw [← (Pi.basisFun ℤ (Fin m)).sum_repr v, map_sum, map_sum, Finset.sum_apply']
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_smul, map_smul, Finsupp.smul_apply, Pi.basisFun_apply, Pi.basisFun_repr, smul_eq_mul,
        mul_comm]
  have hxy : ∀ i j, y i ⬝ᵥ x j = if i = j then 1 else 0 := fun i j => by
    rw [hy, hπ, e.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  -- an integral kernel vector is the combination with its dual coordinates
  have hint : ∀ v : Fin m → ℤ, B *ᵥ v = 0 → ∀ k, v k = ∑ i, (y i ⬝ᵥ v) * x i k := fun v hv k => by
    have h := congrFun (congrArg Subtype.val (e.sum_repr (⟨v, hv⟩ : LinearMap.ker T))) k
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hy, show π v = ⟨v, hv⟩ from hπ ⟨v, hv⟩]
  refine ⟨b, x, y, fun i => (e i).2, hxy, fun v hv => ?_⟩
  -- so is a rational one, and a real one is, rational functional by rational functional
  have hrat : ∀ q : Fin m → ℚ, B.map Int.cast *ᵥ q = 0 →
      ∀ k, q k = ∑ i, (∑ l, (y i l : ℚ) * q l) * (x i k : ℚ) := fun q hq k => by
    obtain ⟨⟨d, hd⟩, hd'⟩ :=
      IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
    choose w hw using fun l => hd' l
    have hw' : ∀ l, (w l : ℚ) = (d : ℚ) * q l := fun l => by simpa [zsmul_eq_mul] using hw l
    have hBw : B *ᵥ w = 0 := funext fun r => Int.cast_injective (α := ℚ) <| by
      have h := congrFun hq r
      simp only [mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at h ⊢
      push_cast
      simp only [hw', ← mul_left_comm (d : ℚ), ← Finset.mul_sum, h, mul_zero]
    refine mul_left_cancel₀ (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hd) : (d : ℚ) ≠ 0) ?_
    rw [← hw', hint w hBw k]
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, hw', Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  suffices h : v = ∑ i, (∑ l, (y i l : ℝ) * v l) • fun k => (x i k : ℝ) by
    rw [h]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  funext k
  refine sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff ℚ _).1 fun ξ => ?_)
  have hz : ∀ (a : ℤ) (r : ℝ), ξ (a * r) = a * ξ r := fun a r => by
    rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
  have hq : B.map Int.cast *ᵥ (fun l => ξ (v l)) = 0 := funext fun r => by
    have h := congrArg ξ (congrFun hv r)
    simpa [mulVec, dotProduct, hz] using h
  rw [map_sub, hrat _ hq k, sub_eq_zero]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [show (y i l : ℝ) * v l * (x i k : ℝ) = ((y i l * x i k : ℤ) : ℝ) * v l by push_cast; ring, hz]
  push_cast
  ring

end Canon

end
