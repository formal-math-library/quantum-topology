import Canon.Lemmas.Analysis.AlternatingExterior
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# The augmentation ideal of a finite-dimensional exterior algebra

The kernel of the augmentation of the exterior algebra of a finite-dimensional vector space is
nilpotent of index at most one more than the dimension.

## Main results

* `ExteriorAlgebra.ker_algebraMapInv_pow_eq_bot`: the nilpotency.
-/

open Submodule

namespace ExteriorAlgebra

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]

/-- An element times a generator is a sum of generators times elements. -/
theorem top_mul_range_ι_le :
    (⊤ : Submodule K (ExteriorAlgebra K W)) * LinearMap.range (ι K (M := W)) ≤
      LinearMap.range (ι K (M := W)) * ⊤ := by
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨m, rfl⟩ := hy
  clear hx
  induction x using ExteriorAlgebra.induction generalizing m with
  | algebraMap r =>
    rw [Algebra.commutes]
    exact mul_mem_mul (LinearMap.mem_range_self _ m) mem_top
  | ι a =>
    rw [eq_neg_of_add_eq_zero_left (ι_add_mul_swap (R := K) a m)]
    exact neg_mem (mul_mem_mul (LinearMap.mem_range_self _ m) mem_top)
  | mul x y hx hy =>
    rw [mul_assoc]
    refine Submodule.mul_induction_on (hy m) (fun a ha b _ => ?_) fun a b ha hb => ?_
    · obtain ⟨c, rfl⟩ := ha
      rw [← mul_assoc]
      refine Submodule.mul_induction_on (hx c) (fun u hu v _ => ?_) fun u v hu hv => ?_
      · rw [mul_assoc]
        exact mul_mem_mul hu mem_top
      · rw [add_mul]
        exact add_mem hu hv
    · rw [mul_add]
      exact add_mem ha hb
  | add x y hx hy =>
    rw [add_mul]
    exact add_mem (hx m) (hy m)

/-- An element in the kernel of the augmentation is a sum of generators times elements. -/
theorem ker_algebraMapInv_le :
    LinearMap.ker (algebraMapInv (R := K) (M := W)).toLinearMap ≤
      LinearMap.range (ι K (M := W)) * ⊤ := by
  intro x hx
  suffices h : x - algebraMap K _ (algebraMapInv x) ∈ LinearMap.range (ι K (M := W)) * ⊤ by
    have h0 : algebraMapInv x = 0 := LinearMap.mem_ker.1 hx
    rwa [h0, map_zero, sub_zero] at h
  clear hx
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    exact zero_mem _
  | ι m =>
    rw [show algebraMapInv (ι K m) = (0 : K) from lift_ι_apply K _ _ m, map_zero, sub_zero,
      ← mul_one (ι K m)]
    exact mul_mem_mul (LinearMap.mem_range_self _ m) mem_top
  | mul x y hx hy =>
    have e : x * y - algebraMap K _ (algebraMapInv (x * y)) =
        (x - algebraMap K _ (algebraMapInv x)) * y +
          algebraMapInv x • (y - algebraMap K _ (algebraMapInv y)) := by
      simp only [map_mul, Algebra.smul_def, sub_mul, mul_sub]
      abel
    rw [e]
    refine add_mem ?_ (smul_mem _ _ hy)
    refine Submodule.mul_induction_on hx (fun a ha b _ => ?_) fun a b ha hb => ?_
    · rw [mul_assoc]
      exact mul_mem_mul ha mem_top
    · rw [add_mul]
      exact add_mem ha hb
  | add x y hx hy =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hx hy

/-- A power of the kernel of the augmentation consists of sums of products of as many generators
times elements. -/
theorem ker_algebraMapInv_pow_le (n : ℕ) :
    LinearMap.ker (algebraMapInv (R := K) (M := W)).toLinearMap ^ n ≤
      LinearMap.range (ι K (M := W)) ^ n * ⊤ := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul]; exact le_top
  | succ n ih =>
    rw [pow_succ, pow_succ]
    calc LinearMap.ker (algebraMapInv (R := K) (M := W)).toLinearMap ^ n *
          LinearMap.ker (algebraMapInv (R := K) (M := W)).toLinearMap
        ≤ LinearMap.range (ι K (M := W)) ^ n * ⊤ * (LinearMap.range (ι K (M := W)) * ⊤) :=
          mul_le_mul' ih ker_algebraMapInv_le
      _ = LinearMap.range (ι K (M := W)) ^ n *
            ((⊤ : Submodule K (ExteriorAlgebra K W)) * LinearMap.range (ι K (M := W))) * ⊤ := by
          simp only [mul_assoc]
      _ ≤ LinearMap.range (ι K (M := W)) ^ n * (LinearMap.range (ι K (M := W)) * ⊤) * ⊤ :=
          mul_le_mul' (mul_le_mul' le_rfl top_mul_range_ι_le) le_rfl
      _ ≤ LinearMap.range (ι K (M := W)) ^ n * LinearMap.range (ι K (M := W)) * ⊤ := by
          rw [← mul_assoc, mul_assoc]
          exact mul_le_mul' le_rfl le_top

/-- **The augmentation ideal of a finite-dimensional exterior algebra is nilpotent.** -/
theorem ker_algebraMapInv_pow_eq_bot [FiniteDimensional K W] :
    LinearMap.ker (algebraMapInv (R := K) (M := W)).toLinearMap ^ (Module.finrank K W + 1) = ⊥ := by
  rw [eq_bot_iff]
  refine (ker_algebraMapInv_pow_le _).trans ?_
  have h : ⋀[K]^(Module.finrank K W + 1) W = ⊥ := by
    rw [← Submodule.finrank_eq_zero, exteriorPower.finrank_eq, Nat.choose_eq_zero_of_lt]
    exact Nat.lt_succ_self _
  rw [show LinearMap.range (ι K (M := W)) ^ (Module.finrank K W + 1) = ⊥ from h, Submodule.bot_mul]

end ExteriorAlgebra
