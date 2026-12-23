/-
The rotations of the loop preserve the relations of the quantum affine algebra.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.Presentation
import Mathlib.Algebra.GradedMonoid
import Mathlib.Data.Int.Order.Units

/-!
# Rotated generators satisfy the relations of the quantum affine algebra

The quantum affine algebra is graded by the powers of the loop parameter: `x^±_{i,r}` and `h_{i,r}`
have degree `r`, while `k_i^{±1}` and `c^{±1/2}` have degree `0`.  The relations are homogeneous, so
they hold for the generators multiplied by `α ^ r`, `r` the degree.

## Main results

* `StatementNotions.MeromorphicTensor.lift_rotatedGen_rel`: the rotated generators satisfy the
  relations.
* `StatementNotions.MeromorphicTensor.freePhi_mem`: the elements `φ^±_{i,n}` are homogeneous of
  degree `n`.
-/

noncomputable section

namespace StatementNotions.MeromorphicTensor

open Finset QuantumGroup QuantumGroup.QuantumAffine

variable {I : Type*} (C : CartanDatum I) (q α : ℂˣ)

/-- The degree of a generator in the loop parameter. -/
def loopDegree : Gen I → ℤ
  | .inl (_, _, r) => r
  | .inr (.inl (_, r)) => r
  | .inr (.inr _) => 0

/-- The generators multiplied by the powers of `α` given by their degrees. -/
def rotatedGen (g : Gen I) : QuantumAffine C q :=
  ((α ^ loopDegree g : ℂˣ) : ℂ) • mk C q (FreeAlgebra.ι ℂ g)

/-- The elements of the free algebra that rotating the generators multiplies by `α ^ d`. -/
def homogeneous (d : ℤ) : Submodule ℂ (FreeAlgebra ℂ (Gen I)) :=
  LinearMap.eqLocus (FreeAlgebra.lift ℂ (rotatedGen C q α)).toLinearMap
    (((α ^ d : ℂˣ) : ℂ) • (mk C q).toLinearMap)

variable {C q α}

/-- The condition on a homogeneous element. -/
theorem mem_homogeneous {d : ℤ} {w : FreeAlgebra ℂ (Gen I)} : w ∈ homogeneous C q α d ↔
    FreeAlgebra.lift ℂ (rotatedGen C q α) w = ((α ^ d : ℂˣ) : ℂ) • mk C q w :=
  Iff.rfl

instance : SetLike.GradedMonoid (homogeneous C q α) where
  one_mem := by simp [mem_homogeneous]
  mul_mem d e u v hu hv := by
    rw [mem_homogeneous] at hu hv ⊢
    rw [map_mul, map_mul, hu, hv, smul_mul_smul_comm, zpow_add, Units.val_mul]

/-- A generator is homogeneous. -/
theorem ι_mem (g : Gen I) : FreeAlgebra.ι ℂ g ∈ homogeneous C q α (loopDegree g) :=
  FreeAlgebra.lift_ι_apply _ _

/-- `x^±_{i,r}` has degree `r`. -/
theorem freeX_mem (s : ℤˣ) (i : I) (r : ℤ) : freeX s i r ∈ homogeneous C q α r :=
  FreeAlgebra.lift_ι_apply _ _

/-- `h_{i,r}` has degree `r`. -/
theorem freeH_mem (i : I) (r : {r : ℤ // r ≠ 0}) : freeH i r ∈ homogeneous C q α r :=
  FreeAlgebra.lift_ι_apply _ _

/-- `k_i^{±1}` has degree `0`. -/
theorem freeK_mem (s : ℤˣ) (i : I) : freeK s i ∈ homogeneous C q α 0 :=
  FreeAlgebra.lift_ι_apply _ _

/-- `c^{±1/2}` has degree `0`. -/
theorem freeC_mem (s : ℤˣ) : freeC s ∈ homogeneous C q α 0 :=
  FreeAlgebra.lift_ι_apply _ _

/-- The powers of `c^{1/2}` have degree `0`. -/
theorem freeCPow_mem (n : ℤ) : freeCPow n ∈ homogeneous C q α 0 := by
  unfold freeCPow
  split_ifs
  · simpa using SetLike.pow_mem_graded n.toNat (freeC_mem (C := C) (q := q) (α := α) 1)
  · simpa using SetLike.pow_mem_graded (-n).toNat (freeC_mem (C := C) (q := q) (α := α) (-1))

/-- A product of elements of degrees `d` and `e`, with the degree written in another way. -/
theorem mul_mem_of_eq {d e f : ℤ} {u v : FreeAlgebra ℂ (Gen I)} (hu : u ∈ homogeneous C q α d)
    (hv : v ∈ homogeneous C q α e) (h : d + e = f) : u * v ∈ homogeneous C q α f :=
  h ▸ SetLike.mul_mem_graded hu hv

/-- The exponential of a series whose coefficients have the degrees `s m` has such coefficients. -/
theorem expCoeff_mem (s : ℤ) {a : ℕ → FreeAlgebra ℂ (Gen I)}
    (ha : ∀ m : ℕ, a m ∈ homogeneous C q α (s * m)) (n : ℕ) :
    expCoeff a n ∈ homogeneous C q α (s * n) := by
  have key : ∀ l n : ℕ,
      PowerSeries.coeff n ((PowerSeries.mk fun m => if m = 0 then 0 else a m) ^ l) ∈
        homogeneous C q α (s * n) := fun l => by
    induction l with
    | zero =>
      intro n
      rw [pow_zero, PowerSeries.coeff_one]
      split_ifs with h
      · simpa [h] using SetLike.one_mem_graded (homogeneous C q α)
      · exact Submodule.zero_mem _
    | succ l ih =>
      intro n
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Submodule.sum_mem _ fun p hp => mul_mem_of_eq (ih p.1) (e := s * p.2) ?_ ?_
      · rw [PowerSeries.coeff_mk]
        split_ifs
        · exact Submodule.zero_mem _
        · exact ha _
      · rw [← mem_antidiagonal.1 hp]
        push_cast
        ring
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (key l n)

/-- `φ^±_{i,n}` has degree `n`. -/
theorem freePhi_mem (s : ℤˣ) (i : I) (n : ℤ) : freePhi C q s i n ∈ homogeneous C q α n := by
  unfold freePhi
  split_ifs with h
  · refine mul_mem_of_eq (e := (s : ℤ) * ((s : ℤ) * n).toNat) (freeK_mem s i)
      (expCoeff_mem (s : ℤ) (fun m => ?_) _) ?_
    · split_ifs with hm
      · exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (freeH_mem i _)
    · rw [Int.toNat_of_nonneg h, ← mul_assoc, zero_add, ← Units.val_mul, Int.units_mul_self,
        Units.val_one, one_mul]
  · exact Submodule.zero_mem _

/-- A product of the `x^±_{i,r}` has the sum of the degrees. -/
theorem freeX_prod_mem (s : ℤˣ) (i : I) (L : List ℤ) :
    (L.map (freeX s i)).prod ∈ homogeneous C q α L.sum := by
  simpa using SetLike.list_prod_map_mem_graded (A := homogeneous C q α) L id (freeX s i)
    fun r _ => freeX_mem s i r

/-- The left side of the Drinfeld–Serre relation is homogeneous. -/
theorem freeSerre_mem (s : ℤˣ) (i j : I) {m : ℕ} (r : Fin m → ℤ) (l : ℤ) :
    freeSerre C q s i j r l ∈ homogeneous C q α (∑ p, r p + l) := by
  refine Submodule.sum_mem _ fun π _ => Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
  have h : (List.ofFn fun p => freeX s i (r (π p))) =
      (List.ofFn fun p => r (π p)).map (freeX s i) := by
    rw [List.map_ofFn]
    rfl
  rw [h, ← List.map_take, ← List.map_drop]
  refine mul_mem_of_eq (mul_mem_of_eq (freeX_prod_mem s i _) (freeX_mem s j l) rfl)
    (freeX_prod_mem s i _) ?_
  rw [add_right_comm, List.sum_take_add_sum_drop, List.sum_ofFn, Equiv.sum_comp π r]

/-- Words of one degree with the same image have the same image after rotating. -/
theorem lift_eq_of_mem {d : ℤ} {u v : FreeAlgebra ℂ (Gen I)} (hu : u ∈ homogeneous C q α d)
    (hv : v ∈ homogeneous C q α d) (h : mk C q u = mk C q v) :
    FreeAlgebra.lift ℂ (rotatedGen C q α) u = FreeAlgebra.lift ℂ (rotatedGen C q α) v := by
  rw [mem_homogeneous.1 hu, mem_homogeneous.1 hv, h]

/-- **Rotated generators satisfy the relations of the quantum affine algebra.** -/
theorem lift_rotatedGen_rel ⦃u v : FreeAlgebra ℂ (Gen I)⦄ (h : Rel C q u v) :
    FreeAlgebra.lift ℂ (rotatedGen C q α) u = FreeAlgebra.lift ℂ (rotatedGen C q α) v := by
  have huv := mk_eq_of_rel h
  rcases h with ⟨s, rfl, rfl⟩ | ⟨g, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
    ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
    ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
    ⟨i, j, r, l, -, rfl, rfl⟩ | ⟨s, i, j, r, l, -, rfl, rfl⟩
  · exact lift_eq_of_mem (d := 0) (mul_mem_of_eq (freeC_mem _) (freeC_mem _) rfl)
      (SetLike.one_mem_graded _) huv
  · exact lift_eq_of_mem (d := loopDegree g) (mul_mem_of_eq (freeC_mem _) (ι_mem g) (zero_add _))
      (mul_mem_of_eq (ι_mem g) (freeC_mem _) (add_zero _)) huv
  · exact lift_eq_of_mem (d := 0) (mul_mem_of_eq (freeK_mem _ _) (freeK_mem _ _) rfl)
      (SetLike.one_mem_graded _) huv
  · exact lift_eq_of_mem (d := 0) (mul_mem_of_eq (freeK_mem _ _) (freeK_mem _ _) rfl)
      (mul_mem_of_eq (freeK_mem _ _) (freeK_mem _ _) rfl) huv
  · exact lift_eq_of_mem (d := r) (mul_mem_of_eq (freeK_mem _ _) (freeH_mem _ _) (zero_add _))
      (mul_mem_of_eq (freeH_mem _ _) (freeK_mem _ _) (add_zero _)) huv
  · exact lift_eq_of_mem (d := r) (mul_mem_of_eq (freeK_mem _ _) (freeX_mem _ _ _) (zero_add _))
      (Submodule.smul_mem _ _ (mul_mem_of_eq (freeX_mem _ _ _) (freeK_mem _ _) (add_zero _))) huv
  · refine lift_eq_of_mem (d := r + t) (Submodule.sub_mem _
      (mul_mem_of_eq (freeH_mem _ _) (freeH_mem _ _) rfl)
      (mul_mem_of_eq (freeH_mem _ _) (freeH_mem _ _) (add_comm _ _))) ?_ huv
    split_ifs with h
    · rw [h]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (freeCPow_mem _) (freeCPow_mem _))
    · exact Submodule.zero_mem _
  · exact lift_eq_of_mem (d := r + l) (Submodule.sub_mem _
      (mul_mem_of_eq (freeH_mem _ _) (freeX_mem _ _ _) rfl)
      (mul_mem_of_eq (freeX_mem _ _ _) (freeH_mem _ _) (add_comm _ _)))
      (Submodule.smul_mem _ _ (mul_mem_of_eq (freeCPow_mem _) (freeX_mem _ _ _) (zero_add _))) huv
  · exact lift_eq_of_mem (d := r + l + 1) (Submodule.sub_mem _
      (mul_mem_of_eq (freeX_mem _ _ _) (freeX_mem _ _ _) (by ring))
      (Submodule.smul_mem _ _ (mul_mem_of_eq (freeX_mem _ _ _) (freeX_mem _ _ _) (by ring))))
      (Submodule.sub_mem _
        (Submodule.smul_mem _ _ (mul_mem_of_eq (freeX_mem _ _ _) (freeX_mem _ _ _) (by ring)))
        (mul_mem_of_eq (freeX_mem _ _ _) (freeX_mem _ _ _) (by ring))) huv
  · exact lift_eq_of_mem (d := r + l) (Submodule.sub_mem _
      (mul_mem_of_eq (freeX_mem _ _ _) (freeX_mem _ _ _) rfl)
      (mul_mem_of_eq (freeX_mem _ _ _) (freeX_mem _ _ _) (add_comm _ _)))
      (Submodule.smul_mem _ _ (Submodule.sub_mem _
        (mul_mem_of_eq (freeCPow_mem _) (freePhi_mem _ _ _) (zero_add _))
        (mul_mem_of_eq (freeCPow_mem _) (freePhi_mem _ _ _) (zero_add _)))) huv
  · exact lift_eq_of_mem (d := r + l) (Submodule.sub_mem _
      (mul_mem_of_eq (freeX_mem _ _ _) (freeX_mem _ _ _) rfl)
      (mul_mem_of_eq (freeX_mem _ _ _) (freeX_mem _ _ _) (add_comm _ _))) (Submodule.zero_mem _) huv
  · exact lift_eq_of_mem (freeSerre_mem s i j r l) (Submodule.zero_mem _) huv

end StatementNotions.MeromorphicTensor

end
