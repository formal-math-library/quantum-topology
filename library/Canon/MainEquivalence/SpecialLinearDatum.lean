import Canon.MainEquivalence.DifferenceDatum
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.RootSystem.Base

/-!
# The root datum of the special linear group

The diagonal matrices of determinant one are a maximal torus of the special linear group, with the
upper triangular ones as a Borel subgroup.

## Main definitions

* `MainEquivalence.sumZero`: the cocharacters.
* `MainEquivalence.specialLinear`: the root datum.
* `MainEquivalence.specialLinearBase`: the simple roots.
-/

noncomputable section

open Function Module

universe u

namespace MainEquivalence

section Datum

variable (I : Type*) [Fintype I]

/-- The vectors with sum zero. -/
def sumZero : Submodule ℤ (I → ℤ) :=
  LinearMap.ker (∑ i, LinearMap.proj i : (I → ℤ) →ₗ[ℤ] ℤ)

variable {I}

/-- A coordinate of a cocharacter. -/
def coordinate (a : I) : Dual ℤ (sumZero I) :=
  LinearMap.proj a ∘ₗ (sumZero I).subtype

variable [DecidableEq I]

/-- The difference of two coordinate vectors. -/
def coordinateDifference (a b : I) : sumZero I :=
  ⟨Pi.single a 1 - Pi.single b 1, by simp [sumZero]⟩

variable (I) in
/-- **The root datum of the special linear group** of matrices with rows and columns in `I`. -/
def specialLinear : RootDatum (DistinctPair I) (Dual ℤ (sumZero I)) (sumZero I) :=
  ofDifferences .id coordinate (fun a => coordinateDifference a (Classical.choice ⟨a⟩))
    fun a b c => by simp [coordinate, coordinateDifference, Pi.single_apply]

instance : (specialLinear I).IsReduced := isReduced_ofDifferences _

/-- The roots are the differences of two coordinates. -/
theorem specialLinear_root (a : DistinctPair I) :
    (specialLinear I).root a = coordinate a.1.1 - coordinate a.1.2 :=
  rfl

/-- The coroots are the differences of two coordinate vectors. -/
theorem specialLinear_coroot (a : DistinctPair I) :
    (specialLinear I).coroot a = coordinateDifference a.1.1 a.1.2 :=
  Subtype.ext (sub_sub_sub_cancel_right _ _ _)

end Datum

section Base

variable {m : ℕ}

/-- The place above the diagonal in a row. -/
def simplePair (i : Fin m) : DistinctPair (ULift.{u} (Fin (m + 1))) :=
  ⟨(⟨i.castSucc⟩, ⟨i.succ⟩), fun h => (Fin.castSucc_lt_succ).ne (ULift.up.inj h)⟩

/-- A difference of two members of a family is a sum of differences of neighbours. -/
theorem sub_mem_closure {V : Type*} [AddCommGroup V] (v : Fin (m + 1) → V) {a b : Fin (m + 1)}
    (h : a ≤ b) :
    v a - v b ∈ AddSubmonoid.closure (Set.range fun i : Fin m => v i.castSucc - v i.succ) := by
  induction b using Fin.induction with
  | zero => rw [Fin.le_zero_iff.1 h, sub_self]; exact zero_mem _
  | succ i ih =>
    rcases h.eq_or_lt with rfl | h
    · rw [sub_self]; exact zero_mem _
    · rw [← sub_add_sub_cancel (v a) (v i.castSucc)]
      exact add_mem (ih (Fin.le_castSucc_iff.2 h)) (AddSubmonoid.subset_closure ⟨i, rfl⟩)

/-- The differences of neighbouring coordinate vectors are independent. -/
theorem linearIndependent_coroot :
    LinearIndependent ℤ fun i : Fin m => (specialLinear _).coroot (simplePair.{u} i) := by
  refine Fintype.linearIndependent_iff.2 fun c hc => ?_
  have key (n : ℕ) (hn : n < m) : c ⟨n, hn⟩ = 0 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have h := congrFun (congrArg Subtype.val hc) ⟨⟨n, by omega⟩⟩
      simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, Finset.sum_apply,
        Pi.smul_apply, specialLinear_coroot] at h
      rw [Finset.sum_eq_single ⟨n, hn⟩] at h
      · simpa [coordinateDifference, simplePair, Pi.single_apply] using h
      · intro l _ hl
        rcases lt_trichotomy (l : ℕ) n with h1 | h1 | h1
        · rw [ih l h1, zero_smul]
        · exact absurd (Fin.ext h1) hl
        · have h2 : (⟨n, by omega⟩ : Fin (m + 1)) ≠ l.castSucc := fun h =>
            h1.ne (congrArg Fin.val h)
          have h3 : (⟨n, by omega⟩ : Fin (m + 1)) ≠ l.succ := fun h =>
            (h1.trans l.1.lt_succ_self).ne (congrArg Fin.val h)
          simp [coordinateDifference, simplePair, h2, h3]
      · simp
  exact fun i => key i i.2

/-- The differences of neighbouring coordinates are independent. -/
theorem linearIndependent_root :
    LinearIndependent ℤ fun i : Fin m => (specialLinear _).root (simplePair.{u} i) := by
  refine Fintype.linearIndependent_iff.2 fun c hc => ?_
  refine Fintype.linearIndependent_iff.1 linearIndependent_coroot.{u} c ?_
  set y := ∑ i, c i • (specialLinear _).coroot (simplePair.{u} i) with hy
  have h1 (z : sumZero (ULift.{u} (Fin (m + 1)))) :
      (∑ i, c i • (specialLinear _).root (simplePair.{u} i)) z = ∑ a, y.1 a * z.1 a := by
    have h2 (a b : ULift.{u} (Fin (m + 1))) :
        ∑ x, (coordinateDifference a b).1 x * z.1 x = z.1 a - z.1 b := by
      simp [coordinateDifference, sub_mul, Pi.single_apply]
    simp only [hy, specialLinear_coroot, AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul,
      Finset.sum_apply, Pi.smul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [smul_eq_mul, mul_assoc, ← Finset.mul_sum, h2]
    simp [specialLinear_root, coordinate]
  have h2 := h1 y
  rw [hc, LinearMap.zero_apply, eq_comm, Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
    mul_self_nonneg _] at h2
  exact Subtype.ext (funext fun a => mul_self_eq_zero.1 (h2 a (Finset.mem_univ a)))

/-- Different rows have different places above the diagonal. -/
theorem simplePair_injective : Injective (simplePair.{u} (m := m)) := fun _ _ h =>
  Fin.castSucc_injective m (ULift.up.inj (congrArg (fun a => a.1.1) h))

/-- The difference of two members of a family, or its negative, is a sum of differences of
neighbours. -/
theorem sub_mem_or_neg_mem {V : Type*} [AddCommGroup V] (v : Fin (m + 1) → V)
    (f : DistinctPair (ULift.{u} (Fin (m + 1))) → V)
    (hf : ∀ a, f a = v a.1.1.down - v a.1.2.down) (a : DistinctPair (ULift.{u} (Fin (m + 1)))) :
    f a ∈ AddSubmonoid.closure (f '' (Finset.univ.image (simplePair.{u} (m := m)) :)) ∨
      -f a ∈ AddSubmonoid.closure (f '' (Finset.univ.image (simplePair.{u} (m := m)) :)) := by
  have h : f '' (Finset.univ.image (simplePair.{u} (m := m)) :) =
      Set.range fun i : Fin m => v i.castSucc - v i.succ := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
    exact congrArg Set.range (funext fun i => hf _)
  rw [h, hf, neg_sub]
  exact (le_total a.1.1.down a.1.2.down).imp (sub_mem_closure v) (sub_mem_closure v)

variable (m) in
/-- The simple roots of the upper triangular matrices. -/
def specialLinearBase : (specialLinear (ULift.{u} (Fin (m + 1)))).Base where
  support := Finset.univ.image simplePair.{u}
  linearIndepOn_root := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact (linearIndepOn_range_iff simplePair_injective _).2 linearIndependent_root
  linearIndepOn_coroot := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact (linearIndepOn_range_iff simplePair_injective _).2 linearIndependent_coroot
  root_mem_or_neg_mem := sub_mem_or_neg_mem (fun i => coordinate ⟨i⟩) _ fun _ => rfl
  coroot_mem_or_neg_mem := sub_mem_or_neg_mem (fun i => coordinateDifference ⟨i⟩ ⟨0⟩) _ fun a =>
    (specialLinear_coroot a).trans (Subtype.ext (sub_sub_sub_cancel_right _ _ _).symm)

end Base

end MainEquivalence

end
