import Canon.Lemmas.OblomkovRozansky.ExteriorDerivation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange

/-!
# The top coefficient of an exterior algebra

The coefficient of the product of all variables in an exterior algebra with three families of
variables is found by contraction with all coordinates, one after the other.

## Main results

* `StatementNotions.CommutingPairs.exists_topCoefficient`
-/

open CliffordAlgebra (contractLeft)
open ExteriorAlgebra (ι)

namespace StatementNotions.CommutingPairs

variable (K : Type*) [Field K] {I : Type*} [DecidableEq I]

/-- The contraction with the coordinates of a list, the first one first. -/
noncomputable def contractList : List I → Module.End K (ExteriorAlgebra K (I → K))
  | [] => LinearMap.id
  | p :: l => contractList l ∘ₗ contractLeft (Q := 0) (LinearMap.proj p)

/-- Contraction with a coordinate kills the products of the other variables. -/
theorem contractLeft_eq_zero_of_mem_adjoin (p : I) {u : ExteriorAlgebra K (I → K)}
    (hu : u ∈ Algebra.adjoin K {v | ∃ q ≠ p, v = ι K (Pi.single q (1 : K))}) :
    contractLeft (Q := 0) (LinearMap.proj p) u = 0 := by
  induction hu using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨q, hq, rfl⟩ := hx
    exact (CliffordAlgebra.contractLeft_ι _ _ _).trans (by simp [hq.symm])
  | algebraMap r => exact CliffordAlgebra.contractLeft_algebraMap _ _ r
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy =>
    rw [OblomkovRozansky.ExteriorDerivation.contractLeft_mul, hx, hy, zero_mul, mul_zero, add_zero]

omit [DecidableEq I] in
/-- Contraction with a list of coordinates kills what one of them kills. -/
theorem contractList_eq_zero {p : I} {u : ExteriorAlgebra K (I → K)}
    (hu : contractLeft (Q := 0) (LinearMap.proj p) u = 0) {l : List I} (hp : p ∈ l) :
    contractList K l u = 0 := by
  induction l generalizing u with
  | nil => simp at hp
  | cons q l ih =>
    rcases List.mem_cons.1 hp with rfl | hp
    · simp [contractList, hu]
    · refine ih ?_ hp
      rw [CliffordAlgebra.contractLeft_comm, hu, map_zero, neg_zero]

/-- The contraction of the product of different variables with their coordinates. -/
theorem contractList_prod {l : List I} (hl : l.Nodup) :
    contractList K l (l.map fun q ↦ ι K (Pi.single q (1 : K))).prod = 1 := by
  induction l with
  | nil => simp [contractList]
  | cons q l ih =>
    rw [List.nodup_cons] at hl
    have h : contractLeft (Q := 0) (LinearMap.proj q)
        (l.map fun q ↦ ι K (Pi.single q (1 : K))).prod = 0 :=
      contractLeft_eq_zero_of_mem_adjoin K q (list_prod_mem fun v hv ↦ by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hv
        exact Algebra.subset_adjoin ⟨r, fun h ↦ hl.1 (h ▸ hr), rfl⟩)
    rw [List.map_cons, List.prod_cons, contractList, LinearMap.comp_apply]
    refine (congrArg _ (CliffordAlgebra.contractLeft_ι_mul _ _ _)).trans ?_
    simp [h, ih hl.2]

/-- **The top coefficient**: it is one on the product of all variables, and zero on contractions and
on the products in which a variable is missing. -/
theorem exists_topCoefficient (K : Type*) [Field K] (n : ℕ) :
    ∃ τ : ExteriorAlgebra K (Fin 3 × Fin n → K) →ₗ[K] K,
      τ (List.ofFn fun i : Fin n ↦ ι K (Pi.single ((0 : Fin 3), i) (1 : K)) *
        ι K (Pi.single (1, i) 1) * ι K (Pi.single (2, i) 1)).prod = 1 ∧
      (∀ p u, τ (contractLeft (Q := 0) (LinearMap.proj p) u) = 0) ∧
      ∀ p, ∀ u ∈ Algebra.adjoin K {v | ∃ q ≠ p, v = ι K (Pi.single q (1 : K))}, τ u = 0 := by
  set l : List (Fin 3 × Fin n) := (List.finRange n).flatMap fun i ↦ [(0, i), (1, i), (2, i)]
  have hl : ∀ p, p ∈ l := fun ⟨a, i⟩ ↦ List.mem_flatMap.2 ⟨i, List.mem_finRange i, by
    fin_cases a <;> simp⟩
  refine ⟨ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ contractList K l, ?_, fun p u ↦ ?_,
    fun p u hu ↦ ?_⟩
  · have h1 : l.Nodup := List.nodup_flatMap.2 ⟨fun i _ ↦ by simp, (List.nodup_finRange n).imp
      fun {i j} hij ↦ by simp [Function.onFun, List.disjoint_left, hij]⟩
    have h2 (L : List (Fin n)) : (L.map fun i ↦ ι K (Pi.single ((0 : Fin 3), i) (1 : K)) *
        ι K (Pi.single (1, i) 1) * ι K (Pi.single (2, i) 1)).prod =
          ((L.flatMap fun i ↦ [((0 : Fin 3), i), (1, i), (2, i)]).map fun q ↦
            ι K (Pi.single q (1 : K))).prod := by
      induction L with
      | nil => simp
      | cons i L ih =>
        rw [List.map_cons, List.prod_cons, ih]
        simp [mul_assoc]
    rw [List.ofFn_eq_map, h2, LinearMap.comp_apply, contractList_prod K h1]
    simp
  · rw [LinearMap.comp_apply, contractList_eq_zero K (CliffordAlgebra.contractLeft_contractLeft _ _)
      (hl p), map_zero]
  · rw [LinearMap.comp_apply, contractList_eq_zero K (contractLeft_eq_zero_of_mem_adjoin K p hu)
      (hl p), map_zero]

end StatementNotions.CommutingPairs
