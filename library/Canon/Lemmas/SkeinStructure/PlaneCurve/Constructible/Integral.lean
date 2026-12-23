/-
The integral of constructible functions against the Euler characteristic.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.OnePoint
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.OnePointUniv
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Valuation

/-!
# Additivity of the Euler integral

Inclusion and exclusion for one-point compactifications makes the integral of a constructible
function independent of its presentation, so it is additive, and the Euler characteristic of
constructible sets is additive.

## Main results

* `SkeinStructure.Constructible.integral_combination`: the integral by any presentation.
* `SkeinStructure.Constructible.integral_add`: additivity.
* `SkeinStructure.Constructible.chi_union_add_inter`,
  `SkeinStructure.Constructible.chi_iUnion_finset`.
* `SkeinStructure.Constructible.chi_eq_closedValue`: the value on algebraic sets.
-/

open Set AlgebraicTopology

noncomputable section

namespace SkeinStructure.Constructible

variable {σ : Type} [Fintype σ]

/-- The integral of a combination of indicators is the combination of the values. -/
theorem integral_combination (l : {A : Set (σ → ℝ) // IsAlgebraic A} →₀ ℤ) :
    integral (combination σ l) = Finsupp.linearCombination ℤ (fun A => closedValue A.1) l := by
  have hmem : combination σ l ∈ constructibleFunctions σ := LinearMap.mem_range_self _ l
  rw [integral, dif_pos hmem]
  set l' := (LinearMap.mem_range.1 hmem).choose
  have hl' : combination σ l' = combination σ l := (LinearMap.mem_range.1 hmem).choose_spec
  have h0 : combination σ (l' - l) = 0 := by rw [map_sub, hl', sub_self]
  rw [← sub_eq_zero, ← map_sub, Finsupp.linearCombination_apply]
  refine sum_eq_zero_of_valuation (L := IsAlgebraic) isAlgebraic_univ isAlgebraic_empty
    closedValue_empty (fun _ _ => IsAlgebraic.union) (fun _ _ => IsAlgebraic.inter)
    (fun _ _ => closedValue_union_add_inter) (l' - l).support (fun A => A.1)
    (fun A _ => A.2) (l' - l) fun x => ?_
  have := congrFun h0 x
  simpa [combination, Finsupp.linearCombination_apply, Finsupp.sum] using this

/-- The integral is additive on constructible functions. -/
theorem integral_add {φ ψ : (σ → ℝ) → ℤ} (hφ : φ ∈ constructibleFunctions σ)
    (hψ : ψ ∈ constructibleFunctions σ) : integral (φ + ψ) = integral φ + integral ψ := by
  obtain ⟨a, rfl⟩ := hφ
  obtain ⟨b, rfl⟩ := hψ
  rw [← map_add, integral_combination, integral_combination, integral_combination, map_add]

/-- On an algebraic set the Euler characteristic is the value of the one-point compactification. -/
theorem chi_eq_closedValue {A : Set (σ → ℝ)} (hA : IsAlgebraic A) : chi A = closedValue A := by
  have h : combination σ (Finsupp.single ⟨A, hA⟩ 1) = A.indicator 1 := by simp [combination]
  rw [chi, ← h, integral_combination]
  simp

/-- On a compact algebraic set it is the Euler characteristic. -/
theorem chi_eq_eulerCharacteristic {A : Set (σ → ℝ)} (hA : IsAlgebraic A) (hc : IsCompact A) :
    chi A = eulerCharacteristic A :=
  (chi_eq_closedValue hA).trans (closedValue_of_isCompact hA hc)

/-- The empty set has Euler characteristic zero. -/
@[simp]
theorem chi_empty : chi (∅ : Set (σ → ℝ)) = 0 :=
  (chi_eq_closedValue isAlgebraic_empty).trans closedValue_empty

/-- The whole space has Euler characteristic `(-1)` to the power of its dimension. -/
theorem chi_univ : chi (univ : Set (σ → ℝ)) = (-1) ^ Fintype.card σ :=
  (chi_eq_closedValue isAlgebraic_univ).trans closedValue_univ

/-- Inclusion and exclusion for constructible sets. -/
theorem chi_union_add_inter {S T : Set (σ → ℝ)} (hS : IsConstructible S) (hT : IsConstructible T) :
    chi (S ∪ T) + chi (S ∩ T) = chi S + chi T := by
  rw [chi, chi, chi, chi, ← integral_add (hS.union hT) (hS.inter hT), ← integral_add hS hT]
  congr 1
  ext x
  exact congrFun (Set.indicator_union_add_inter (1 : (σ → ℝ) → ℤ) S T) x

/-- The difference of nested constructible sets. -/
theorem chi_diff {S T : Set (σ → ℝ)} (hS : IsConstructible S) (hT : IsConstructible T)
    (h : T ⊆ S) : chi (S \ T) = chi S - chi T := by
  have := chi_union_add_inter (hS.diff hT) hT
  rw [sdiff_union_of_subset h, disjoint_iff_inter_eq_empty.1 disjoint_sdiff_left, chi_empty,
    add_zero] at this
  linarith

/-- Additivity over finitely many disjoint constructible sets. -/
theorem chi_iUnion_finset {ι : Type*} (J : Finset ι) {S : ι → Set (σ → ℝ)}
    (h : ∀ i ∈ J, IsConstructible (S i)) (hd : (J : Set ι).PairwiseDisjoint S) :
    chi (⋃ i ∈ J, S i) = ∑ i ∈ J, chi (S i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    have hJ : ∀ i ∈ J, IsConstructible (S i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha,
      ← ih hJ (hd.subset (by simp)), ← chi_union_add_inter (h a (Finset.mem_insert_self a J))
        (IsConstructible.iUnion_finset J hJ)]
    have : S a ∩ ⋃ i ∈ J, S i = ∅ := by
      simp only [inter_iUnion₂, iUnion_eq_empty]
      intro i hi
      exact disjoint_iff_inter_eq_empty.1 (hd (Finset.mem_insert_self a J)
        (Finset.mem_insert_of_mem hi) (ne_of_mem_of_not_mem hi ha).symm)
    simp [this]

end SkeinStructure.Constructible

end
