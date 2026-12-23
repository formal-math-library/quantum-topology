import Mathlib.Algebra.Order.Pi
import Mathlib.Combinatorics.Colex
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Least deep vectors

A coweight is deep for a number `N` if its values on the simple roots are at least `N`. Above each
coweight there is a least deep one, and it is determined by its entries at the roots where it is
deeper than needed. This holds for every monotone matrix in the place of the Cartan matrix.

## Main results

* `MainEquivalence.exists_isLeast_deep`: least deep vectors exist.
* `MainEquivalence.eq_of_isLeast_deep`, `MainEquivalence.isLeast_deep_of_eq`: the entries which
  determine them.
* `MainEquivalence.exists_injective_monotone_nat`: enumerations of ordered sets.
-/

open Matrix

namespace MainEquivalence

section Monotone

variable {ι 𝕜 : Type*} [Fintype ι] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  {A : Matrix ι ι 𝕜} (hA : ∀ v, (∀ j, v j < 0 → 0 ≤ (A *ᵥ v) j) → 0 ≤ v) {N : 𝕜}

include hA

/-- A vector with given entries at some places and given values of the matrix at the others. -/
theorem exists_eq_mulVec_eq (J : Set ι) (y : ι → 𝕜) :
    ∃ v : ι → 𝕜, (∀ j ∈ J, v j = y j) ∧ ∀ j ∉ J, (A *ᵥ v) j = y j := by
  classical
  let f : (ι → 𝕜) →ₗ[𝕜] ι → 𝕜 := LinearMap.pi fun j ↦
    if j ∈ J then .proj j else .proj j ∘ₗ A.mulVecLin
  have hf v j : f v j = if j ∈ J then v j else (A *ᵥ v) j := by
    by_cases h : j ∈ J <;> simp [f, h]
  have h0 v (hv : f v = 0) : 0 ≤ v := hA v fun j hj ↦ by
    have h := hf v j
    rw [hv, Pi.zero_apply] at h
    split_ifs at h
    exacts [absurd h.symm hj.ne, h.le]
  obtain ⟨v, rfl⟩ := LinearMap.surjective_of_injective (f := f)
    ((injective_iff_map_eq_zero f).2 fun v hv ↦ le_antisymm
      (neg_nonneg.1 (h0 (-v) (by simp [hv]))) (h0 v hv)) y
  exact ⟨v, fun j h ↦ by simp [hf, h], fun j h ↦ by simp [hf, h]⟩

/-- Each vector has a least deep vector above it. -/
theorem exists_isLeast_deep (x : ι → 𝕜) :
    ∃ η, IsLeast {η | x ≤ η ∧ ∀ j, N ≤ (A *ᵥ η) j} η := by
  classical
  suffices h : ∀ (J : Finset ι) (η : ι → 𝕜), x ≤ η → (∀ j ∈ J, η j = x j) →
      (∀ j ∉ J, (A *ᵥ η) j = N) → ∃ η, IsLeast {η | x ≤ η ∧ ∀ j, N ≤ (A *ᵥ η) j} η from
    h Finset.univ x le_rfl (fun _ _ ↦ rfl) (by simp)
  intro J
  induction J using Finset.strongInduction with
  | H J ih =>
  intro η hx hJ hK
  by_cases h : ∀ j ∈ J, N ≤ (A *ᵥ η) j
  · refine ⟨η, ⟨hx, fun j ↦ ?_⟩, fun ζ ⟨hζ, h'⟩ ↦ sub_nonneg.1 (hA _ fun j hj ↦ ?_)⟩
    · by_cases hj : j ∈ J
      exacts [h j hj, (hK j hj).ge]
    · have : j ∉ J := fun h ↦ hj.not_ge (by simpa [hJ j h] using hζ j)
      simpa [mulVec_sub, hK j this] using h' j
  · push Not at h
    obtain ⟨i, hi, hN⟩ := h
    obtain ⟨v, hv, hv'⟩ := exists_eq_mulVec_eq hA (J.erase i : Set ι)
      (Pi.single i (N - (A *ᵥ η) i))
    have hne j (hj : j ∈ J.erase i) : v j = 0 := by
      simpa [(Finset.mem_erase.1 hj).1] using hv j hj
    have hv0 : 0 ≤ v := hA v fun j hj ↦ by
      rw [hv' j fun h ↦ hj.ne (hne j h)]
      rcases eq_or_ne j i with rfl | h
      · simpa using hN.le
      · simp [h]
    refine ih (J.erase i) (Finset.erase_ssubset hi) (η + v) (hx.trans (by simpa using hv0))
      (fun j hj ↦ by simp [hne j hj, hJ j (Finset.mem_of_mem_erase hj)]) fun j hj ↦ ?_
    rw [mulVec_add, Pi.add_apply, hv' j hj]
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [h, hK j fun h' ↦ hj (Finset.mem_erase.2 ⟨h, h'⟩)]

/-- A deep vector is the least one above each vector with the same entries at the places where it is
deeper than needed. -/
theorem isLeast_deep_of_eq {y η : ι → 𝕜} (h : ∀ j, N ≤ (A *ᵥ η) j) (hy : y ≤ η)
    (h' : ∀ j, N < (A *ᵥ η) j → y j = η j) :
    IsLeast {η | y ≤ η ∧ ∀ j, N ≤ (A *ᵥ η) j} η := by
  refine ⟨⟨hy, h⟩, fun ζ ⟨hζ, hN⟩ ↦ sub_nonneg.1 (hA _ fun j hj ↦ ?_)⟩
  have : (A *ᵥ η) j = N := (h j).eq_of_not_lt' fun h ↦ hj.not_ge (by simpa [← h' j h] using hζ j)
  simpa [mulVec_sub, this] using hN j

omit hA in
/-- Where the least deep vector above `x` is deeper than needed it agrees with `x`. -/
theorem eq_of_isLeast_deep [DecidableEq ι] (hd : ∀ i j, i ≠ j → A i j ≤ 0) {x η : ι → 𝕜}
    (h : IsLeast {η | x ≤ η ∧ ∀ j, N ≤ (A *ᵥ η) j} η) {i : ι} (hi : N < (A *ᵥ η) i) :
    η i = x i := by
  refine ((h.1.1 i).eq_of_not_lt fun hx ↦ ?_).symm
  have hN := sub_pos.2 hi
  have hc : 0 < |A i i| + 1 := by positivity
  set ε := min (η i - x i) (((A *ᵥ η) i - N) / (|A i i| + 1))
  have hε : 0 < ε := lt_min (sub_pos.2 hx) (div_pos hN hc)
  have hm : η - Pi.single i ε ∈ {η | x ≤ η ∧ ∀ j, N ≤ (A *ᵥ η) j} := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · simpa using le_sub_comm.1 (min_le_left _ _)
      · simpa [hj] using h.1.1 j
    · rw [mulVec_sub, Pi.sub_apply, mulVec_single, Pi.smul_apply, op_smul_eq_mul, col_apply]
      rcases eq_or_ne j i with rfl | hj
      · have h1 : ε * (|A j j| + 1) ≤ (A *ᵥ η) j - N := (le_div_iff₀ hc).1 (min_le_right _ _)
        nlinarith [le_abs_self (A j j)]
      · nlinarith [hd j i hj, h.1.2 j]
  simpa [hε.not_ge] using h.2 hm i

end Monotone

/-- A countable ordered set with finite lower sets can be enumerated along its order. -/
theorem exists_injective_monotone_nat {T : Type*} [PartialOrder T] [Countable T]
    (h : ∀ t : T, (Set.Iic t).Finite) : ∃ r : T → ℕ, Function.Injective r ∧ Monotone r := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat T
  refine ⟨fun t ↦ ∑ i ∈ (h t).toFinset.image e, 2 ^ i, fun s t hst ↦ ?_, fun s t hst ↦
    Finset.sum_le_sum_of_subset (Finset.image_subset_image (by simpa using hst))⟩
  have := Finset.image_injective he (Finset.geomSum_injective le_rfl hst)
  exact Set.Iic_injective (by simpa using this)

end MainEquivalence
