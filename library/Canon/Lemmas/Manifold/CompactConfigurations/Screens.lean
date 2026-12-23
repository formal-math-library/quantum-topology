/-
Screens of a nested family of sets of points.
-/
import Canon.Lemmas.FurtherNotions.StratumCoordinates.Inverse

/-!
# Screens of a nested family

For a nested family of sets every configuration of points of three-space is the sum of its means
over the blocks and of one screen for each set of the family: a configuration of the children of the
set with sum zero.  This decomposition is unique.

## Main definitions

* `Manifold.IsScreen 𝒮 S w`: the vectors `w` are a screen of the set `S`.

## Main results

* `Manifold.IsScreen.screenProjection_of_ne`: the screens of different sets are independent.
-/

open Set Jacobi.PointClusters Gauge.AxelrodSinger FurtherNotions.StratumCoordinates
open scoped ContDiff

noncomputable section

namespace Manifold

variable {m : ℕ} {𝒮 : Finset (Finset (Fin m))} {S T : Finset (Fin m)} {w y : Fin m → E3}

/-- The vectors `w` are a **screen** of the set `S` for the family `𝒮`: they vanish outside `S`,
have sum zero and are constant on the smaller sets of the family. -/
structure IsScreen (𝒮 : Finset (Finset (Fin m))) (S : Finset (Fin m)) (w : Fin m → E3) : Prop where
  /-- A screen is zero outside its set. -/
  eq_zero : ∀ i ∉ S, w i = 0
  /-- A screen has sum zero. -/
  sum_eq_zero : ∑ i ∈ S, w i = 0
  /-- A screen is constant on each smaller set of the family. -/
  constant : ∀ T ∈ 𝒮, T ⊂ S → ∀ i ∈ T, ∀ j ∈ T, w i = w j

/-- The screens of a point of a stratum. -/
theorem IsStratumPoint.isScreen {M : Type*} {x : Fin m → M} {u : ↥𝒮 → Fin m → E3}
    (h : IsStratumPoint 𝒮 x u) (S : ↥𝒮) : IsScreen 𝒮 S.1 (u S) :=
  ⟨h.eq_zero S, h.sum_eq_zero S, h.constant S⟩

/-- The projection to the screens of a set is a screen. -/
theorem isScreen_screenProjection (hn : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T)
    (S : Finset (Fin m)) (y : Fin m → E3) : IsScreen 𝒮 S (screenProjection 𝒮 S y) := by
  refine ⟨fun i hi => if_neg hi, sum_screenProjection hn S y, fun T hT hTS i hi j hj => ?_⟩
  have hc : nestedChild 𝒮 S i = nestedChild 𝒮 S j :=
    nestedBlock_congr (fun A hA B hB => hn A (Finset.mem_filter.1 hA).1 B
      (Finset.mem_filter.1 hB).1) (Finset.mem_filter.2 ⟨hT, hTS⟩) hi hj
  simp only [screenProjection, hTS.subset hi, hTS.subset hj, if_true, hc]

namespace IsScreen

/-- Multiples of a screen are screens. -/
theorem smul (h : IsScreen 𝒮 S w) (a : ℝ) : IsScreen 𝒮 S (a • w) :=
  ⟨fun i hi => by simp [h.eq_zero i hi], by simp [← Finset.smul_sum, h.sum_eq_zero],
    fun T hT hTS i hi j hj => by simp [h.constant T hT hTS i hi j hj]⟩

/-- Sums of screens are screens. -/
theorem add {w' : Fin m → E3} (h : IsScreen 𝒮 S w) (h' : IsScreen 𝒮 S w') :
    IsScreen 𝒮 S (w + w') :=
  ⟨fun i hi => by simp [h.eq_zero i hi, h'.eq_zero i hi],
    by simp [Finset.sum_add_distrib, h.sum_eq_zero, h'.sum_eq_zero],
    fun T hT hTS i hi j hj => by
      simp [h.constant T hT hTS i hi j hj, h'.constant T hT hTS i hi j hj]⟩

/-- A screen is its own projection. -/
theorem screenProjection_self (h : IsScreen 𝒮 S w) : screenProjection 𝒮 S w = w := by
  funext i
  unfold screenProjection
  split_ifs with hi
  · rw [blockMean_eq_of_const (A := nestedChild 𝒮 S i) (Finset.mem_insert_self i _) fun j hj => ?_,
      blockMean, h.sum_eq_zero, smul_zero, sub_zero]
    simp only [nestedBlock, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter, id_eq,
      nestedChild] at hj
    rcases hj with rfl | ⟨T, ⟨⟨hT, hTS⟩, hiT⟩, hjT⟩
    · rfl
    · exact h.constant T hT hTS j hjT i hiT
  · exact (h.eq_zero i hi).symm

/-- The mean of a screen over a set that holds its points or avoids them is zero. -/
theorem blockMean_eq_zero (h : IsScreen 𝒮 T w) {A : Finset (Fin m)} (hA : T ⊆ A ∨ Disjoint T A) :
    blockMean A w = 0 := by
  rw [blockMean]
  rcases hA with hA | hA
  · rw [← Finset.sum_subset hA fun i _ hi => h.eq_zero i hi, h.sum_eq_zero, smul_zero]
  · rw [Finset.sum_eq_zero fun i hi => h.eq_zero i (Finset.disjoint_right.1 hA hi), smul_zero]

/-- The screens of different sets are independent. -/
theorem screenProjection_of_ne (hn : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T)
    (h : IsScreen 𝒮 T w) (hS : S ∈ 𝒮) (hT : T ∈ 𝒮) (hne : S ≠ T) : screenProjection 𝒮 S w = 0 := by
  have hconst : ∀ a : E3, (∀ j ∈ S, w j = a) → screenProjection 𝒮 S w = 0 := fun a ha =>
    funext fun i => (screenProjection_smul (v := 0) (κ := 0) (a := a)
      (fun j hj => by rw [zero_smul, add_zero, ha j hj]) i).trans (zero_smul ℝ _)
  rcases hn S hS T hT with hST | hTS | hST
  · rcases S.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
    · exact hconst 0 (by simp)
    · exact hconst (w k) fun j hj => h.constant S hS (hST.ssubset_of_ne hne) j hj k hk
  · funext i
    unfold screenProjection
    split_ifs
    · have hchild : T ⊆ nestedChild 𝒮 S i ∨ Disjoint T (nestedChild 𝒮 S i) :=
        subset_nestedBlock_or_disjoint
          (fun A hA B hB => hn A (Finset.mem_filter.1 hA).1 B (Finset.mem_filter.1 hB).1)
          (Finset.mem_filter.2 ⟨hT, hTS.ssubset_of_ne hne.symm⟩) i
      rw [h.blockMean_eq_zero (Or.inl hTS), h.blockMean_eq_zero hchild, sub_zero]
      rfl
    · rfl
  · exact hconst 0 fun j hj => h.eq_zero j (Finset.disjoint_left.1 hST hj)

end IsScreen

end Manifold

end
