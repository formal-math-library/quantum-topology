/-
The cells of the staircases, and weights carried by maps of labels.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.StairPoint
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The simplices of staircases

The weights of a staircase lie on six simplices of four cells: at one end up to a corner and at the
whole from that corner on.  Conversely weights on cells that are pairwise in order lie in one of
them and are a staircase.  The sums over the levels and the signed sum read weights and level back
from a labelled point, linearly.

## Main definitions and results

* `LowDimensionalTopology.Tower.Bundle.stairCells`, `pushWeights`, `readStair`.
* `LowDimensionalTopology.Tower.Bundle.exists_stairCells`, `exists_chainList`, `readStair_stairPoint`.
-/

open Set Function

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

/-- The cells at one end up to a corner and at the whole from that corner on. -/
def stairCells (b : Bool) (j : Fin 3) : Finset (Fin 3 × Level) :=
  Finset.univ.filter fun p => p.2 = some b ∧ p.1 ≤ j ∨ p.2 = none ∧ j ≤ p.1

instance (p q : Fin 3 × Level) : Decidable (IsBelow p q) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem card_stairCells : ∀ b j, (stairCells b j).card = 4 := by decide

theorem isBelow_stairCells :
    ∀ b j, ∀ p ∈ stairCells b j, ∀ q ∈ stairCells b j, IsBelow p q ∨ IsBelow q p := by
  decide

variable {W : Fin 3 × Level → ℝ}

/-- **Weights on cells in order lie on one simplex of a staircase.** -/
theorem exists_stairCells (hW : ∀ p q, W p ≠ 0 → W q ≠ 0 → IsBelow p q ∨ IsBelow q p) :
    ∃ b j, ∀ p, W p ≠ 0 → p ∈ stairCells b j := by
  classical
  obtain ⟨b, hb⟩ : ∃ b : Bool, ∀ k, W (k, some !b) = 0 := by
    by_contra! h
    obtain ⟨k, hk⟩ := h true
    obtain ⟨k', hk'⟩ := h false
    rcases hW _ _ hk hk' with ⟨-, g | g⟩ | ⟨-, g | g⟩ <;> simp at g
  set S := insert (0 : Fin 3) (Finset.univ.filter fun k => W (k, some b) ≠ 0)
  set j := S.max' (Finset.insert_nonempty _ _) with hj
  refine ⟨b, j, fun ⟨k, l⟩ hp => ?_⟩
  simp only [stairCells, Finset.mem_filter, Finset.mem_univ, true_and]
  cases l with
  | some c =>
    rcases Bool.eq_or_eq_not c b with rfl | rfl
    · exact .inl ⟨rfl, Finset.le_max' _ _ (by simp [S, hp])⟩
    · exact absurd (hb k) hp
  | none =>
    refine .inr ⟨rfl, ?_⟩
    rcases Finset.mem_insert.1 (Finset.max'_mem S (Finset.insert_nonempty _ _)) with e | e
    · rw [hj, e]
      exact Fin.zero_le k
    · rw [← hj, Finset.mem_filter] at e
      rcases hW _ _ e.2 hp with ⟨g, -⟩ | ⟨-, g | g⟩
      · exact g
      · simp at g
      · simp at g

/-- Cells pairwise in order form a chain. -/
theorem exists_chainList {s : Finset (Fin 3 × Level)}
    (hs : ∀ p ∈ s, ∀ q ∈ s, IsBelow p q ∨ IsBelow q p) :
    ∃ c : List (Fin 3 × Level), c.Pairwise IsBelow ∧ ∀ p, p ∈ c ↔ p ∈ s := by
  let all : List (Fin 3 × Level) := [(0, some false), (0, some true), (0, none), (1, some false),
    (1, some true), (1, none), (2, some false), (2, some true), (2, none)]
  have hall : all.Pairwise fun p q => ¬ IsBelow q p := by decide
  have hmem : ∀ p, p ∈ all := by decide
  refine ⟨all.filter (decide <| · ∈ s), ?_, fun p => by simp [hmem p]⟩
  refine (hall.filter _).imp_of_mem fun {a b} ha hb h => ?_
  exact (hs a (by simpa using (List.mem_filter.1 ha).2) b
    (by simpa using (List.mem_filter.1 hb).2)).resolve_right h

theorem abs_signedSum_le (h0 : ∀ p, 0 ≤ W p) : |signedSum W| ≤ ∑ k, levelSums W k := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have := h0 (k, none)
  have := h0 (k, some true)
  have := h0 (k, some false)
  rw [abs_le]
  simp only [levelSums, Fintype.sum_option, Fintype.sum_bool]
  constructor <;> linarith

/-- A staircase has no weight at the whole exactly when the level is extreme. -/
theorem abs_eq_sum_iff {Y : Fin 3 → ℝ} {z : ℝ} (hY : ∀ k, 0 ≤ Y k) (hz : |z| ≤ ∑ k, Y k) :
    |z| = ∑ k, Y k ↔ ∀ k, stair Y z (k, none) = 0 := by
  have h : ∑ k, stair Y z (k, none) = ∑ k, Y k - |z| := by
    rcases le_total z 0 with g | g
    · simp only [stair, Finset.sum_sub_distrib, endWeight_of_nonpos hY g,
        sum_endWeight hY (neg_nonneg.2 g) (by rwa [abs_of_nonpos g] at hz), abs_of_nonpos g]
      simp
    · simp only [stair, Finset.sum_sub_distrib, endWeight_of_nonpos hY (neg_nonpos.2 g),
        sum_endWeight hY g (by rwa [abs_of_nonneg g] at hz), abs_of_nonneg g]
      simp
  constructor <;> intro e
  · intro k
    rw [← e, sub_self, Finset.sum_eq_zero_iff_of_nonneg fun k _ => stair_nonneg hY _] at h
    exact h k (Finset.mem_univ k)
  · rw [Finset.sum_eq_zero fun k _ => e k] at h
    linarith

variable {N N' : Type*} [DecidableEq N] [DecidableEq N'] {lam : Fin 3 × Level → N}

/-- Weights carried by a map. -/
def pushWeights [Fintype N] (ρ : N → N') : (N → ℝ) →ₗ[ℝ] (N' → ℝ) :=
  Fintype.linearCombination ℝ fun i => Pi.single (ρ i) 1

omit [DecidableEq N] in
theorem pushWeights_apply [Fintype N] (ρ : N → N') (x : N → ℝ) :
    pushWeights ρ x = ∑ i, Pi.single (ρ i) (x i) := by
  simp [pushWeights, Fintype.linearCombination_apply, ← Pi.single_smul]

theorem pushWeights_single [Fintype N] (ρ : N → N') (i : N) (a : ℝ) :
    pushWeights ρ (Pi.single i a) = Pi.single (ρ i) a := by
  rw [pushWeights_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp),
    Pi.single_eq_same]

theorem pushWeights_stairPoint [Fintype N] (ρ : N → N') (Y : Fin 3 → ℝ) (z : ℝ) :
    pushWeights ρ (stairPoint lam Y z) = stairPoint (ρ ∘ lam) Y z := by
  simp [stairPoint, map_sum, pushWeights_single]

/-- The weights on the corners and the level of a labelled point. -/
def readStair (lam : Fin 3 × Level → N) : (N → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) × ℝ :=
  let at' (k : Fin 3) (l : Level) : (N → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (lam (k, l))
  (LinearMap.pi fun k => ∑ l, at' k l).prod (∑ k, (at' k (some true) - at' k (some false)))

omit [DecidableEq N] in
theorem readStair_apply (x : N → ℝ) :
    readStair lam x = (levelSums (x ∘ lam), signedSum (x ∘ lam)) := by
  simp [readStair, levelSums, signedSum, funext_iff]

/-- **A labelled point determines its weights and level.** -/
theorem readStair_stairPoint (hlam : Injective lam) {Y : Fin 3 → ℝ} {z : ℝ} (hY : ∀ k, 0 ≤ Y k)
    (hz : |z| ≤ ∑ k, Y k) : readStair lam (stairPoint lam Y z) = (Y, z) := by
  rw [readStair_apply, show stairPoint lam Y z ∘ lam = stair Y z from
    funext fun p => stairPoint_apply hlam Y p, levelSums_stair, signedSum_stair hY hz]

/-- Weights on the cells of a staircase are one of its points. -/
theorem exists_eq_stairPoint [Fintype N] (hlam : Injective lam) {b : Bool} {j : Fin 3}
    {x : N → ℝ} (hx : x ∈ weightsOn ((stairCells b j).image lam)) :
    ∃ Y z, (∀ k, 0 ≤ Y k) ∧ ∑ k, Y k = 1 ∧ |z| ≤ 1 ∧ x = stairPoint lam Y z := by
  obtain ⟨h0, h1, hout⟩ := hx
  have hW : ∀ p q, (x ∘ lam) p ≠ 0 → (x ∘ lam) q ≠ 0 → IsBelow p q ∨ IsBelow q p := by
    intro p q hp hq
    refine isBelow_stairCells b j p ?_ q ?_ <;> by_contra g
    · exact hp (hout _ fun e => g (by simpa [hlam.eq_iff] using e))
    · exact hq (hout _ fun e => g (by simpa [hlam.eq_iff] using e))
  have hsum : ∑ k, levelSums (x ∘ lam) k = 1 := by
    rw [← h1, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image lam))
      (fun i _ hi => hout i fun e => hi (Finset.image_subset_image (Finset.subset_univ _) e)),
      Finset.sum_image hlam.injOn, Fintype.sum_prod_type]
    rfl
  refine ⟨levelSums (x ∘ lam), signedSum (x ∘ lam), fun k => Finset.sum_nonneg fun l _ => h0 _,
    hsum, hsum ▸ abs_signedSum_le fun p => h0 _, funext fun i => ?_⟩
  rw [stairPoint, stair_sums (W := x ∘ lam) (fun p => h0 _) hW, Finset.sum_apply]
  by_cases hi : i ∈ range lam
  · obtain ⟨p, rfl⟩ := hi
    rw [Finset.sum_eq_single p (fun q _ hq => Pi.single_eq_of_ne (hlam.ne hq).symm _) (by simp),
      Pi.single_eq_same, comp_apply]
  · rw [Finset.sum_eq_zero fun q _ => Pi.single_eq_of_ne (fun e => hi ⟨q, e.symm⟩) _,
      hout i fun e => hi (by obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 e; exact ⟨q, rfl⟩)]

/-- A labelled point is on the labels of the weights. -/
theorem stairPoint_mem [Fintype N] {Y : Fin 3 → ℝ} {z : ℝ} {s : Finset (Fin 3 × Level)}
    (hY : ∀ k, 0 ≤ Y k) (hsum : ∑ k, Y k = 1) (hs : ∀ p, stair Y z p ≠ 0 → p ∈ s) :
    stairPoint lam Y z ∈ weightsOn (s.image lam) := by
  refine ⟨fun i => ?_, ?_, fun i hi => stairPoint_eq_zero fun p hp e =>
    hi (e ▸ Finset.mem_image_of_mem lam (hs p hp))⟩
  · rw [stairPoint, Finset.sum_apply]
    exact Finset.sum_nonneg fun p _ =>
      (Pi.single_nonneg.2 (stair_nonneg hY p) : (0 : N → ℝ) ≤ _) i
  · simp only [stairPoint, Finset.sum_apply]
    rw [Finset.sum_comm]
    simp only [Finset.sum_pi_single', Finset.mem_univ, if_true]
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_congr rfl fun k _ => congrFun (levelSums_stair Y z) k).trans hsum

/-- The labelled point depends continuously on weights and level. -/
theorem continuous_stairPoint :
    Continuous fun p : (Fin 3 → ℝ) × ℝ => stairPoint lam p.1 p.2 :=
  continuous_finsetSum _ fun q _ =>
    (continuous_single (lam q)).comp ((continuous_apply q).comp continuous_stair)

/-- It has boundedly many pieces. -/
theorem hasPiecesOn_stairPoint [Fintype N] :
    HasPiecesOn 729 (fun p : (Fin 3 → ℝ) × ℝ => stairPoint lam p.1 p.2) univ := by
  refine ((hasPiecesOn_affine (pushWeights lam).toAffineMap univ).comp hasPiecesOn_stair
    (mapsTo_univ _ _)).mono (by norm_num) |>.congr fun p _ => ?_
  simp [pushWeights_apply, stairPoint]

end LowDimensionalTopology.Tower.Bundle
