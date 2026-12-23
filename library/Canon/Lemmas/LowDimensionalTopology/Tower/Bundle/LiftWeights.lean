/-
Weights carried by a map injective on a simplex, and back.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.StairCells
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.ConvexFan

/-!
# Weights lifted along a map injective on a simplex

A map of vertices carries the weights on a simplex to those on its image; where it is injective
on the simplex the weights come back by reading them at the images.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.liftWeights`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.pushWeights_mem`, `liftWeights_mem`, `push_liftWeights`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

variable {X Y : Type*} [DecidableEq X]

/-- The weights at the images, on the members of a simplex. -/
def liftWeights (ρ : X → Y) (σ : Finset X) : (Y → ℝ) →ₗ[ℝ] (X → ℝ) :=
  LinearMap.pi fun u => if u ∈ σ then LinearMap.proj (ρ u) else 0

theorem liftWeights_apply (ρ : X → Y) (σ : Finset X) (y : Y → ℝ) (u : X) :
    liftWeights ρ σ y u = if u ∈ σ then y (ρ u) else 0 := by
  by_cases hu : u ∈ σ <;> simp [liftWeights, hu]

variable [Fintype X] [DecidableEq Y]

omit [DecidableEq X] in
/-- A carried weight is the sum over the members with that image. -/
theorem pushWeights_eval (ρ : X → Y) (x : X → ℝ) (y : Y) :
    pushWeights ρ x y = ∑ u, if ρ u = y then x u else 0 := by
  simp [pushWeights, Fintype.linearCombination_apply, Pi.single_apply, eq_comm]

omit [DecidableEq X] in
/-- Weights are carried as by the map of functions on finite types. -/
theorem pushWeights_eq_linearMap [Finite Y] (ρ : X → Y) :
    pushWeights ρ = FunOnFinite.linearMap ℝ ℝ ρ := by
  ext x y
  rw [pushWeights_eval, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

omit [DecidableEq X] in
theorem pushWeights_nonneg (ρ : X → Y) {x : X → ℝ} (hx : ∀ u, 0 ≤ x u) (y : Y) :
    0 ≤ pushWeights ρ x y := by
  rw [pushWeights_eval]
  exact Finset.sum_nonneg fun u _ => by split_ifs; exacts [hx u, le_rfl]

omit [DecidableEq X] in
theorem exists_of_pushWeights_ne_zero (ρ : X → Y) {x : X → ℝ} {y : Y}
    (h : pushWeights ρ x y ≠ 0) : ∃ u, ρ u = y ∧ x u ≠ 0 := by
  rw [pushWeights_eval] at h
  obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases he : ρ u = y
  · exact ⟨u, he, by simpa [he] using hu⟩
  · simp [he] at hu

omit [DecidableEq X] in
theorem pushWeights_ne_zero (ρ : X → Y) {x : X → ℝ} (hx : ∀ u, 0 ≤ x u) {u : X} (hu : x u ≠ 0) :
    pushWeights ρ x (ρ u) ≠ 0 := by
  rw [pushWeights_eval]
  refine (Finset.sum_pos' (fun v _ => by split_ifs; exacts [hx v, le_rfl])
    ⟨u, Finset.mem_univ _, ?_⟩).ne'
  simpa using lt_of_le_of_ne (hx u) (Ne.symm hu)

variable [Fintype Y]

omit [DecidableEq X] in
/-- The total is kept. -/
theorem sum_pushWeights (ρ : X → Y) (x : X → ℝ) : ∑ y, pushWeights ρ x y = ∑ u, x u := by
  simp only [pushWeights_eval]
  rw [Finset.sum_comm]
  simp

/-- Weights on a simplex go to weights on its image. -/
theorem pushWeights_mem (ρ : X → Y) {σ : Finset X} {x : X → ℝ} (hx : x ∈ weightsOn σ) :
    pushWeights ρ x ∈ weightsOn (σ.image ρ) := by
  refine ⟨pushWeights_nonneg ρ hx.1, by rw [sum_pushWeights]; exact hx.2.1, fun y hy => ?_⟩
  by_contra hne
  obtain ⟨u, rfl, hu⟩ := exists_of_pushWeights_ne_zero ρ hne
  exact hy (Finset.mem_image_of_mem ρ (by by_contra h; exact hu (hx.2.2 u h)))

omit [Fintype Y] in
/-- Carrying undoes lifting on the image. -/
theorem push_liftWeights {ρ : X → Y} {σ : Finset X} (hinj : InjOn ρ σ) {y : Y → ℝ}
    (hy : ∀ v ∉ σ.image ρ, y v = 0) : pushWeights ρ (liftWeights ρ σ y) = y := by
  funext v
  rw [pushWeights_eval]
  by_cases hv : v ∈ σ.image ρ
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    rw [Finset.sum_eq_single u]
    · simp [liftWeights_apply, hu]
    · intro w _ hw
      by_cases hws : w ∈ σ
      · rw [if_neg fun e => hw (hinj hws hu e)]
      · simp [liftWeights_apply, hws]
    · simp
  · rw [hy v hv]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : u ∈ σ
    · rw [if_neg fun e : ρ u = v => hv (e ▸ Finset.mem_image_of_mem ρ hu)]
    · simp [liftWeights_apply, hu]

/-- Weights on the image lift to weights on the simplex. -/
theorem liftWeights_mem {ρ : X → Y} {σ : Finset X} (hinj : InjOn ρ σ) {y : Y → ℝ}
    (hy : y ∈ weightsOn (σ.image ρ)) : liftWeights ρ σ y ∈ weightsOn σ := by
  refine ⟨fun u => ?_, ?_, fun u hu => by simp [liftWeights_apply, hu]⟩
  · rw [liftWeights_apply]; split_ifs; exacts [hy.1 _, le_rfl]
  · rw [← sum_pushWeights ρ, push_liftWeights hinj hy.2.2]
    exact hy.2.1

end LowDimensionalTopology.Tower.Bundle
