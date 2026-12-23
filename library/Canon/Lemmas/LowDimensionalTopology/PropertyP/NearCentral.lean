/-
Unitary representations in which a normal generator is almost central.
-/
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.GroupTheory.Finiteness

/-!
# Representations with an almost central normal generator

Let `μ` normally generate a finitely generated group `G` and let `c` be a central element of a
C⋆-ring.  A unitary representation carrying `μ` close enough to `c` has cyclic image, generated
by the image of `μ`.

The reason is linear: the failure of `ρ x` to commute with `ρ μ` is subadditive in `x`, and for a
conjugate of `μ` it is bounded by twice the distance from `ρ μ` to `c` times that of the
conjugating element.

## Main result

* `LowDimensionalTopology.exists_pos_forall_mem_zpowers_of_norm_sub_lt`.
-/

namespace LowDimensionalTopology

open Subgroup

variable {R : Type*} [NormedRing R] [StarRing R] [CStarRing R] {G : Type*} [Group G]

/-- The norm of the commutator of the images of `x` and `μ`. -/
private def defect (ρ : G →* unitary R) (μ x : G) : ℝ :=
  ‖(ρ x : R) * ρ μ - ρ μ * ρ x‖

/-- Inversion keeps the defect. -/
private theorem defect_inv (ρ : G →* unitary R) (μ x : G) :
    defect ρ μ x⁻¹ = defect ρ μ x := by
  have h₁ : (ρ x⁻¹ : R) * ρ x = 1 := by rw [← Submonoid.coe_mul, ← map_mul]; simp
  have h₂ : (ρ x : R) * ρ x⁻¹ = 1 := by rw [← Submonoid.coe_mul, ← map_mul]; simp
  have h : (ρ x⁻¹ : R) * ρ μ - ρ μ * ρ x⁻¹ =
      (ρ x⁻¹ : R) * ((ρ μ : R) * ρ x - ρ x * ρ μ) * (ρ x⁻¹ : R) := by
    simp only [mul_sub, sub_mul, mul_assoc, h₂, mul_one]
    rw [← mul_assoc (ρ x⁻¹ : R) (ρ x : R), h₁, one_mul]
  rw [defect, h, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    norm_sub_rev, defect]

/-- The defect is subadditive. -/
private theorem defect_mul_le (ρ : G →* unitary R) (μ x y : G) :
    defect ρ μ (x * y) ≤ defect ρ μ x + defect ρ μ y := by
  have h : (ρ (x * y) : R) * ρ μ - ρ μ * ρ (x * y) =
      (ρ x : R) * ((ρ y : R) * ρ μ - ρ μ * ρ y) +
        ((ρ x : R) * ρ μ - ρ μ * ρ x) * ρ y := by
    simp only [map_mul, Submonoid.coe_mul, mul_sub, sub_mul, mul_assoc]
    abel
  rw [defect, h]
  refine (norm_add_le _ _).trans ?_
  rw [CStarRing.norm_coe_unitary_mul, CStarRing.norm_mul_coe_unitary, defect, defect, add_comm]

/-- A bound on the defects of a generating set bounds the defect of each element of the group
which it generates, linearly and uniformly in the representation. -/
private theorem exists_defect_le_of_mem_closure {S : Set G} (μ : G)
    (w : (G →* unitary R) → ℝ)
    (hS : ∀ s ∈ S, ∃ C, 0 ≤ C ∧ ∀ ρ : G →* unitary R, defect ρ μ s ≤ C * w ρ)
    {x : G} (hx : x ∈ Subgroup.closure S) :
    ∃ C, 0 ≤ C ∧ ∀ ρ : G →* unitary R, defect ρ μ x ≤ C * w ρ := by
  induction hx using Subgroup.closure_induction with
  | mem s hs => exact hS s hs
  | one => exact ⟨0, le_rfl, fun ρ => by simp [defect]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨C, hC, hx⟩ := hx
    obtain ⟨D, hD, hy⟩ := hy
    refine ⟨C + D, add_nonneg hC hD, fun ρ => (defect_mul_le ρ μ x y).trans ?_⟩
    rw [add_mul]
    exact add_le_add (hx ρ) (hy ρ)
  | inv x _ hx => simpa only [defect_inv] using hx

/-- The defect of a conjugate of `μ` gains the factor of the distance to a central element. -/
private theorem defect_conj_le (ρ : G →* unitary R) (μ x : G) {c : R}
    (hc : ∀ a : R, Commute c a) :
    defect ρ μ (x * μ * x⁻¹) ≤ 2 * ‖(ρ μ : R) - c‖ * defect ρ μ x := by
  set m : R := ((ρ μ : unitary R) : R)
  set D : R := (ρ (x * μ * x⁻¹) : R) - m with hD
  have h₂ : (ρ x : R) * ρ x⁻¹ = 1 := by rw [← Submonoid.coe_mul, ← map_mul]; simp
  have hnorm : ‖D‖ = defect ρ μ x := by
    have : D = ((ρ x : R) * m - m * ρ x) * (ρ x⁻¹ : R) := by
      simp only [hD, m, map_mul, Submonoid.coe_mul, sub_mul, mul_assoc, h₂, mul_one]
    rw [this, CStarRing.norm_mul_coe_unitary, defect]
  have h : (ρ (x * μ * x⁻¹) : R) * m - m * ρ (x * μ * x⁻¹) =
      D * (m - c) - (m - c) * D := by
    rw [mul_sub, sub_mul (b := c), (hc D).eq, hD]
    noncomm_ring
  rw [defect, h]
  refine (norm_sub_le _ _).trans ?_
  calc ‖D * (m - c)‖ + ‖(m - c) * D‖ ≤ ‖D‖ * ‖m - c‖ + ‖m - c‖ * ‖D‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖m - c‖ * defect ρ μ x := by rw [hnorm]; ring

/-- **An almost central normal generator gives a cyclic image.**  If `μ` normally generates the
finitely generated group `G` and `c` is central in the C⋆-ring `R`, then for some `δ > 0` every
unitary representation with `‖ρ μ - c‖ < δ` takes all its values in the powers of `ρ μ`. -/
theorem exists_pos_forall_mem_zpowers_of_norm_sub_lt [Group.FG G] {μ : G}
    (hμ : normalClosure {μ} = ⊤) {c : R} (hc : ∀ a : R, Commute c a) :
    ∃ δ > 0, ∀ ρ : G →* unitary R, ‖(ρ μ : R) - c‖ < δ → ∀ x, ρ x ∈ zpowers (ρ μ) := by
  obtain ⟨S, hS⟩ := Group.fg_def.1 ‹_›
  let w : (G →* unitary R) → ℝ := fun ρ => ∑ s ∈ S, defect ρ μ s
  have hw : ∀ ρ, 0 ≤ w ρ := fun ρ => Finset.sum_nonneg fun s _ => norm_nonneg _
  have hlin : ∀ x : G, ∃ C, 0 ≤ C ∧ ∀ ρ, defect ρ μ x ≤ C * w ρ := fun x =>
    exists_defect_le_of_mem_closure (S := (S : Set G)) μ w (fun s hs => ⟨1, zero_le_one, fun ρ => by
      rw [one_mul]
      exact Finset.single_le_sum (f := fun s => defect ρ μ s) (fun t _ => norm_nonneg _) hs⟩)
      (hS ▸ mem_top x)
  have hquad : ∀ x : G, ∃ C, 0 ≤ C ∧ ∀ ρ, defect ρ μ x ≤ C * (‖(ρ μ : R) - c‖ * w ρ) := by
    intro x
    refine exists_defect_le_of_mem_closure (S := Group.conjugatesOfSet {μ}) μ _ (fun s hs => ?_)
      (hμ ▸ mem_top x : x ∈ normalClosure {μ})
    obtain ⟨t, rfl, hts⟩ := Group.mem_conjugatesOfSet_iff.1 hs
    obtain ⟨y, rfl⟩ := isConj_iff.1 hts
    obtain ⟨C, hC, hy⟩ := hlin y
    refine ⟨2 * C, by positivity, fun ρ => (defect_conj_le ρ _ y hc).trans ?_⟩
    calc _ ≤ 2 * ‖(ρ t : R) - c‖ * (C * w ρ) :=
          mul_le_mul_of_nonneg_left (hy ρ) (by positivity)
      _ = _ := by ring
  choose C hC hCle using hquad
  have hsum : (0 : ℝ) ≤ ∑ s ∈ S, C s := Finset.sum_nonneg fun s _ => hC s
  refine ⟨1 / (1 + ∑ s ∈ S, C s), by positivity, fun ρ hρ x => ?_⟩
  have hle : w ρ ≤ (∑ s ∈ S, C s) * (‖(ρ μ : R) - c‖ * w ρ) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun s _ => hCle s ρ
  have hsmall : (∑ s ∈ S, C s) * ‖(ρ μ : R) - c‖ < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hρ
    nlinarith [norm_nonneg ((ρ μ : R) - c)]
  have hzero : w ρ = 0 := le_antisymm (by nlinarith [hw ρ]) (hw ρ)
  have hcomm : ∀ y, Commute (ρ y) (ρ μ) := fun y => by
    obtain ⟨D, -, hy⟩ := hlin y
    have h0 : defect ρ μ y = 0 :=
      le_antisymm (by simpa [hzero] using hy ρ) (norm_nonneg _)
    exact Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 h0))
  have hle' : normalClosure {μ} ≤ (zpowers (ρ μ)).comap ρ := by
    refine (Subgroup.closure_le _).2 fun s hs => ?_
    obtain ⟨t, rfl, hts⟩ := Group.mem_conjugatesOfSet_iff.1 hs
    obtain ⟨y, rfl⟩ := isConj_iff.1 hts
    simp [(hcomm y).eq]
  exact hle' (hμ ▸ mem_top x)

end LowDimensionalTopology
