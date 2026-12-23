/-
Sums over a smeared simplex through the volumes of its cells.
-/
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.CellMasses

/-!
# Sums over a smeared simplex

A function of four cells that is almost `V` on the copies of a small simplex in an invariant set
and almost `-V` on the mirror images, and that is bounded near the border of the set and zero
farther away, has as its sum over the smeared simplex almost a fixed multiple of `V` times the
volume of the set.  The volumes of the cells in a set of a cone metric are those of what they cover.

## Main results

* `RefinedNotions.IsCellCover.abs_sum_mul_sub_le`
* `RefinedNotions.IsCellCover.le_sum_measure`, `RefinedNotions.IsCellCover.sum_measure_le`
-/

noncomputable section

open MeasureTheory Measure Set
open scoped MatrixGroups

namespace RefinedNotions

open Canon Canon.UpperHalfSpace3 Manifold3.GromovThurston

attribute [local instance] borelSpecialLinear

variable {Γ E : Type*} [Group Γ] [MetricSpace E] [MulAction Γ E] {D : E → UpperHalfSpace3}
  {δ : E → ℝ} {r r₁ η d : ℝ} {cell : E → Set E} {F : Set E} {x : Fin 4 → UpperHalfSpace3}
  {T : Finset (Fin 4 → E)}

open Classical in
/-- **Sums over a smeared simplex** are volumes, up to the volume near the border. -/
theorem IsCellCover.abs_sum_mul_sub_le (hc : IsCellCover Γ δ r η cell)
    (h : IsDevelopedSpace Γ D δ) (h0 : 0 < r) (hηr : η ≤ r) (hr : r + d + 3 * η ≤ r₁)
    (hF : ∀ e, ∃! γ : Γ, γ • e ∈ F) (hx : ∀ i j, dist (x i) (x j) ≤ d)
    (hT : ∀ κ, κ ∈ T ↔ κ 0 ∈ F ∧ IsNearTuple cell (d + 2 * η) κ) {c : ℝ}
    (hhaar : ∀ (A : Set UpperHalfSpace3) (q : UpperHalfSpace3), MeasurableSet A →
      (haar : Measure SL(2, ℂ)).real {g | g • q ∈ A} = c * hyperbolicMeasure.real A)
    {A Z : Set E} (hA : ∀ (γ : Γ) e, γ • e ∈ A ↔ e ∈ A) (hZ : ∀ (γ : Γ) e, γ • e ∈ Z ↔ e ∈ Z)
    (hA₁ : ∀ e ∈ A, r₁ ≤ δ e) (hZ₁ : ∀ e ∈ Z, r₁ ≤ δ e) {V ε C : ℝ} (hC : 0 ≤ C)
    {Ψ : (Fin 4 → E) → ℝ}
    (hin : ∀ κ ∈ T, κ 0 ∈ A → (cellWeight (fun e => D '' cell e) x κ ≠ 0 → |Ψ κ - V| ≤ ε) ∧
      (cellWeight (fun e => D '' cell e) (mirror x) κ ≠ 0 → |Ψ κ + V| ≤ ε))
    (hmix : ∀ κ ∈ T, κ 0 ∉ A → κ 0 ∈ Z → |Ψ κ| ≤ C)
    (hout : ∀ κ ∈ T, κ 0 ∉ A → κ 0 ∉ Z → Ψ κ = 0) :
    |∑ κ ∈ T, (cellWeight (fun e => D '' cell e) x κ -
        cellWeight (fun e => D '' cell e) (mirror x) κ) * Ψ κ -
      2 * c * V * ∑ e ∈ (hc.finite_fundamental hF).toFinset with e ∈ A,
        hyperbolicMeasure.real (D '' cell e)| ≤
      2 * c * (ε * ∑ e ∈ (hc.finite_fundamental hF).toFinset with e ∈ A,
          hyperbolicMeasure.real (D '' cell e) +
        C * ∑ e ∈ (hc.finite_fundamental hF).toFinset with e ∈ Z,
          hyperbolicMeasure.real (D '' cell e)) := by
  set t := (hc.finite_fundamental hF).toFinset
  set w : (Fin 4 → E) → ℝ := cellWeight (fun e => D '' cell e) x
  set w' : (Fin 4 → E) → ℝ := cellWeight (fun e => D '' cell e) (mirror x)
  have hw : ∀ κ, 0 ≤ w κ := fun κ => measureReal_nonneg
  have hw' : ∀ κ, 0 ≤ w' κ := fun κ => measureReal_nonneg
  have hsum : ∀ B : Set E, (∀ (γ : Γ) e, γ • e ∈ B ↔ e ∈ B) → (∀ e ∈ B, r₁ ≤ δ e) →
      2 * c * ∑ e ∈ t with e ∈ B, hyperbolicMeasure.real (D '' cell e) =
        ∑ κ ∈ T with κ 0 ∈ B, (w κ + w' κ) := fun B hB hB₁ => by
    have hu : ∀ y ∈ ({x, mirror x} : Set (Fin 4 → UpperHalfSpace3)),
        ∑ κ ∈ T with κ 0 ∈ B, cellWeight (fun e => D '' cell e) y κ =
          c * ∑ e ∈ t with e ∈ B, hyperbolicMeasure.real (D '' cell e) := fun y hy => by
      have h1 := hc.sum_cellWeight_mul h h0 hr hF (dist_le_of_mem hx hy) hT
        (u := fun e => if e ∈ B then 1 else 0) hηr (fun γ e => if_congr (hB γ e) rfl rfl)
        (fun e he => if_neg fun h2 => he.not_ge (hB₁ e h2)) 0
      simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at h1
      rw [h1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => hhaar _ _ ((hc.isCellFamily h hηr).measurableSet e)
    rw [Finset.sum_add_distrib, hu x (Or.inl rfl), hu _ (Or.inr rfl)]
    ring
  have e1 : 2 * c * V * ∑ e ∈ t with e ∈ A, hyperbolicMeasure.real (D '' cell e) =
      ∑ κ ∈ T, if κ 0 ∈ A then (w κ + w' κ) * V else 0 := by
    rw [mul_right_comm, hsum A hA hA₁, Finset.sum_mul, Finset.sum_filter]
  have e2 : 2 * c * (ε * ∑ e ∈ t with e ∈ A, hyperbolicMeasure.real (D '' cell e) +
      C * ∑ e ∈ t with e ∈ Z, hyperbolicMeasure.real (D '' cell e)) =
      ∑ κ ∈ T, ((if κ 0 ∈ A then ε * (w κ + w' κ) else 0) +
        if κ 0 ∈ Z then C * (w κ + w' κ) else 0) := by
    rw [mul_add, mul_left_comm, hsum A hA hA₁, mul_left_comm, hsum Z hZ hZ₁, Finset.mul_sum,
      Finset.mul_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  rw [e1, e2, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun κ hκ => ?_)
  have h1 := hw κ
  have h2 := hw' κ
  have h3 : 0 ≤ if κ 0 ∈ Z then C * (w κ + w' κ) else 0 := by
    split_ifs
    exacts [mul_nonneg hC (add_nonneg h1 h2), le_rfl]
  by_cases hκA : κ 0 ∈ A
  · obtain ⟨h4, h5⟩ := hin κ hκ hκA
    rw [if_pos hκA, if_pos hκA]
    have h6 : |w κ * (Ψ κ - V)| ≤ ε * w κ := by
      rcases eq_or_ne (w κ) 0 with h0 | h0
      · rw [h0, zero_mul, mul_zero, abs_zero]
      · rw [abs_mul, abs_of_nonneg h1, mul_comm]
        exact mul_le_mul_of_nonneg_right (h4 h0) h1
    have h7 : |w' κ * (Ψ κ + V)| ≤ ε * w' κ := by
      rcases eq_or_ne (w' κ) 0 with h0 | h0
      · rw [h0, zero_mul, mul_zero, abs_zero]
      · rw [abs_mul, abs_of_nonneg h2, mul_comm]
        exact mul_le_mul_of_nonneg_right (h5 h0) h2
    rw [show (w κ - w' κ) * Ψ κ - (w κ + w' κ) * V = w κ * (Ψ κ - V) - w' κ * (Ψ κ + V) by ring]
    linarith [abs_sub (w κ * (Ψ κ - V)) (w' κ * (Ψ κ + V))]
  · rw [if_neg hκA, if_neg hκA, sub_zero, zero_add]
    by_cases hκZ : κ 0 ∈ Z
    · rw [if_pos hκZ, abs_mul, mul_comm C]
      exact mul_le_mul ((abs_sub _ _).trans_eq (by rw [abs_of_nonneg h1, abs_of_nonneg h2]))
        (hmix κ hκ hκA hκZ) (abs_nonneg _) (add_nonneg h1 h2)
    · rwa [hout κ hκ hκA hκZ, mul_zero, abs_zero]

section Metric

open Hyperbolic Hyperbolic.Branched Hyperbolic.Branched.LiftedSpace
open Hyperbolic.UpperHalfSpace (toOther)

variable {N : Type*} [MetricSpace N] [MeasurableSpace N] [BorelSpace N] {K : Set N}
  {S : CompleteStructure ↥Kᶜ} {h : IsLiftCover (coverMap S)}
  {dev : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace} {r η : ℝ}
  {cell : LiftedSpace h → Set (LiftedSpace h)} (hc : IsCellCover S.Γ (depth h) r η cell)
  (hD : IsDevelopedSpace S.Γ (fun p : LiftedSpace h => toOther (dev p)) (depth h)) (hηr : η ≤ r)
  {F B P : Set (LiftedSpace h)} (hF : ∀ e, ∃! γ : S.Γ, γ • e ∈ F)
include hc hD hηr

open Classical in
/-- The cells in an invariant set that cover a set have at least its volume. -/
theorem IsCellCover.le_sum_measure (hB : ∀ (γ : S.Γ) e, γ • e ∈ B ↔ e ∈ B)
    (hP : ∀ p ∈ P, ∃ e ∈ B, p ∈ cell e) : (μHE[3] : Measure N).real (base '' P) ≤
      ∑ e ∈ (hc.finite_fundamental hF).toFinset with e ∈ B,
        hyperbolicMeasure.real ((fun p : LiftedSpace h => toOther (dev p)) '' cell e) := by
  have htop := (hc.isCellFamily hD hηr).measure_ne_top
  have h1 := hc.sum_measure_image_cell hD hηr hF
    (t := (hc.finite_fundamental hF).toFinset.filter (· ∈ B))
    fun e he => ((Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 he).1).1
  simp only [measureReal_def]
  rw [← ENNReal.toReal_sum fun e _ => htop e]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun e _ => htop e) ?_
  rw [h1]
  refine measure_mono ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨e, heB, hpe⟩ := hP p hp
  obtain ⟨γ, hγ, -⟩ := hF e
  have h2 := (hc.smul_mem_iff γ e p).2 hpe
  exact ⟨γ • p, mem_iUnion₂.2 ⟨γ • e, Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2
    ⟨hγ, _, h2⟩, (hB γ e).2 heB⟩, h2⟩, congrArg Subtype.val (S.proj_apply_of_mem γ.2 p)⟩

open Classical in
/-- The cells inside a set have at most its volume. -/
theorem IsCellCover.sum_measure_le (hP : ∀ e ∈ B, cell e ⊆ P)
    (htop : (μHE[3] : Measure N) (base '' P) ≠ ⊤) :
    ∑ e ∈ (hc.finite_fundamental hF).toFinset with e ∈ B,
        hyperbolicMeasure.real ((fun p : LiftedSpace h => toOther (dev p)) '' cell e) ≤
      (μHE[3] : Measure N).real (base '' P) := by
  have h1 := hc.sum_measure_image_cell hD hηr hF
    (t := (hc.finite_fundamental hF).toFinset.filter (· ∈ B))
    fun e he => ((Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 he).1).1
  simp only [measureReal_def]
  rw [← ENNReal.toReal_sum fun e _ => (hc.isCellFamily hD hηr).measure_ne_top e, h1]
  exact ENNReal.toReal_mono htop (measure_mono (image_mono (iUnion₂_subset fun e he =>
    hP e (Finset.mem_filter.1 he).2)))

end Metric

end RefinedNotions
