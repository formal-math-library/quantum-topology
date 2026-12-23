import Canon.Other.Proofs.HigherCategory.Bordism.Framed
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Normal cells

A framed family of bordisms over the open unit cube, cut by the intervals `[0, 1/4]` and
`[3/4, 1]`, is normal at level `L` when neither it nor its framing changes with the times in
directions from `L` on, nor, where a time in a direction `i < L` is outside `(1/3, 2/3)`, with
the times from `i` on.

## Main definitions

* `Canon.Bordism.bandIntervals`, `Canon.Bordism.bandGrid`: the intervals and the grid.
* `Canon.Bordism.IsNormalCell`: normal cells.

## Main results

* `Canon.Bordism.IsNormalCell.time_mem_verticalTangent`: the tangent directions which invariance
  gives.
-/

open CategoryTheory Set Simplicial

namespace Canon.Bordism

variable {n l : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}

/-- The interval `[0, 1]`, or `[0, 1/4]` followed by copies of `[3/4, 1]`. -/
noncomputable def bandIntervals (k l : ℕ) : IntervalFamily k l where
  lo p _ := if p = 0 then 0 else 3 / 4
  hi p _ := if p = 0 ∧ k ≠ 0 then 1 / 4 else 1
  continuous_lo _ := continuous_const
  continuous_hi _ := continuous_const
  lo_lt_hi p _ := by
    by_cases hp : p = 0 <;> simp [hp] <;> (try split_ifs) <;> norm_num
  monotone_lo _ p q h := by
    by_cases hq : q = 0
    · simp [Fin.le_zero_iff.1 (hq ▸ h), hq]
    · simp only [if_neg hq]
      split_ifs <;> norm_num
  monotone_hi _ p q h := by
    by_cases hq : q = 0
    · simp [Fin.le_zero_iff.1 (hq ▸ h), hq]
    · simp only [if_neg (show ¬(q = 0 ∧ k ≠ 0) from fun h' ↦ hq h'.1)]
      split_ifs <;> norm_num

/-- The grid of bands. -/
noncomputable def bandGrid (k : Fin n → ℕ) (l : ℕ) : IntervalGrid k l :=
  fun i ↦ bandIntervals (k i) l

theorem bandIntervals_lo_zero (k l : ℕ) (s : TopologicalSimplex l) :
    (bandIntervals k l).lo 0 s = 0 := by
  simp [bandIntervals]

theorem bandIntervals_hi_last (k l : ℕ) (s : TopologicalSimplex l) :
    (bandIntervals k l).hi (Fin.last k) s = 1 :=
  show (if Fin.last k = 0 ∧ k ≠ 0 then (1 / 4 : ℝ) else 1) = 1 from
    if_neg fun h ↦ h.2 (by simpa [Fin.ext_iff] using h.1)

/-- The box of the grid of bands is the open unit cube. -/
theorem mem_box_bandGrid_iff {q : (Fin n → ℝ) × TopologicalSimplex l} :
    q ∈ (bandGrid k l).box ↔ ∀ i, q.1 i ∈ Ioo (0 : ℝ) 1 := by
  simp [IntervalGrid.box, bandGrid, bandIntervals_lo_zero, bandIntervals_hi_last]

/-- Two times lie outside `(1/3, 2/3)` on the same side. -/
def SameSide (t u : ℝ) : Prop := t ≤ 1 / 3 ∧ u ≤ 1 / 3 ∨ 2 / 3 ≤ t ∧ 2 / 3 ≤ u

/-- Times in the unit cube which are the same for a normal cell at level `L`: they agree in every
direction below `L` up to the first in which they lie outside `(1/3, 2/3)` on the same side. -/
def NormalRel (L : ℕ) (t u : Fin n → ℝ) : Prop :=
  (∀ i, t i ∈ Ioo (0 : ℝ) 1 ∧ u i ∈ Ioo (0 : ℝ) 1) ∧
    ∀ i : Fin n, (i : ℕ) < L → t i = u i ∨ ∃ m ≤ i, SameSide (t m) (u m)

theorem NormalRel.symm {L : ℕ} {t u : Fin n → ℝ} (h : NormalRel L t u) : NormalRel L u t :=
  ⟨fun i ↦ (h.1 i).symm, fun i hi ↦ (h.2 i hi).imp Eq.symm fun ⟨m, hm, h'⟩ ↦
    ⟨m, hm, h'.imp And.symm And.symm⟩⟩

/-- A normal cell at level `L`: a framed family of bordisms on the grid of bands which is the
same, framing included, at times related by `NormalRel L`. -/
structure IsNormalCell (L : ℕ) (σ : StructuredFamily (framingStructure n) 1 k a) : Prop where
  intervals_eq : σ.family.intervals = bandGrid k a.len
  mem_of_rel : ∀ (x : ℕ → ℝ) (s : TopologicalSimplex a.len) (t u : Fin n → ℝ), NormalRel L t u →
    ((x, t), s) ∈ σ.family.total → ((x, u), s) ∈ σ.family.total
  vec_eq_of_rel : ∀ (p q : σ.family.total), p.1.1.1 = q.1.1.1 → p.1.2 = q.1.2 →
    NormalRel L p.1.1.2 q.1.1.2 → σ.str.vec p = σ.str.vec q

theorem IsNormalCell.mem_iff {L : ℕ} {σ : StructuredFamily (framingStructure n) 1 k a}
    (h : IsNormalCell L σ) {x : ℕ → ℝ} {s : TopologicalSimplex a.len} {t u : Fin n → ℝ}
    (htu : NormalRel L t u) : ((x, t), s) ∈ σ.family.total ↔ ((x, u), s) ∈ σ.family.total :=
  ⟨h.mem_of_rel x s t u htu, h.mem_of_rel x s u t htu.symm⟩

/-- The times of a normal cell lie in the open unit cube. -/
theorem IsNormalCell.mem_Ioo {L : ℕ} {σ : StructuredFamily (framingStructure n) 1 k a}
    (h : IsNormalCell L σ) {p : Point n a.len} (hp : p ∈ σ.family.total) (i : Fin n) :
    p.1.2 i ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
  have := (σ.family.isBordismFamily β).mem_box p hβ
  rw [h.intervals_eq, mem_box_bandGrid_iff] at this
  exact this i

/-- The direction of a time from `L` on, or from one outside `(1/3, 2/3)` on, is tangent to a
normal cell. -/
theorem IsNormalCell.single_mem_verticalTangent {L : ℕ}
    {σ : StructuredFamily (framingStructure n) 1 k a} (h : IsNormalCell L σ) {p : Point n a.len}
    (hp : p ∈ σ.family.total) {m : Fin n}
    (hm : L ≤ (m : ℕ) ∨ ∃ i ≤ m, (i : ℕ) < L ∧ (p.1.2 i ≤ 1 / 3 ∨ 2 / 3 ≤ p.1.2 i)) :
    ((0, Pi.single m 1) : Ambient n) ∈ verticalTangent σ.family.total p := by
  obtain ⟨h₀, h₁⟩ := h.mem_Ioo hp m
  obtain ⟨δ, hδ, hlo, hhi, hlow, hhigh⟩ : ∃ δ : ℝ, δ ≠ 0 ∧
      (0 < p.1.2 m + δ) ∧ (p.1.2 m + δ < 1) ∧ (p.1.2 m ≤ 1 / 3 → δ < 0) ∧
        (2 / 3 ≤ p.1.2 m → 0 < δ) := by
    rcases le_or_gt (p.1.2 m) (1 / 2) with hle | hgt
    · exact ⟨-(p.1.2 m / 2), by linarith, by linarith, by linarith, fun _ ↦ by linarith,
        fun _ ↦ by linarith⟩
    · exact ⟨(1 - p.1.2 m) / 2, by linarith, by linarith, by linarith, fun _ ↦ by linarith,
        fun _ ↦ by linarith⟩
  have hseg : segment ℝ p.1 (p.1 + ((0, Pi.single m δ) : Ambient n)) ⊆
      fibre σ.family.total p.2 := by
    rw [segment_eq_image']
    rintro _ ⟨θ, hθ, rfl⟩
    have e : p.1 + θ • (p.1 + ((0, Pi.single m δ) : Ambient n) - p.1) =
        (p.1.1, p.1.2 + Pi.single m (θ * δ)) := by
      simp [Prod.ext_iff, ← Pi.single_smul]
    show (p.1 + θ • _, p.2) ∈ σ.family.total
    rw [e]
    refine h.mem_of_rel p.1.1 p.2 p.1.2 _ ⟨fun i ↦ ⟨h.mem_Ioo hp i, ?_⟩, fun i hi ↦ ?_⟩ hp
    · rcases eq_or_ne i m with rfl | hi
      · rcases hδ.lt_or_gt with h' | h' <;> simp only [Pi.add_apply, Pi.single_eq_same] <;>
          constructor <;> nlinarith [hθ.1, hθ.2]
      · simpa [Pi.single_eq_of_ne hi] using h.mem_Ioo hp i
    · rcases eq_or_ne i m with rfl | hne
      · obtain hm | ⟨i', hi', -, hs⟩ := hm
        · omega
        · refine Or.inr ⟨i', hi', ?_⟩
          rcases eq_or_ne i' i with rfl | hne'
          · rcases hs with hs | hs
            · exact Or.inl ⟨hs, by simp; nlinarith [hθ.1, hlow hs]⟩
            · exact Or.inr ⟨hs, by simp; nlinarith [hθ.1, hhigh hs]⟩
          · rw [Pi.add_apply, Pi.single_eq_of_ne hne', add_zero]
            exact hs.imp (fun h' ↦ ⟨h', h'⟩) fun h' ↦ ⟨h', h'⟩
      · exact Or.inl (by simp [Pi.single_eq_of_ne hne])
  have := (verticalTangent σ.family.total p).smul_mem δ⁻¹
    (Submodule.subset_span (mem_tangentConeAt_of_segment_subset hseg))
  simpa [← Pi.single_smul, hδ] using this

/-- A vector of times supported on such directions is tangent to a normal cell. -/
theorem IsNormalCell.time_mem_verticalTangent {L : ℕ}
    {σ : StructuredFamily (framingStructure n) 1 k a} (h : IsNormalCell L σ) {p : Point n a.len}
    (hp : p ∈ σ.family.total) {v : Fin n → ℝ}
    (hv : ∀ m : Fin n, v m = 0 ∨ L ≤ (m : ℕ) ∨
      ∃ i ≤ m, (i : ℕ) < L ∧ (p.1.2 i ≤ 1 / 3 ∨ 2 / 3 ≤ p.1.2 i)) :
    ((0, v) : Ambient n) ∈ verticalTangent σ.family.total p := by
  have e : ((0, v) : Ambient n) = ∑ m, v m • ((0, Pi.single m 1) : Ambient n) := by
    refine Prod.ext (by simp [Prod.fst_sum]) (funext fun i ↦ ?_)
    simp [Prod.snd_sum, Pi.single_apply, Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  rcases hv m with h0 | hm
  · simp [h0]
  · exact Submodule.smul_mem _ _ (h.single_mem_verticalTangent hp hm)

end Canon.Bordism
