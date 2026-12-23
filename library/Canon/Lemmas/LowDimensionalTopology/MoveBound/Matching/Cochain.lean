/-
Cochains with prescribed sums round the polygons of a surface with boundary.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bordered
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Fin

/-!
# Cochains with prescribed sums round polygons

On a connected oriented surface with boundary every assignment of integers to the polygons is the
sum of a cochain round them. Over a union of polygons these sums add up to the values of the
cochain on the sides that leave it.

## Main definitions

* `LowDimensionalTopology.Matching.polygonSum`: the sum round the polygon of a flag.

## Main results

* `LowDimensionalTopology.Matching.exists_cochain_polygonSum`: **every assignment is attained**.
* `LowDimensionalTopology.Matching.sum_eq_sum_frontier`: the sum over a union of polygons is that over its
  frontier.
-/

namespace LowDimensionalTopology.Matching

open Equiv StateCircles FlagSurface NormalSurfaces.Knottedness

variable {Φ : Type*} [Fintype Φ] {r₀ r₁ r₂ : Perm Φ}

open scoped Classical in
/-- The sum of a cochain round the polygon of a flag, in the direction of the orientation. -/
noncomputable def polygonSum (r₀ r₁ : Perm Φ) (ε : Φ → Bool) (c : Φ → ℤ) (φ : Φ) : ℤ :=
  ∑ ψ with circleSetoid r₀ r₁ φ ψ ∧ ε ψ = true, c ψ

/-- **Every assignment to the polygons is attained.** -/
theorem exists_cochain_polygonSum (h : IsBorderedSurface r₀ r₁ r₂)
    (hc : IsConnected r₀ r₁ r₂) {φ₀ : Φ} (hφ₀ : r₂ φ₀ = φ₀) {ε : Φ → Bool}
    (hε₀ : ∀ φ, ε (r₀ φ) = !ε φ) (hε₂ : ∀ φ, r₂ φ ≠ φ → ε (r₂ φ) = !ε φ)
    (v : Φ → ℤ) (hv : ∀ φ ψ, circleSetoid r₀ r₁ φ ψ → v φ = v ψ) :
    ∃ c : Φ → ℤ, IsCochain r₀ r₂ c ∧ ∀ φ, polygonSum r₀ r₁ ε c φ = v φ := by
  classical
  set s := circleSetoid r₀ r₁
  -- the unit at one polygon
  let P : Φ → Prop := fun φ => ∃ c : Φ → ℤ, IsCochain r₀ r₂ c ∧
    ∀ ψ, polygonSum r₀ r₁ ε c ψ = if s φ ψ then 1 else 0
  -- the cochain of one side
  let side : Φ → Φ → ℤ := fun φ ψ =>
    if ψ = φ ∨ ψ = r₂ φ then 1 else if ψ = r₀ φ ∨ ψ = r₀ (r₂ φ) then -1 else 0
  have hside : ∀ φ, IsCochain r₀ r₂ (side φ) := fun φ => by
    have h₁ : r₀ φ ≠ φ := h.ne₀ φ
    have h₂ : r₀ φ ≠ r₂ φ := h.ne₀₂ φ
    have h₃ : r₀ (r₂ φ) ≠ φ := fun e => h₂ (by conv_lhs => rw [← e, h.invol₀])
    have h₄ : r₀ (r₂ φ) ≠ r₂ φ := h.ne₀ _
    refine ⟨fun ψ => ?_, fun ψ => ?_⟩
    · have hflip : ∀ a, r₀ ψ = a ↔ ψ = r₀ a := fun a =>
        ⟨fun e => by rw [← e, h.invol₀], fun e => by rw [e, h.invol₀]⟩
      simp only [side, hflip, h.invol₀]
      split_ifs with a b <;> try simp
      rcases a with rfl | rfl <;> rcases b with b | b
      exacts [h₁ b, h₂ b, h₃ b, h₄ b]
    · have hflip : ∀ a, r₂ ψ = a ↔ ψ = r₂ a := fun a =>
        ⟨fun e => by rw [← e, h.invol₂], fun e => by rw [e, h.invol₂]⟩
      simp only [side, hflip, h.invol₂, ← h.comm]
      simp only [or_comm]
  have hP₁ : ∀ φ ψ, s φ ψ → (P φ ↔ P ψ) := fun φ ψ e => by
    have hiff : ∀ χ, s φ χ ↔ s ψ χ := fun χ =>
      ⟨Setoid.trans' _ (Setoid.symm' _ e), Setoid.trans' _ e⟩
    simp only [P, hiff]
  have hval : ∀ φ, ε φ = true → ∀ ψ, polygonSum r₀ r₁ ε (side φ) ψ =
      (if s φ ψ then 1 else 0) - if r₂ φ ≠ φ ∧ s (r₂ φ) ψ then 1 else 0 := fun φ hφ ψ => by
    have hsplit : ∀ χ, ε χ = true → side φ χ =
        (if χ = φ then 1 else 0) - if r₂ φ ≠ φ ∧ χ = r₀ (r₂ φ) then 1 else 0 := fun χ hχ => by
      have hne₁ : χ ≠ r₀ φ := fun e => by rw [e, hε₀, hφ] at hχ; exact Bool.false_ne_true hχ
      by_cases hr : r₂ φ = φ
      · by_cases e : χ = φ <;> simp [side, hr, e, hne₁, (h.ne₀ φ).symm]
      · have hne₂ : χ ≠ r₂ φ := fun e => by
          rw [e, hε₂ φ hr, hφ] at hχ; exact Bool.false_ne_true hχ
        have h₃ : φ ≠ r₀ (r₂ φ) := fun e => h.ne₀₂ φ (by conv_lhs => rw [e, h.invol₀])
        by_cases e : χ = φ
        · simp [side, hr, e, h₃]
        · by_cases e' : χ = r₀ (r₂ φ) <;> simp [side, hr, e, e', hne₁, hne₂, h₃.symm, h.ne₀ (r₂ φ)]
    have hmem : ∀ χ, s ψ (r₀ χ) ↔ s χ ψ := fun χ =>
      ⟨fun e => Setoid.symm' _ (Setoid.trans' _ e (Setoid.symm' _ (circleSetoid_left _ _ χ))),
        fun e => Setoid.trans' _ (Setoid.symm' _ e) (circleSetoid_left _ _ χ)⟩
    unfold polygonSum
    rw [Finset.sum_congr rfl fun χ hχ => hsplit χ (Finset.mem_filter.1 hχ).2.2,
      Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_ite_eq']
      simp [hφ, s, Setoid.comm' (s := circleSetoid r₀ r₁) (x := ψ)]
    · by_cases hr : r₂ φ = φ
      · simp [hr]
      · simp only [ne_eq, hr, not_false_eq_true, true_and]
        rw [Finset.sum_ite_eq']
        simp [hε₀, hε₂ φ hr, hφ, hmem, s]
  have hP₂ : ∀ φ, P φ → P (r₂ φ) := by
    intro φ hP
    wlog hφ : ε φ = true generalizing φ
    · have e := this (r₀ φ) ((hP₁ _ _ (circleSetoid_left r₀ r₁ φ)).1 hP)
        (by simpa [hε₀] using hφ)
      rw [← h.comm] at e
      exact (hP₁ _ _ (circleSetoid_left r₀ r₁ _)).2 e
    by_cases hr : r₂ φ = φ
    · rwa [hr]
    obtain ⟨c, hc₁, hc₂⟩ := hP
    refine ⟨fun χ => c χ - side φ χ,
      ⟨fun χ => by rw [hc₁.apply₀, (hside φ).apply₀]; ring,
        fun χ => by rw [hc₁.apply₂, (hside φ).apply₂]⟩, fun ψ => ?_⟩
    have := hval φ hφ ψ
    simp only [polygonSum] at hc₂ this ⊢
    rw [Finset.sum_sub_distrib, hc₂, this]
    simp [hr]
  have hP : ∀ φ, P φ := by
    have hbase : P φ₀ := by
      cases hφ : ε φ₀
      · have hfix := h.fixed_apply₀ hφ₀
        refine (hP₁ _ _ (circleSetoid_left r₀ r₁ φ₀)).2 ⟨side (r₀ φ₀), hside _, fun ψ => ?_⟩
        rw [hval _ (by simp [hε₀, hφ])]
        simp [hfix]
      · exact ⟨side φ₀, hside _, fun ψ => by rw [hval _ hφ]; simp [hφ₀]⟩
    intro φ
    have : flagSetoid r₀ r₁ r₂ ≤ Setoid.ker P := flagSetoid_le
      (fun φ => propext (hP₁ _ _ (circleSetoid_left r₀ r₁ φ)))
      (fun φ => propext (hP₁ _ _ (circleSetoid_right r₀ r₁ φ)))
      fun φ => propext ⟨hP₂ φ, fun e => h.invol₂ φ ▸ hP₂ _ e⟩
    exact (Iff.of_eq (this (hc φ₀ φ))).1 hbase
  choose unit hunit hunit' using fun q : Quotient s => hP q.out
  refine ⟨fun χ => ∑ q : Quotient s, v q.out * unit q χ, ⟨fun χ => ?_, fun χ => ?_⟩, fun φ => ?_⟩
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun q _ => by rw [(hunit q).apply₀]; ring
  · exact Finset.sum_congr rfl fun q _ => by rw [(hunit q).apply₂]
  · simp only [polygonSum] at hunit' ⊢
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hunit']
    rw [Finset.sum_eq_single (Quotient.mk s φ)]
    · rw [if_pos (Quotient.mk_out φ), mul_one]
      exact hv _ _ (Quotient.mk_out φ)
    · intro q _ hq
      rw [if_neg fun e => hq (by rw [← Quotient.out_eq q]; exact Quotient.sound e), mul_zero]
    · exact fun e => absurd (Finset.mem_univ _) e

omit [Fintype Φ] in
/-- **The sum over a union of polygons is the sum over the sides that leave it.** -/
theorem sum_eq_sum_frontier (h : IsBorderedSurface r₀ r₁ r₂) {ε : Φ → Bool}
    (hε₀ : ∀ φ, ε (r₀ φ) = !ε φ) (hε₂ : ∀ φ, r₂ φ ≠ φ → ε (r₂ φ) = !ε φ) {c : Φ → ℤ}
    (hc : IsCochain r₀ r₂ c) [DecidableEq Φ] {K : Finset Φ} (hK : ∀ φ, r₀ φ ∈ K ↔ φ ∈ K) :
    ∑ φ ∈ K with ε φ = true, c φ =
      ∑ φ ∈ K with ε φ = true ∧ (r₂ φ ∉ K ∨ r₂ φ = φ), c φ := by
  rw [← Finset.sum_filter_add_sum_filter_not (K.filter fun φ => ε φ = true)
    (fun φ => r₂ φ ∉ K ∨ r₂ φ = φ), Finset.filter_filter, add_eq_left, Finset.filter_filter]
  refine Finset.sum_involution (fun φ _ => r₀ (r₂ φ)) (fun φ _ => ?_) (fun φ hφ _ e => ?_)
    (fun φ hφ => ?_) fun φ _ => ?_
  · rw [hc.apply₀, hc.apply₂, add_neg_cancel]
  · exact h.ne₀₂ φ (by conv_lhs => rw [← e, h.invol₀])
  · simp only [Finset.mem_filter, not_or, not_not] at hφ ⊢
    obtain ⟨hφK, hεφ, hr, hne⟩ := hφ
    refine ⟨(hK _).2 hr, by simp [hε₀, hε₂ φ hne, hεφ], ?_, ?_⟩
    · rw [← h.comm, h.invol₂]
      exact (hK φ).2 hφK
    · rw [← h.comm, h.invol₂]
      exact fun e => hne (r₀.injective e).symm
  · rw [← h.comm, h.invol₂, h.invol₀]

end LowDimensionalTopology.Matching
