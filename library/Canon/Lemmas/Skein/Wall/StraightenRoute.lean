/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Reidemeister.RegularStability

/-!
# A route from a transversal direction to the vertical direction

Let `g` be a vector of space which is not vertical and `ν` a vector which is not a multiple of
`g`.  There is a horizontal vector `Z` such that no vector of the segment from `ν` to `Z` and of
the segment from `Z` to the vertical unit vector is a multiple of `g`
(`Skein.KRel.exists_route_linearIndependent`).  It is the route along which the direction of a
transversal of a band is turned to the vertical direction, with `g` the direction of the core.
-/

open Set

noncomputable section

namespace Skein.KRel

/-- A vector `v` of space is not a multiple of a vector `g` if the third component
`g 0 * v 1 - g 1 * v 0` of their cross product does not vanish. -/
theorem linearIndependent_of_cross_ne_zero {g v : EuclideanSpace ℝ (Fin 3)}
    (h : g 0 * v 1 - g 1 * v 0 ≠ 0) : LinearIndependent ℝ ![g, v] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h0 : a * g 0 + b * v 0 = 0 := by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hab
  have h1 : a * g 1 + b * v 1 = 0 := by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hab
  have hb : b = 0 := by
    have h2 : b * (g 0 * v 1 - g 1 * v 0) = 0 := by linear_combination g 0 * h1 - g 1 * h0
    exact (mul_eq_zero.1 h2).resolve_right h
  have ha : a = 0 := by
    rw [hb, zero_mul, add_zero] at h0 h1
    by_contra ha
    apply h
    rw [(mul_eq_zero.1 h0).resolve_left ha, (mul_eq_zero.1 h1).resolve_left ha]
    ring
  exact ⟨ha, hb⟩

/-- **The two-leg route.**  Let `g`, `ν` be linearly independent vectors of space, `g` not
vertical.  There is a vector `Z` such that no vector of the two legs from `ν` to `Z` and from
`Z` to the vertical unit vector is a multiple of `g`. -/
theorem exists_route_linearIndependent {g ν : EuclideanSpace ℝ (Fin 3)}
    (hgν : LinearIndependent ℝ ![g, ν]) (hg : Reidemeister.shadowL g ≠ 0) :
    ∃ Z : EuclideanSpace ℝ (Fin 3), ∀ σ₁ ∈ Icc (0 : ℝ) 1, ∀ σ₂ ∈ Icc (0 : ℝ) 1,
      (σ₁ = 1 ∨ σ₂ = 0) → LinearIndependent ℝ ![g, (1 - σ₁) • ν + (σ₁ * (1 - σ₂)) • Z +
        σ₂ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)] := by
  have hpos : 0 < g 0 ^ 2 + g 1 ^ 2 := by
    by_contra hle
    have h0 : g 0 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]
    have h1 : g 1 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]
    apply hg
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1
  -- the sign of the cross product of `g` and `ν`
  obtain ⟨ε, hε, hεd⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ 0 ≤ ε * (g 0 * ν 1 - g 1 * ν 0) := by
    rcases le_total 0 (g 0 * ν 1 - g 1 * ν 0) with h | h
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  refine ⟨!₂[-(ε * g 1), ε * g 0, 0], fun σ₁ hσ₁ σ₂ hσ₂ hor => ?_⟩
  -- the third component of the cross product with `g` along the route
  have hcross : g 0 * ((1 - σ₁) • ν + (σ₁ * (1 - σ₂)) • (!₂[-(ε * g 1), ε * g 0, 0] :
      EuclideanSpace ℝ (Fin 3)) + σ₂ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1 -
      g 1 * ((1 - σ₁) • ν + (σ₁ * (1 - σ₂)) • (!₂[-(ε * g 1), ε * g 0, 0] :
        EuclideanSpace ℝ (Fin 3)) + σ₂ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 =
      (1 - σ₁) * (g 0 * ν 1 - g 1 * ν 0) + σ₁ * (1 - σ₂) * ε * (g 0 ^ 2 + g 1 ^ 2) := by
    simp
    ring
  by_cases hend : (σ₁ = 0 ∧ σ₂ = 0) ∨ (σ₁ = 1 ∧ σ₂ = 1)
  · rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa using hgν
    · -- the vertical unit vector is not a multiple of `g`
      refine LinearIndependent.pair_iff.2 fun a b hab => ?_
      have h0 : a * g 0 = 0 := by
        simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hab
      have h1 : a * g 1 = 0 := by
        simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hab
      have h2 : a * g 2 + b = 0 := by
        simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hab
      have ha : a = 0 := by
        by_contra ha
        have h0' := (mul_eq_zero.1 h0).resolve_left ha
        have h1' := (mul_eq_zero.1 h1).resolve_left ha
        rw [h0', h1'] at hpos
        norm_num at hpos
      rw [ha, zero_mul, zero_add] at h2
      exact ⟨ha, h2⟩
  · refine linearIndependent_of_cross_ne_zero ?_
    rw [hcross]
    intro hzero
    have hmul : ε * ((1 - σ₁) * (g 0 * ν 1 - g 1 * ν 0) +
        σ₁ * (1 - σ₂) * ε * (g 0 ^ 2 + g 1 ^ 2)) = 0 := by rw [hzero, mul_zero]
    have hexp : (1 - σ₁) * (ε * (g 0 * ν 1 - g 1 * ν 0)) + σ₁ * (1 - σ₂) * (g 0 ^ 2 + g 1 ^ 2) =
        0 := by
      linear_combination hmul - σ₁ * (1 - σ₂) * (g 0 ^ 2 + g 1 ^ 2) * hε
    have h1 : 0 ≤ (1 - σ₁) * (ε * (g 0 * ν 1 - g 1 * ν 0)) :=
      mul_nonneg (sub_nonneg.2 hσ₁.2) hεd
    have h2 : 0 ≤ σ₁ * (1 - σ₂) := mul_nonneg hσ₁.1 (sub_nonneg.2 hσ₂.2)
    have h3 : σ₁ * (1 - σ₂) = 0 := by
      by_contra hne
      have : 0 < σ₁ * (1 - σ₂) * (g 0 ^ 2 + g 1 ^ 2) :=
        mul_pos (lt_of_le_of_ne h2 (Ne.symm hne)) hpos
      linarith
    rcases hor with rfl | rfl
    · rw [one_mul] at h3
      exact hend (Or.inr ⟨rfl, by linarith⟩)
    · rw [sub_zero, mul_one] at h3
      exact hend (Or.inl ⟨h3, rfl⟩)

end Skein.KRel
