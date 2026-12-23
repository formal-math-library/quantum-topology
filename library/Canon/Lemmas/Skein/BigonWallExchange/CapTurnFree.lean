/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.PreformTurn
import Canon.Lemmas.Skein.BigonWallExchange.SweptFree

/-!
# The flat band between the two ends of a picture lies in the free region

The turn of the strip which replaces the cap of an exchange of states at a wall is moved, in
the thickened strip `[0, 1] × ℝ × ℝ`, through the flat band over the segment between the two
ends of the picture `(ψ, f)` on the wall, at the levels between a level of the squeezed strip
near the squeezed wall and the wall.  This band lies in the free region of the exchange over a
rectangle of the picture: beyond the squeezed wall it lies in the open box at the wall over the
rectangle, and up to the squeezed wall it is the squeeze of a part of the half-ball of the
picture, as soon as the points over the rectangle near the wall are points of the half-ball.

## Main statements

* `Skein.Bigon.IsPictureRect.segment_mem`: the segment between the two ends of a picture lies
  in every rectangle of the picture.
* `Skein.Bigon.stripPt_mem_exchangeFree`: the flat band over this segment lies in the free
  region.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ}

/-- The segment between the two ends of a picture lies in every rectangle of the picture. -/
theorem IsPictureRect.segment_mem {y₀ y₁ h₀ h₁ : ℝ} (hK : IsPictureRect ψ f y₀ y₁ h₀ h₁)
    (hf : f 0 ≤ f 1) (o : Bool) {S' : ℝ} (hS' : S' ∈ Icc (0 : ℝ) 1) :
    ((pictureEnd ψ f o).1 + S' * ((pictureEnd ψ f (!o)).1 - (pictureEnd ψ f o).1),
      (1 - S') * (pictureEnd ψ f o).2 + S' * (pictureEnd ψ f (!o)).2) ∈
        Icc y₀ y₁ ×ˢ Icc h₀ h₁ := by
  have h1 := ((convex_Icc y₀ y₁).prod (convex_Icc h₀ h₁)).add_smul_sub_mem
    (hK.pictureEnd_mem hf o) (hK.pictureEnd_mem hf (!o)) hS'
  have e : ((pictureEnd ψ f o).1 + S' * ((pictureEnd ψ f (!o)).1 - (pictureEnd ψ f o).1),
      (1 - S') * (pictureEnd ψ f o).2 + S' * (pictureEnd ψ f (!o)).2) =
      pictureEnd ψ f o + S' • (pictureEnd ψ f (!o) - pictureEnd ψ f o) := by
    refine Prod.ext rfl ?_
    change (1 - S') * (pictureEnd ψ f o).2 + S' * (pictureEnd ψ f (!o)).2 =
      (pictureEnd ψ f o).2 + S' * ((pictureEnd ψ f (!o)).2 - (pictureEnd ψ f o).2)
    ring
  rw [e]
  exact h1

/-- **The flat band between the two ends of a picture lies in the free region.**  Let
`[y₀, y₁] × [h₀, h₁]` be a rectangle of the picture `(ψ, f)` at the wall `r` of the thickened
strip, and let every point over the rectangle within the distance `η` of the wall be a point
of the part `x₀ ≤ 231/100` of the half-ball of the picture.  Then a point over the segment
between the two ends of the picture, at a level `v` of the strip between the squeezed wall and
the wall, the wall excepted, or of the squeezed strip within the distance `η / 3` of the
squeezed wall, is a point of the free region of the exchange over the rectangle. -/
theorem stripPt_mem_exchangeFree {r : Bool} (hf : IsHeightChange f) {y₀ y₁ h₀ h₁ η : ℝ}
    (hK : IsPictureRect ψ f y₀ y₁ h₀ h₁)
    (hbox : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, |(p.1.1 : ℝ) - wallX r| ≤ η →
      (p.1.2, p.2) ∈ Icc y₀ y₁ ×ˢ Icc h₀ h₁ →
      p ∈ Prod.map ψ f '' (standardHalfBall ∩ {z | z.1.1 0 ≤ 231 / 100}))
    (o : Bool) {v S' : ℝ} (hS' : S' ∈ Icc (0 : ℝ) 1)
    (hv : cond r (2 / 3 - η / 3 ≤ v ∧ 1 / 3 ≤ v ∧ v < 1)
      (0 < v ∧ v ≤ 2 / 3 ∧ v ≤ 1 / 3 + η / 3)) :
    stripPt v ((pictureEnd ψ f o).1 + S' * ((pictureEnd ψ f (!o)).1 - (pictureEnd ψ f o).1))
      ((1 - S') * (pictureEnd ψ f o).2 + S' * (pictureEnd ψ f (!o)).2) ∈
        exchangeFree r ψ f (Icc y₀ y₁ ×ˢ Icc h₀ h₁) := by
  have hmem := hK.segment_mem ((strictMono_of_deriv_pos hf.2).monotone zero_le_one) o hS'
  set y : ℝ := (pictureEnd ψ f o).1 + S' * ((pictureEnd ψ f (!o)).1 - (pictureEnd ψ f o).1)
    with hy
  set h : ℝ := (1 - S') * (pictureEnd ψ f o).2 + S' * (pictureEnd ψ f (!o)).2 with hh
  -- the level of a point with given coordinates
  have hlevel : ∀ x ∈ Icc (0 : ℝ) 1, ((stripPt x y h).1.1 : ℝ) = x := fun x hx =>
    congrArg Prod.fst (coords_stripPt hx y h)
  -- up to the squeezed wall the point is the squeeze of a point near the wall
  have hsq : 3 * v - 1 ∈ Icc (0 : ℝ) 1 → |3 * v - 1 - wallX r| ≤ η →
      stripPt v y h ∈ exchangeFree r ψ f (Icc y₀ y₁ ×ˢ Icc h₀ h₁) := by
    intro hl hη
    refine Or.inl ⟨stripPt (3 * v - 1) y h, hbox _ ?_ hmem, ?_⟩
    · rw [hlevel _ hl]
      exact hη
    · rw [collarPt_stripPt hl y h]
      congr 1
      ring
  cases r
  · -- the left wall
    obtain ⟨hv0, hv23, hvη⟩ := hv
    rcases lt_or_ge v (1 / 3) with hlt | hge
    · refine Or.inr ⟨?_, hmem⟩
      change 0 < ((stripPt v y h).1.1 : ℝ) ∧ ((stripPt v y h).1.1 : ℝ) < 1 / 3
      rw [hlevel v ⟨hv0.le, by linarith⟩]
      exact ⟨hv0, hlt⟩
    · have hl : 3 * v - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine hsq hl ?_
      change |3 * v - 1 - 0| ≤ η
      rw [sub_zero, abs_of_nonneg hl.1]
      linarith
  · -- the right wall
    obtain ⟨hvη, hv13, hv1⟩ := hv
    rcases lt_or_ge (2 / 3) v with hlt | hge
    · refine Or.inr ⟨?_, hmem⟩
      change 2 / 3 < ((stripPt v y h).1.1 : ℝ) ∧ ((stripPt v y h).1.1 : ℝ) < 1
      rw [hlevel v ⟨by linarith, hv1.le⟩]
      exact ⟨hlt, hv1⟩
    · have hl : 3 * v - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine hsq hl ?_
      change |3 * v - 1 - 1| ≤ η
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hl.2])]
      linarith

end Skein.Bigon
