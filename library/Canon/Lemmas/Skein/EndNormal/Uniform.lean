/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.EndNormal.Main
import Canon.Lemmas.Skein.Wall.ArcLengthwise

/-!
# The end normal form with prescribed speed and height

The straight ends of the end normal form of a boundary tangle
(`Skein.IsTangleParam.exists_isotopicB_straightEnds`) can be given one prescribed speed and one
prescribed half-height, small enough, at all ends: the bands are made thinner and their
rectangles are run through at other speeds near the ends.  So two tangles on the two sides of a
seam can be brought to ends which match.

## Main results

* `Skein.IsTangleParam.exists_isotopicB_linearEnds_endSegment_of_mem`,
  `Skein.IsTangleParam.exists_isotopicB_linearEnds_of_mem`: near every end `e` of a rectangle
  `j` in a given set of ends the band is `(τ, s) ↦ (ψ j e (κ * τ, y₀ j e), h + ρ * s)` for
  `τ ≤ δ`, with `κ` and `ρ` prescribed; all ends are vertical segments of half-height `ρ`
  about the old middle points.
* `Skein.IsTangleParam.exists_isotopicB_linearEnds`: the same at all ends.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **The end normal form with prescribed speed and height, at the ends of a given set, with
the ends of the new tangle.**  Let `P` be a set of ends of a boundary tangle of a surface and
`ψ j e` oriented charts at the boundary with the end point of every end `(j, e)` of `P` at the
point `ψ j e (0, y₀ j e)`, `|y₀ j e| < 3`.  Then there is `ρ₁ > 0` such that for every
half-height `0 < ρ ≤ ρ₁` and every speed `κ > 0` the tangle is isotopic, for every labelling of
its ends, to a tangle every end of which is the vertical segment of half-height `ρ` about the
middle point of the old end, and whose rectangle `j` is, up to a distance `δ > 0` from its end
`e`, the ribbon `(τ, s) ↦ (ψ j e (κ * τ, y₀ j e), h + ρ * s)` for every end `(j, e)` of `P`,
where `h` is the height of the end point. -/
theorem _root_.Skein.IsTangleParam.exists_isotopicB_linearEnds_endSegment_of_mem [T2Space S]
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) (P : Set (Fin m × Bool))
    {ψ : Fin m → Bool → EuclideanHalfSpace 2 → S}
    (hψ : ∀ q ∈ P, IsOrientedHalfDisc o (ψ q.1 q.2))
    {y₀ : Fin m → Bool → ℝ} (hy₀ : ∀ q ∈ P, |y₀ q.1 q.2| < 3)
    (hend : ∀ q ∈ P, (a q.1 (fromEnd q.2 0, 0)).1 = ψ q.1 q.2 (halfPlanePt 0 (y₀ q.1 q.2))) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ → ∀ κ : ℝ, 0 < κ →
      ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ)
        (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c' a') (δ : ℝ), 0 < δ ∧
        (∀ {L : Type} (σ : Fin m → Bool → L),
          (StatedTangle.ofParam hp σ).IsotopicB (StatedTangle.ofParam h' σ)) ∧
        (∀ j e, ∀ s ∈ Icc (-1 : ℝ) 1, a' j (fromEnd e 0, s) =
          ((a j (fromEnd e 0, 0)).1, (a j (fromEnd e 0, 0)).2 + ρ * s)) ∧
        ∀ q ∈ P, ∀ τ ∈ Icc (0 : ℝ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
          a' q.1 (fromEnd q.2 τ, s) =
            (ψ q.1 q.2 (halfPlanePt (κ * τ) (y₀ q.1 q.2)),
              (a q.1 (fromEnd q.2 0, 0)).2 + ρ * s) := by
  classical
  obtain ⟨c₁, a₁, h₁, ρ₁, hρ₁, hiso₁, hmid₁, hstr⟩ :=
    hp.exists_isotopicB_straightEnds_of_mem P hψ hy₀ hend
  refine ⟨ρ₁, hρ₁, fun ρ hρ hρρ₁ κ hκ => ?_⟩
  -- the windows and the speeds of the straight ends; at the other ends the speed is `κ`
  have hstr' : ∀ j e, ∃ w κ' : ℝ, 0 < w ∧ w ≤ 1 / 4 ∧ 0 < κ' ∧ ((j, e) ∈ P →
      ∀ τ ∈ Icc (0 : ℝ) w, ∀ s ∈ Icc (-1 : ℝ) 1, a₁ j (fromEnd e τ, s) =
        (ψ j e (halfPlanePt (κ' * τ) (y₀ j e)), (a j (fromEnd e 0, 0)).2 + ρ₁ * s)) := by
    intro j e
    by_cases hq : (j, e) ∈ P
    · obtain ⟨w, κ', hw, hw4, hκ', hwin⟩ := hstr (j, e) hq
      exact ⟨w, κ', hw, hw4, hκ', fun _ => hwin⟩
    · exact ⟨1 / 4, κ, by norm_num, le_rfl, hκ, fun h => absurd h hq⟩
  choose w κ' hw hw4 hκ' hwin using hstr'
  -- thinner bands
  set t : ℝ := ρ / ρ₁ with ht
  have htpos : 0 < t := div_pos hρ hρ₁
  have ht1 : t ≤ 1 := (div_le_one hρ₁).2 hρρ₁
  have hρt : ρ₁ * t = ρ := by
    rw [ht]
    field_simp
  have h₂ := h₁.thinBand htpos ht1
  -- the speeds at the ends
  have hv : ∀ j e, 0 < κ' j e / κ := fun j e => div_pos (hκ' j e) hκ
  have hθex : ∀ j, ∃ (θ : ℝ → ℝ) (r : ℝ), ContDiff ℝ ∞ θ ∧ (∀ x, 0 < deriv θ x) ∧ 0 < r ∧
      (∀ x, x ≤ r → θ x = x / (κ' j false / κ)) ∧
      ∀ x, 1 - r ≤ x → θ x = 1 - (1 - x) / (κ' j true / κ) := fun j =>
    MonotoneInterpolation.exists_contDiff_endSlopes (hv j false) (hv j true)
  choose θ r hθ hθd hr hθ0 hθ1 using hθex
  have hθ00 : ∀ j, θ j 0 = 0 := fun j => by
    rw [hθ0 j 0 (hr j).le, zero_div]
  have hθ11 : ∀ j, θ j 1 = 1 := fun j => by
    rw [hθ1 j 1 (by linarith [hr j]), sub_self, zero_div, sub_zero]
  obtain ⟨h₃, hB, hE⟩ := h₂.comp_lengthwise hθ hθd hθ00 hθ11
  -- near an end the new parameter is a multiple of the distance from the end
  have hθend : ∀ j e, ∀ τ ∈ Icc (0 : ℝ) (r j),
      θ j (fromEnd e τ) = fromEnd e (τ / (κ' j e / κ)) := by
    intro j e τ hτ
    cases e
    · exact hθ0 j τ hτ.2
    · simp only [fromEnd_true]
      rw [hθ1 j (1 - τ) (by linarith [hτ.2])]
      ring
  -- one distance for all ends
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ q : Fin m × Bool, δ ≤ min (r q.1) (w q.1 q.2 * (κ' q.1 q.2 / κ)) := by
    have hpos : ∀ q : Fin m × Bool, 0 < min (r q.1) (w q.1 q.2 * (κ' q.1 q.2 / κ)) := fun q =>
      lt_min (hr q.1) (mul_pos (hw q.1 q.2) (hv q.1 q.2))
    rcases isEmpty_or_nonempty (Fin m × Bool) with hem | hne
    · exact ⟨1, one_pos, fun q => isEmptyElim q⟩
    · obtain ⟨q₀, hq₀⟩ := Finite.exists_min fun q : Fin m × Bool =>
        min (r q.1) (w q.1 q.2 * (κ' q.1 q.2 / κ))
      exact ⟨_, hpos q₀, hq₀⟩
  have htsmem : ∀ s ∈ Icc (-1 : ℝ) 1, t * s ∈ Icc (-1 : ℝ) 1 := by
    intro s hs
    have h1 : |t * s| ≤ 1 := by
      rw [abs_mul, abs_of_pos htpos]
      exact mul_le_one₀ ht1 (abs_nonneg s) (abs_le.2 hs)
    exact abs_le.1 h1
  refine ⟨_, _, h₃, δ, hδ, fun {L} σ => ?_, fun j e s hs => ?_, fun q hq τ hτ s hs => ?_⟩
  · refine (hiso₁ σ).trans (h₁.isotopicB_thinBand σ htpos ht1 rfl ?_)
    show (bandSystemSet _ _, bandEnds _ σ) = _
    rw [hB, hE σ]
  · -- the ends
    show thinBand t a₁ j (θ j (fromEnd e 0), s) = _
    have hθe : θ j (fromEnd e 0) = fromEnd e 0 := by
      cases e
      · simpa using hθ00 j
      · simpa using hθ11 j
    rw [hθe, thinBand_apply, hmid₁ j e (t * s) (htsmem s hs), ← mul_assoc, hρt]
  · obtain ⟨j, e⟩ := q
    have hτr : τ ∈ Icc (0 : ℝ) (r j) := ⟨hτ.1, hτ.2.trans ((hδle (j, e)).trans (min_le_left _ _))⟩
    have hτw : τ / (κ' j e / κ) ∈ Icc (0 : ℝ) (w j e) := by
      refine ⟨div_nonneg hτ.1 (hv j e).le, ?_⟩
      rw [div_le_iff₀ (hv j e)]
      exact hτ.2.trans ((hδle (j, e)).trans (min_le_right _ _))
    have hts : t * s ∈ Icc (-1 : ℝ) 1 := htsmem s hs
    show thinBand t a₁ j (θ j (fromEnd e τ), s) = _
    rw [thinBand_apply, hθend j e τ hτr, hwin j e hq _ hτw _ hts]
    refine Prod.ext ?_ ?_
    · show ψ j e (halfPlanePt (κ' j e * (τ / (κ' j e / κ))) (y₀ j e)) = _
      have e1 : κ' j e * (τ / (κ' j e / κ)) = κ * τ := by
        have := (hκ' j e).ne'
        field_simp
      rw [e1]
    · show (a j (fromEnd e 0, 0)).2 + ρ₁ * (t * s) = (a j (fromEnd e 0, 0)).2 + ρ * s
      rw [← mul_assoc, hρt]

/-- **The end normal form with prescribed speed and height, at the ends of a given set.**  Let
`P` be a set of ends of a boundary tangle of a surface and `ψ j e` oriented charts at the
boundary with the end point of every end `(j, e)` of `P` at the point `ψ j e (0, y₀ j e)`,
`|y₀ j e| < 3`.  Then there is `ρ₁ > 0` such that for every half-height `0 < ρ ≤ ρ₁` and every
speed `κ > 0` the tangle is isotopic, for every labelling of its ends, to a tangle with the
same middle points of all ends whose rectangle `j` is, up to a distance `δ > 0` from its end
`e`, the ribbon `(τ, s) ↦ (ψ j e (κ * τ, y₀ j e), h + ρ * s)` for every end `(j, e)` of `P`,
where `h` is the height of the end point. -/
theorem _root_.Skein.IsTangleParam.exists_isotopicB_linearEnds_of_mem [T2Space S]
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) (P : Set (Fin m × Bool))
    {ψ : Fin m → Bool → EuclideanHalfSpace 2 → S}
    (hψ : ∀ q ∈ P, IsOrientedHalfDisc o (ψ q.1 q.2))
    {y₀ : Fin m → Bool → ℝ} (hy₀ : ∀ q ∈ P, |y₀ q.1 q.2| < 3)
    (hend : ∀ q ∈ P, (a q.1 (fromEnd q.2 0, 0)).1 = ψ q.1 q.2 (halfPlanePt 0 (y₀ q.1 q.2))) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ → ∀ κ : ℝ, 0 < κ →
      ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ)
        (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c' a') (δ : ℝ), 0 < δ ∧
        (∀ {L : Type} (σ : Fin m → Bool → L),
          (StatedTangle.ofParam hp σ).IsotopicB (StatedTangle.ofParam h' σ)) ∧
        (∀ j e, a' j (fromEnd e 0, 0) = a j (fromEnd e 0, 0)) ∧
        ∀ q ∈ P, ∀ τ ∈ Icc (0 : ℝ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
          a' q.1 (fromEnd q.2 τ, s) =
            (ψ q.1 q.2 (halfPlanePt (κ * τ) (y₀ q.1 q.2)),
              (a q.1 (fromEnd q.2 0, 0)).2 + ρ * s) := by
  obtain ⟨ρ₁, hρ₁, H⟩ := hp.exists_isotopicB_linearEnds_endSegment_of_mem P hψ hy₀ hend
  refine ⟨ρ₁, hρ₁, fun ρ hρ hρρ₁ κ hκ => ?_⟩
  obtain ⟨c', a', h', δ, hδ, hiso, hseg, hlin⟩ := H ρ hρ hρρ₁ κ hκ
  refine ⟨c', a', h', δ, hδ, hiso, fun j e => ?_, hlin⟩
  rw [hseg j e 0 ⟨by norm_num, by norm_num⟩, mul_zero, add_zero]

/-- **The end normal form with prescribed speed and height.**  Let `ψ j e` be oriented charts
at the boundary of a surface with the end points of a boundary tangle at the points
`ψ j e (0, y₀ j e)`, `|y₀ j e| < 3`.  Then there is `ρ₁ > 0` such that for every half-height
`0 < ρ ≤ ρ₁` and every speed `κ > 0` the tangle is isotopic, for every labelling of its ends,
to a tangle whose rectangle `j` is, up to a distance `δ > 0` from its end `e`, the ribbon
`(τ, s) ↦ (ψ j e (κ * τ, y₀ j e), h + ρ * s)`, where `h` is the height of the end point. -/
theorem _root_.Skein.IsTangleParam.exists_isotopicB_linearEnds [T2Space S]
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a)
    {ψ : Fin m → Bool → EuclideanHalfSpace 2 → S} (hψ : ∀ j e, IsOrientedHalfDisc o (ψ j e))
    {y₀ : Fin m → Bool → ℝ} (hy₀ : ∀ j e, |y₀ j e| < 3)
    (hend : ∀ j e, (a j (fromEnd e 0, 0)).1 = ψ j e (halfPlanePt 0 (y₀ j e))) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ → ∀ κ : ℝ, 0 < κ →
      ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ)
        (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c' a') (δ : ℝ), 0 < δ ∧
        (∀ {L : Type} (σ : Fin m → Bool → L),
          (StatedTangle.ofParam hp σ).IsotopicB (StatedTangle.ofParam h' σ)) ∧
        ∀ j e, ∀ τ ∈ Icc (0 : ℝ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
          a' j (fromEnd e τ, s) =
            (ψ j e (halfPlanePt (κ * τ) (y₀ j e)), (a j (fromEnd e 0, 0)).2 + ρ * s) := by
  obtain ⟨ρ₁, hρ₁, H⟩ := hp.exists_isotopicB_linearEnds_of_mem univ
    (fun q _ => hψ q.1 q.2) (fun q _ => hy₀ q.1 q.2) fun q _ => hend q.1 q.2
  refine ⟨ρ₁, hρ₁, fun ρ hρ hρρ₁ κ hκ => ?_⟩
  obtain ⟨c', a', h', δ, hδ, hiso, -, hlin⟩ := H ρ hρ hρρ₁ κ hκ
  exact ⟨c', a', h', δ, hδ, hiso, fun j e => hlin (j, e) (mem_univ _)⟩

end Skein.KRel
