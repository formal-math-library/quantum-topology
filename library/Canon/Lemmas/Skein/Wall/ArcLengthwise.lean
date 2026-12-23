/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.ArcReparam
import Canon.Lemmas.Analysis.MonotoneInterpolation

/-!
# Rectangles of a boundary tangle reparametrised lengthwise

The rectangles of a parametrisation of a boundary tangle may be run through at another speed:
the lengthwise variable of each rectangle is changed by an increasing diffeomorphism of the unit
interval, the transversals stay the same segments.  The speeds at the two ends of the interval
can be prescribed.

## Main statements

* `MonotoneInterpolation.exists_contDiff_endSlopes`: a smooth function of the line with positive
  derivative which is `t ↦ t / v₀` near `0` and `t ↦ 1 - (1 - t) / v₁` near `1`.
* `MonotoneInterpolation.bijOn_Icc_of_deriv_pos`: a smooth function with positive derivative
  which fixes `0` and `1` is a bijection of the unit interval.
* `Skein.IsTangleParam.comp_lengthwise`: a tangle param with rectangles reparametrised
  lengthwise is a parametrisation of the same boundary tangle, with the same ends.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace MonotoneInterpolation

/-- **A smooth increasing function with prescribed slopes at the two ends.**  For positive
`v₀`, `v₁` there is a smooth function on the line with positive derivative which is
`t ↦ t / v₀` near `0` and `t ↦ 1 - (1 - t) / v₁` near `1`: on `(-∞, ρ]`, respectively on
`[1 - ρ, ∞)`, for some `ρ > 0`. -/
theorem exists_contDiff_endSlopes {v₀ v₁ : ℝ} (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) :
    ∃ (θ : ℝ → ℝ) (ρ : ℝ), ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧ 0 < ρ ∧
      (∀ t, t ≤ ρ → θ t = t / v₀) ∧ ∀ t, 1 - ρ ≤ t → θ t = 1 - (1 - t) / v₁ := by
  have hu₀ : 0 < min v₀ 1 := lt_min hv₀ one_pos
  have hu₁ : 0 < min v₁ 1 := lt_min hv₁ one_pos
  have hu₀v : min v₀ 1 ≤ v₀ := min_le_left _ _
  have hu₁v : min v₁ 1 ≤ v₁ := min_le_left _ _
  have hu₀1 : min v₀ 1 ≤ 1 := min_le_right _ _
  have hu₁1 : min v₁ 1 ≤ 1 := min_le_right _ _
  -- from the slope `1 / v₀` to the middle line `1 / 4 + t / 2`
  obtain ⟨φ, hφ, hφd, hφ0, hφ1⟩ := exists_contDiff_deriv_pos_of_le
    (a := min v₀ 1 / 8) (b := min v₀ 1 / 4) (f₀ := fun t => t / v₀)
    (f₁ := fun t => 1 / 4 + t / 2) (by linarith) isOpen_univ isOpen_univ (subset_univ _)
    (subset_univ _) (contDiff_id.div_const _).contDiffOn
    (contDiff_const.add (contDiff_id.div_const _)).contDiffOn
    (fun t _ => by
      have : deriv (fun t : ℝ => t / v₀) t = 1 / v₀ := by simp
      rw [this]
      positivity)
    (fun t _ => by
      have : deriv (fun t : ℝ => 1 / 4 + t / 2) t = 1 / 2 := by simp
      rw [this]
      norm_num)
    (fun t ht => by
      have h1 : t / v₀ ≤ 1 / 4 := by
        rw [div_le_iff₀ hv₀]
        linarith [ht.2]
      linarith [ht.1])
  -- from the middle line to the slope `1 / v₁`
  obtain ⟨θ, hθ, hθd, hθ0, hθ1⟩ := exists_contDiff_deriv_pos_of_le
    (a := 1 - min v₁ 1 / 4) (b := 1 - min v₁ 1 / 8) (f₀ := φ)
    (f₁ := fun t => 1 - (1 - t) / v₁) (by linarith) isOpen_univ isOpen_univ (subset_univ _)
    (subset_univ _) hφ.contDiffOn
    (contDiff_const.sub ((contDiff_const.sub contDiff_id).div_const _)).contDiffOn
    (fun t _ => hφd t)
    (fun t _ => by
      have : deriv (fun t : ℝ => 1 - (1 - t) / v₁) t = 1 / v₁ := by
        have h1 : HasDerivAt (fun t : ℝ => 1 - (1 - t) / v₁) (0 - (0 - 1) / v₁) t :=
          (hasDerivAt_const t (1 : ℝ)).sub
            (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).div_const v₁)
        rw [h1.deriv]
        ring
      rw [this]
      positivity)
    (fun t ht => by
      rw [hφ1 t (by linarith [ht.1])]
      have h1 : (1 - t) / v₁ ≤ 1 / 4 := by
        rw [div_le_iff₀ hv₁]
        linarith [ht.1]
      linarith [ht.2])
  refine ⟨θ, min (min v₀ 1) (min v₁ 1) / 8, hθ, hθd, by positivity, fun t ht => ?_,
    fun t ht => ?_⟩
  · have h1 : min (min v₀ 1) (min v₁ 1) ≤ min v₀ 1 := min_le_left _ _
    rw [hθ0 t (by linarith), hφ0 t (by linarith)]
  · have h1 : min (min v₀ 1) (min v₁ 1) ≤ min v₁ 1 := min_le_right _ _
    exact hθ1 t (by linarith)

/-- A smooth function with positive derivative which fixes `0` and `1` maps the unit interval
bijectively onto itself. -/
theorem bijOn_Icc_of_deriv_pos {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hd : ∀ t, 0 < deriv θ t)
    (h0 : θ 0 = 0) (h1 : θ 1 = 1) : BijOn θ (Icc 0 1) (Icc 0 1) := by
  have hmono : StrictMono θ := strictMono_of_deriv_pos hd
  refine ⟨fun t ht => ⟨?_, ?_⟩, hmono.injective.injOn, ?_⟩
  · rw [← h0]
    exact hmono.monotone ht.1
  · rw [← h1]
    exact hmono.monotone ht.2
  · have h := intermediate_value_Icc (zero_le_one' ℝ) hθ.continuous.continuousOn
    rwa [h0, h1] at h

end MonotoneInterpolation

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **A tangle param with rectangles reparametrised lengthwise.**  The rectangles of a
parametrisation of a boundary tangle, read in lengthwise parameters changed by increasing
diffeomorphisms of the unit interval, are a parametrisation of the same boundary tangle, with
the same ends. -/
theorem IsTangleParam.comp_lengthwise (hp : IsTangleParam I X c a) {θ : Fin m → ℝ → ℝ}
    (hθ : ∀ j, ContDiff ℝ ∞ (θ j)) (hd : ∀ j t, 0 < deriv (θ j) t) (h0 : ∀ j, θ j 0 = 0)
    (h1 : ∀ j, θ j 1 = 1) :
    IsTangleParam I X c (fun j p => a j (θ j p.1, p.2)) ∧
      bandSystemSet c (fun j p => a j (θ j p.1, p.2)) = bandSystemSet c a ∧
      ∀ {L : Type*} (σ : Fin m → Bool → L),
        bandEnds (fun j p => a j (θ j p.1, p.2)) σ = bandEnds a σ := by
  have hbij := fun j =>
    MonotoneInterpolation.bijOn_Icc_of_deriv_pos (hθ j) (hd j) (h0 j) (h1 j)
  have hmono : ∀ j, StrictMono (θ j) := fun j => strictMono_of_deriv_pos (hd j)
  refine hp.comp_arc (Θ := fun j p => (θ j p.1, p.2)) (fun j => ?_) (fun j => ?_)
    (fun j p hp => ?_) (fun j p hp => ?_) (fun j t ht => ?_)
  · exact (((hθ j).comp contDiff_fst).prodMk contDiff_snd).contDiffOn
  · refine ⟨fun p hp => ⟨(hbij j).mapsTo hp.1, hp.2⟩, fun p hp q hq hpq => ?_, fun q hq => ?_⟩
    · have hpq' : (θ j p.1, p.2) = (θ j q.1, q.2) := hpq
      exact Prod.ext ((hmono j).injective (Prod.mk.inj hpq').1) (Prod.mk.inj hpq').2
    · obtain ⟨t, ht, htq⟩ := (hbij j).surjOn hq.1
      exact ⟨(t, q.2), ⟨ht, hq.2⟩, Prod.ext htq rfl⟩
  · -- the differential is `(x, y) ↦ (θ' x, y)`
    have hD : HasFDerivAt (Prod.map (θ j) (id : ℝ → ℝ))
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (θ j) p.1)).prodMap
          (ContinuousLinearMap.id ℝ ℝ)) p :=
      HasFDerivAt.prodMap p
        ((hθ j).differentiable (by simp)).differentiableAt.hasDerivAt.hasFDerivAt
        (hasFDerivAt_id p.2)
    have hu : UniqueDiffWithinAt ℝ bandRect p :=
      ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) p hp
    have he : fderivWithin ℝ (fun p : ℝ × ℝ => (θ j p.1, p.2)) bandRect p =
        (ContinuousLinearMap.toSpanSingleton ℝ (deriv (θ j) p.1)).prodMap
          (ContinuousLinearMap.id ℝ ℝ) :=
      hD.hasFDerivWithinAt.fderivWithin hu
    rw [he]
    rintro ⟨x, y⟩ ⟨x', y'⟩ hxy
    have hx : x * deriv (θ j) p.1 = x' * deriv (θ j) p.1 := congrArg Prod.fst hxy
    have hy : y = y' := congrArg Prod.snd hxy
    exact Prod.ext (mul_right_cancel₀ (hd j p.1).ne' hx) hy
  · refine ⟨?_, ?_⟩
    · change θ j p.1 = 0 ↔ p.1 = 0
      rw [← h0 j, (hmono j).injective.eq_iff, h0 j]
    · change θ j p.1 = 1 ↔ p.1 = 1
      rw [← h1 j, (hmono j).injective.eq_iff, h1 j]
  · exact fun s _ s' _ hss' => hss'

end Skein
