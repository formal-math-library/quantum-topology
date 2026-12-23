/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CrossCapMove
import Canon.Lemmas.Skein.Cut.TwistChart
import Canon.Lemmas.Skein.HalfPlaneDisc

/-!
# The standard cap and the cap of the crossing in the chart of the twist

The chart of the twist (`Skein.twistChart`) carries the curves of the cap move
(`Skein.capMoveCurve`) at the times `0` and `1` to the curve of the standard cap and to the
curve of the cap of the crossing at the boundary.  Hence the ribbons of the cap move at these
times are the standard cap `Skein.endCap` and the cap `Skein.crossCap`, and a set which is the
standard cap in the half-ball of a chart at the boundary of a surface is, in the chart of the
twist, the ribbon at the time `0`: replacing the moving part of this ribbon by its position at
the time `1` puts the cap of the crossing in the place of the standard cap.

## Main results

* `Skein.twistChart_capMoveCurve_zero`, `Skein.twistChart_capMoveCurve_one`: the two curves.
* `Skein.image_twistChart_ribbon_capMoveCurve_zero`,
  `Skein.image_twistChart_ribbon_capMoveCurve_one`: the two ribbons are the standard cap and the
  cap of the crossing.
* `Skein.endCap_inter_image_capMoveRegion`, `Skein.endCap_diff_union_image_capMove`: the
  standard cap in the region of the move, and the result of the move.
* `Skein.IsOrientedHalfDisc.inter_image_twistBox`,
  `Skein.IsOrientedHalfDisc.diff_union_image_capMove`: the same in a chart at the boundary of a
  surface.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

/-! ### The thickened chart of the twist -/

/-- The chart of the twist, thickened, is injective on the half-space `d ≤ 22`. -/
theorem injOn_prodMap_twistChart :
    InjOn (Prod.map twistChart (id : ℝ → ℝ)) {z | z.1 0 ≤ 22} := by
  intro z hz w hw h
  have h1 : (Prod.map twistChart id z).1 = (Prod.map twistChart id w).1 := congrArg Prod.fst h
  have h2 : (Prod.map twistChart id z).2 = (Prod.map twistChart id w).2 := congrArg Prod.snd h
  exact Prod.ext (injOn_twistChart hz hw h1) h2

/-! ### The two curves -/

/-- At the time `0` the chart of the twist carries the curve of the cap move to the curve
`τ ↦ (3/2 + τ², capCoord τ)` of the standard cap. -/
theorem twistChart_capMoveCurve_zero (τ : ℝ) :
    twistChart (capMoveCurve 0 τ) = HalfPlaneBand.pt (3 / 2 + τ ^ 2) (capCoord τ) := by
  have h0 : capMoveCurve 0 τ 0 = -capMoveDepth τ := by
    rw [capMoveCurve_apply_zero]
    ring
  rw [twistChart, h0, capMoveCurve_apply_one, twistCoord_neg_capMoveDepth, capMoveDepth]
  congr 1
  ring

/-- At the time `1` the chart of the twist carries the curve of the cap move to the curve of the
cap of the crossing, with the parameter `s = capMoveSide τ`. -/
theorem twistChart_capMoveCurve_one (τ : ℝ) :
    twistChart (capMoveCurve 1 τ) = HalfPlaneBand.pt (11 / 8 + smoothAbs (capMoveSide τ) / 16)
      (twistCoord (-smoothAbs (capMoveSide τ)) (capMoveSide τ)) := by
  have h0 : capMoveCurve 1 τ 0 = -smoothAbs (capMoveSide τ) := by
    rw [capMoveCurve_apply_zero]
    ring
  rw [twistChart, h0, capMoveCurve_apply_one]
  congr 1
  ring

/-- The curve of the standard cap is run through by `τ ↦ (3/2 + τ², capCoord τ)`. -/
private theorem exists_capCoord_eq {x₀ x₁ : ℝ}
    (h : x₁ * x₁ + 2 * Real.smoothTransition (2 - x₀) = 1) :
    ∃ τ : ℝ, 3 / 2 + τ ^ 2 = x₀ ∧ capCoord τ = x₁ := by
  have hc : x₁ ^ 2 = capProfile (x₀ - 3 / 2) := by
    have h2 : (1 : ℝ) / 2 - (x₀ - 3 / 2) = 2 - x₀ := by ring
    rw [capProfile, h2]
    linear_combination h
  have hδ : 0 ≤ x₀ - 3 / 2 := by
    by_contra hneg
    have := capProfile_neg (not_le.1 hneg)
    nlinarith [sq_nonneg x₁]
  have hsq : √(x₀ - 3 / 2) ^ 2 = x₀ - 3 / 2 := Real.sq_sqrt hδ
  have hcc : 0 ≤ capCoord √(x₀ - 3 / 2) := by
    rcases (Real.sqrt_nonneg (x₀ - 3 / 2)).eq_or_lt with h0 | h0
    · rw [← h0, capCoord_zero]
    · exact (capCoord_pos h0).le
  have hccsq : capCoord √(x₀ - 3 / 2) ^ 2 = x₁ ^ 2 := by rw [capCoord_sq, hsq, hc]
  rcases le_or_gt 0 x₁ with h1 | h1
  · exact ⟨√(x₀ - 3 / 2), by rw [hsq]; ring, (sq_eq_sq₀ hcc h1).1 hccsq⟩
  · refine ⟨-√(x₀ - 3 / 2), by rw [neg_sq, hsq]; ring, ?_⟩
    have h2 : capCoord √(x₀ - 3 / 2) = -x₁ :=
      (sq_eq_sq₀ hcc (by linarith)).1 (by rw [hccsq, neg_sq])
    rw [capCoord_neg, h2, neg_neg]

/-! ### The two ribbons -/

/-- At the time `0` the ribbon of the cap move is the standard cap, read in the chart of the
twist. -/
theorem image_twistChart_ribbon_capMoveCurve_zero :
    Prod.map twistChart id '' ribbon (capMoveCurve 0) (fun _ => 0) = endCap := by
  ext p
  constructor
  · rintro ⟨z, ⟨τ, hz1, hz2⟩, rfl⟩
    have hp : (Prod.map twistChart id z).1 = HalfPlaneBand.pt (3 / 2 + τ ^ 2) (capCoord τ) := by
      rw [Prod.map_fst, hz1, twistChart_capMoveCurve_zero]
    refine ⟨?_, by simpa using hz2⟩
    rw [hp, HalfPlaneBand.pt_val_zero, HalfPlaneBand.pt_val_one, max_eq_left (by positivity),
      ← sq, capCoord_sq, capProfile]
    have h2 : (2 : ℝ) - (3 / 2 + τ ^ 2) = 1 / 2 - τ ^ 2 := by ring
    rw [h2]
    ring
  · rintro ⟨hc, hh⟩
    obtain ⟨τ, h0, h1⟩ := exists_capCoord_eq hc
    refine ⟨(capMoveCurve 0 τ, p.2), ⟨τ, rfl, by simpa using hh⟩, Prod.ext ?_ rfl⟩
    rw [Prod.map_fst, twistChart_capMoveCurve_zero, h0, h1]
    exact HalfPlaneBand.pt_val_self p.1

/-- At the time `1` the ribbon of the cap move is the cap of the crossing, read in the chart of
the twist. -/
theorem image_twistChart_ribbon_capMoveCurve_one :
    Prod.map twistChart id '' ribbon (capMoveCurve 1) (fun _ => 0) = crossCap := by
  ext p
  constructor
  · rintro ⟨z, ⟨τ, hz1, hz2⟩, rfl⟩
    have hp : (Prod.map twistChart id z).1 = HalfPlaneBand.pt
        (11 / 8 + smoothAbs (capMoveSide τ) / 16)
        (twistCoord (-smoothAbs (capMoveSide τ)) (capMoveSide τ)) := by
      rw [Prod.map_fst, hz1, twistChart_capMoveCurve_one]
    have hpos := smoothAbs_pos (capMoveSide τ)
    refine ⟨capMoveSide τ, ?_, ?_, by simpa using hz2⟩
    · rw [hp, HalfPlaneBand.pt_val_zero, max_eq_left (by positivity)]
    · rw [hp, HalfPlaneBand.pt_val_one]
  · rintro ⟨s, h0, h1, hh⟩
    obtain ⟨τ, rfl⟩ := surjective_capMoveSide s
    refine ⟨(capMoveCurve 1 τ, p.2), ⟨τ, rfl, by simpa using hh⟩, Prod.ext ?_ rfl⟩
    rw [Prod.map_fst, twistChart_capMoveCurve_one, ← h0, ← h1]
    exact HalfPlaneBand.pt_val_self p.1

/-! ### The region and the moving parts -/

/-- The chart of the twist carries the region of the cap move into the standard half-ball. -/
theorem image_twistChart_capMoveRegion_subset :
    Prod.map twistChart id '' capMoveRegion ⊆ standardHalfBall := by
  rintro _ ⟨z, ⟨h1, h2, h3⟩, rfl⟩
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · change |(twistChart z.1).val 0| ≤ 3
      rw [twistChart_val_zero (by linarith), abs_le]
      constructor <;> linarith
    · change |(twistChart z.1).val 1| ≤ 3
      rw [twistChart_val_one]
      exact (abs_twistCoord_lt _ _).le.trans (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
  · change z.2 ∈ Icc (-3 : ℝ) 3
    exact ⟨by linarith [(abs_lt.1 h3).1], by linarith [(abs_lt.1 h3).2]⟩

private theorem ribbon_capMoveCurve_zero_subset :
    ribbon (capMoveCurve 0) (fun _ => 0) ⊆ {z | z.1 0 ≤ 22} := by
  rintro z ⟨τ, hz1, -⟩
  change z.1 0 ≤ 22
  rw [hz1, capMoveCurve_apply_zero]
  linarith [two_le_capMoveDepth τ]

private theorem capMoveRegion_subset : capMoveRegion ⊆ {z | z.1 0 ≤ 22} := by
  rintro z ⟨-, h2, -⟩
  change z.1 0 ≤ 22
  linarith

/-- In the image of the region of the cap move, the standard cap is the ribbon of the cap move
at the time `0`. -/
theorem endCap_inter_image_capMoveRegion :
    endCap ∩ Prod.map twistChart id '' capMoveRegion =
      Prod.map twistChart id '' (ribbon (capMoveCurve 0) (fun _ => 0) ∩ capMoveRegion) := by
  rw [← image_twistChart_ribbon_capMoveCurve_zero,
    injOn_prodMap_twistChart.image_inter ribbon_capMoveCurve_zero_subset capMoveRegion_subset]

/-- The moving part of the ribbon of the cap move lies in its region, at the times `0`
and `1`. -/
private theorem ribbonMap_capMoveCurve_mem {u : ℝ} (hu : u = 0 ∨ u = 1) {p : ℝ × ℝ}
    (hp : p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    ribbonMap (capMoveCurve u) (fun _ => 0) p ∈ capMoveRegion := by
  obtain ⟨⟨hτ1, hτ2⟩, hσ1, hσ2⟩ := hp
  have hg2 := two_le_capMoveDepth p.1
  have hg18 : capMoveDepth p.1 ≤ 18 := by
    rw [capMoveDepth]
    nlinarith
  have hs1 := one_le_smoothAbs (capMoveSide p.1)
  have hs2 : smoothAbs (capMoveSide p.1) ≤ capMoveDepth p.1 + 1 :=
    (smoothAbs_le (capMoveSide p.1)).trans (by linarith [abs_capMoveSide_le p.1])
  have h0 : (ribbonMap (capMoveCurve u) (fun _ => 0) p).1 0 =
      -(1 - u) * capMoveDepth p.1 - u * smoothAbs (capMoveSide p.1) := capMoveCurve_apply_zero u _
  have h2 : (ribbonMap (capMoveCurve u) (fun _ => 0) p).2 = 0 + p.2 / 4 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]
    rcases hu with rfl | rfl <;> linarith
  · rw [h0]
    rcases hu with rfl | rfl <;> linarith
  · rw [h2, abs_lt]
    constructor <;> linarith

/-- The ribbon of the cap move at the time `0` with its moving part replaced by that at the time
`1` is the ribbon at the time `1`. -/
private theorem ribbon_capMoveCurve_diff_union :
    ribbon (capMoveCurve 0) (fun _ => 0) \
        ribbonMap (capMoveCurve 0) (fun _ => 0) '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
      ribbonMap (capMoveCurve 1) (fun _ => 0) '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) =
    ribbon (capMoveCurve 1) (fun _ => 0) := by
  have hout : ∀ τ : ℝ, τ ∉ Icc (-1 : ℝ) 1 → capMoveCurve 1 τ = capMoveCurve 0 τ := by
    intro τ hτ
    refine capMoveCurve_eq_of_le_sq ?_ 1
    by_contra hcon
    exact hτ ⟨by nlinarith, by nlinarith⟩
  ext z
  constructor
  · rintro (⟨hz, hzM⟩ | ⟨p, hp, rfl⟩)
    · obtain ⟨τ, σ, hσ, rfl⟩ := exists_eq_ribbonMap hz
      have hτ : τ ∉ Icc (-1 : ℝ) 1 := fun hc => hzM ⟨(τ, σ), ⟨hc, hσ⟩, rfl⟩
      have e : ribbonMap (capMoveCurve 0) (fun _ => 0) (τ, σ) =
          ribbonMap (capMoveCurve 1) (fun _ => 0) (τ, σ) := by
        simp [ribbonMap, hout τ hτ]
      rw [e]
      exact ribbonMap_mem_ribbon _ _ τ hσ
    · exact ribbonMap_mem_ribbon _ _ p.1 hp.2
  · intro hz
    obtain ⟨τ, σ, hσ, rfl⟩ := exists_eq_ribbonMap hz
    by_cases hτ : τ ∈ Icc (-1 : ℝ) 1
    · exact Or.inr ⟨(τ, σ), ⟨hτ, hσ⟩, rfl⟩
    · have e : ribbonMap (capMoveCurve 1) (fun _ => 0) (τ, σ) =
          ribbonMap (capMoveCurve 0) (fun _ => 0) (τ, σ) := by
        simp [ribbonMap, hout τ hτ]
      rw [e]
      refine Or.inl ⟨ribbonMap_mem_ribbon _ _ τ hσ, ?_⟩
      rintro ⟨⟨τ', σ'⟩, ⟨hτ', -⟩, he⟩
      have h1 : capMoveCurve 0 τ' 1 = capMoveCurve 0 τ 1 :=
        congrArg (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => z.1 1) he
      rw [capMoveCurve_apply_one, capMoveCurve_apply_one] at h1
      exact hτ (strictMono_capMoveSide.injective h1 ▸ hτ')

/-- The standard cap with the moving part of the ribbon of the cap move replaced by its
position at the time `1` is the cap of the crossing. -/
theorem endCap_diff_union_image_capMove :
    endCap \ Prod.map twistChart id ''
          (ribbonMap (capMoveCurve 0) (fun _ => 0) '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪
        Prod.map twistChart id ''
          (ribbonMap (capMoveCurve 1) (fun _ => 0) '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) =
      crossCap := by
  have hsub : ribbonMap (capMoveCurve 0) (fun _ => 0) '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆
      ribbon (capMoveCurve 0) (fun _ => 0) := by
    rintro _ ⟨p, hp, rfl⟩
    exact ribbonMap_mem_ribbon _ _ p.1 hp.2
  rw [← image_twistChart_ribbon_capMoveCurve_zero, ← image_twistChart_ribbon_capMoveCurve_one,
    ← ribbon_capMoveCurve_diff_union, image_union,
    (injOn_prodMap_twistChart.mono ribbon_capMoveCurve_zero_subset).image_sdiff_subset hsub]

/-! ### The cap move in a chart at the boundary -/

/-- Reading a picture in a smaller box: if the set `A` is the picture `Pic` in the image of the
box `B` under `Q`, which is injective on `B`, then it is `Pic` in the image of every `C ⊆ B`. -/
private theorem inter_image_of_picture {M N : Type*} {Q : M → N} {B C Pic : Set M}
    (hQ : InjOn Q B) (hC : C ⊆ B) {A : Set N} (hA : A ∩ Q '' B = Q '' (Pic ∩ B)) :
    A ∩ Q '' C = Q '' (Pic ∩ C) := by
  ext y
  constructor
  · rintro ⟨hyA, c, hc, rfl⟩
    have hy : Q c ∈ Q '' (Pic ∩ B) := by
      rw [← hA]
      exact ⟨hyA, c, hC hc, rfl⟩
    obtain ⟨p, ⟨hpP, hpB⟩, hpc⟩ := hy
    exact ⟨c, ⟨hQ hpB (hC hc) hpc ▸ hpP, hc⟩, rfl⟩
  · rintro ⟨c, ⟨hcP, hc⟩, rfl⟩
    have hy : Q c ∈ A ∩ Q '' B := by
      rw [hA]
      exact ⟨c, ⟨hcP, hC hc⟩, rfl⟩
    exact ⟨hy.1, c, hc, rfl⟩

/-- Replacing a part of a picture in a chart: if the set `A` is the picture `Pic` in the image
of the box `B` under `Q`, which is injective on `B`, and replacing the part `C ⊆ B` of `Pic` by
`G ⊆ B` gives the picture `Pic'`, then replacing the image of `C` in `A` by the image of `G`
gives the set which is `A` outside the image of `B` and `Pic'` inside. -/
private theorem diff_union_image_of_picture {M N : Type*} {Q : M → N} {B C G Pic Pic' : Set M}
    (hQ : InjOn Q B) (hC : C ⊆ B) (hG : G ⊆ B) {A : Set N}
    (hA : A ∩ Q '' B = Q '' (Pic ∩ B)) (hpic : Pic \ C ∪ G = Pic') :
    A \ Q '' C ∪ Q '' G = A \ Q '' B ∪ Q '' (Pic' ∩ B) := by
  subst hpic
  ext y
  constructor
  · rintro (⟨hyA, hyC⟩ | ⟨g, hg, rfl⟩)
    · by_cases hyB : y ∈ Q '' B
      · have hy : y ∈ Q '' (Pic ∩ B) := by
          rw [← hA]
          exact ⟨hyA, hyB⟩
        obtain ⟨p, ⟨hpP, hpB⟩, rfl⟩ := hy
        exact Or.inr ⟨p, ⟨Or.inl ⟨hpP, fun hpC => hyC ⟨p, hpC, rfl⟩⟩, hpB⟩, rfl⟩
      · exact Or.inl ⟨hyA, hyB⟩
    · exact Or.inr ⟨g, ⟨Or.inr hg, hG hg⟩, rfl⟩
  · rintro (⟨hyA, hyB⟩ | ⟨p, ⟨⟨hpP, hpC⟩ | hg, hpB⟩, rfl⟩)
    · exact Or.inl ⟨hyA, fun hyC => hyB (image_mono hC hyC)⟩
    · have hy : Q p ∈ A ∩ Q '' B := by
        rw [hA]
        exact ⟨p, ⟨hpP, hpB⟩, rfl⟩
      refine Or.inl ⟨hy.1, ?_⟩
      rintro ⟨c, hc, hcp⟩
      exact hpC (hQ (hC hc) hpB hcp ▸ hc)
    · exact Or.inr ⟨p, hg, rfl⟩

private theorem image_twistBox {S : Type*} (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    twistBox ψ f '' X = Prod.map ψ f '' (Prod.map twistChart id '' X) :=
  (image_image (Prod.map ψ f) (Prod.map twistChart id) X).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}

/-- **The standard cap in the chart of the twist.**  A set which is the standard cap in the
half-ball of a chart `ψ × f` at the boundary is, in the image of the region of the cap move
under the chart of the twist, the ribbon of the cap move at the time `0`. -/
theorem IsOrientedHalfDisc.inter_image_twistBox (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) {A : Set (S × ℝ)}
    (hA : A ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f '' (endCap ∩ standardHalfBall)) :
    A ∩ twistBox ψ f '' capMoveRegion =
      twistBox ψ f '' (ribbon (capMoveCurve 0) (fun _ => 0) ∩ capMoveRegion) := by
  rw [image_twistBox, image_twistBox, ← endCap_inter_image_capMoveRegion]
  exact inter_image_of_picture (KRel.injOn_prodMap hψ hf) image_twistChart_capMoveRegion_subset hA

/-- **The cap move in a chart at the boundary.**  Let the set `A` be the standard cap in the
half-ball of a chart `ψ × f` at the boundary.  Replacing the moving part of the ribbon of the
cap move at the time `0` by its position at the time `1`, in the chart of the twist, gives the
set which is `A` outside the half-ball and the cap of the crossing inside. -/
theorem IsOrientedHalfDisc.diff_union_image_capMove (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) {A : Set (S × ℝ)}
    (hA : A ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f '' (endCap ∩ standardHalfBall)) :
    A \ twistBox ψ f ''
          (ribbonMap (capMoveCurve 0) (fun _ => 0) '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪
        twistBox ψ f ''
          (ribbonMap (capMoveCurve 1) (fun _ => 0) '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) =
      A \ Prod.map ψ f '' standardHalfBall ∪ Prod.map ψ f '' (crossCap ∩ standardHalfBall) := by
  have hM : ∀ u : ℝ, u = 0 ∨ u = 1 → Prod.map twistChart id ''
      (ribbonMap (capMoveCurve u) (fun _ => 0) '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ⊆
        standardHalfBall := by
    rintro u hu _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact image_twistChart_capMoveRegion_subset ⟨_, ribbonMap_capMoveCurve_mem hu hp, rfl⟩
  rw [image_twistBox, image_twistBox]
  exact diff_union_image_of_picture (KRel.injOn_prodMap hψ hf) (hM 0 (Or.inl rfl))
    (hM 1 (Or.inr rfl)) hA endCap_diff_union_image_capMove

end Skein
