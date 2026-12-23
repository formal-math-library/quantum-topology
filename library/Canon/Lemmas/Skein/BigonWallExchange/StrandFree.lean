/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.LevelCut
import Canon.Lemmas.Skein.BigonWallExchange.SweptFree

/-!
# The straightened strands of a collar lie in the free region

The two strands of the collar of a parametrisation with standard strands, in a picture at a
wall of the strip, are straightened by moving each of their points, at fixed level, towards the
segment orthogonal to the wall through the end of the strand (`Skein.Bigon.straightenPt`).  The
points of the two strands of the collar lie in the free region of the collar
(`Skein.Bigon.exchangeFree`), and so do, near the wall, all the points between a strand and its
straight leg.

## Main statements

* `Skein.Bigon.straightenPt_const_stripPt`: the straightening of a point given by its
  coordinates, with a constant weight.
* `Skein.Bigon.straightenPt_stripPt_mem_exchangeFree`: the straightened point of the collar of a
  line of the chart lies in the free region.
* `Skein.KRel.IsStrandParam.exists_depth_forall_mem_exchangeFree`: the points of the two strands
  of the collar, moved towards their legs, lie in the free region.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ}

/-- The straightening, with the constant weight `v`, of the point with the coordinates
`(x, Y, H)`: the second coordinate and the height are blended with those of the line. -/
theorem straightenPt_const_stripPt {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (v y h Y H : ℝ) :
    straightenPt (fun _ => v) y h (stripPt x Y H) =
      stripPt x ((1 - v) * Y + v * y) ((1 - v) * H + v * h) := by
  simp [straightenPt, stripPt, projIcc_of_mem zero_le_one hx]

/-- **The straightened point of the collar of a line of the chart lies in the free region.**
Let `[y₀, y₁] × [h₀, h₁]` be a rectangle of the picture `(ψ, f)` at the wall `r`, and `ρ` a depth
up to which the swept points lie in the free region (`exists_depth_forall_swept_mem` with
`β = 231/100`).  Consider the squeeze of the point of depth `d ≤ 231/100` of the line `x₁ = b`,
`b = ±1`, of the chart, at the height `f g`, slid towards the wall by `collarShift τ`, where the
depth vanishes for `τ ≤ 1/8` and is at most `ρ` for `τ ≤ 1/4`.  Moved at its level by the
fraction `v ∈ [0, 1]` towards the end of the line on the wall, at the height `f ge` (the height
of the point of depth `0`), it lies in the free region; if `v ≠ 0`, as long as `τ ≤ 1/4` or
`d ≤ ρ`. -/
theorem straightenPt_stripPt_mem_exchangeFree (hψ : IsOrientedHalfDisc orientation ψ)
    (hf : IsHeightChange f) (r : Bool) (hwall : ((ψ 0).1 : ℝ) = wallX r) {y₀ y₁ h₀ h₁ : ℝ}
    (hK : IsPictureRect ψ f y₀ y₁ h₀ h₁) {ρ : ℝ}
    (hswept : ∀ b ∈ Icc (-1 : ℝ) 1, ∀ d ∈ Icc (0 : ℝ) ρ, ∀ cs ∈ Icc (0 : ℝ) (3 / 4),
      ∀ v ∈ Icc (0 : ℝ) 1, ∀ hh ∈ Icc (f 0) (f 1),
        (stripPt ((((ψ (halfPlanePt d b)).1 : ℝ) - (1 - 2 * wallX r) * cs + 1) / 3)
            ((ψ (halfPlanePt d b)).2 + v * ((ψ (halfPlanePt 0 b)).2 - (ψ (halfPlanePt d b)).2))
            hh ∈ collarWallBox r (Icc y₀ y₁ ×ˢ Icc h₀ h₁) ∧
          cond r (2 / 3 < (((ψ (halfPlanePt d b)).1 : ℝ) - (1 - 2 * wallX r) * cs + 1) / 3)
            ((((ψ (halfPlanePt d b)).1 : ℝ) - (1 - 2 * wallX r) * cs + 1) / 3 < 1 / 3)) ∨
        ∃ p ∈ Prod.map ψ f '' (standardHalfBall ∩ {q | q.1.1 0 ≤ 231 / 100}),
          stripPt ((((ψ (halfPlanePt d b)).1 : ℝ) - (1 - 2 * wallX r) * cs + 1) / 3)
            ((ψ (halfPlanePt d b)).2 + v * ((ψ (halfPlanePt 0 b)).2 - (ψ (halfPlanePt d b)).2))
            hh = collarPt p)
    {b : ℝ} (hb : b = 1 ∨ b = -1) {τ d : ℝ} (hτ0 : 0 < τ) (hd0 : 0 ≤ d) (hd : d ≤ 231 / 100)
    (hτd : τ ≤ 1 / 8 → d = 0) (hτρ : τ ≤ 1 / 4 → d ≤ ρ) {g ge : ℝ} (hg : g ∈ Icc (0 : ℝ) 1)
    (hge : ge ∈ Icc (0 : ℝ) 1) (hgd : d = 0 → g = ge) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    (hvρ : v ≠ 0 → τ ≤ 1 / 4 ∨ d ≤ ρ) :
    straightenPt (fun _ => v) (ψ (halfPlanePt 0 b)).2 (f ge)
        (stripPt ((((ψ (halfPlanePt d b)).1 : ℝ) -
            (1 - 2 * ((ψ (halfPlanePt 0 b)).1 : ℝ)) * collarShift τ + 1) / 3)
          (ψ (halfPlanePt d b)).2 (f g)) ∈
      exchangeFree r ψ f (Icc y₀ y₁ ×ˢ Icc h₀ h₁) := by
  have hfm : Monotone f := (strictMono_of_deriv_pos hf.2).monotone
  have hbI : b ∈ Icc (-1 : ℝ) 1 := by
    rcases hb with rfl | rfl <;> constructor <;> norm_num
  have hb3 : |b| ≤ 3 := by
    rcases hb with rfl | rfl <;> norm_num
  have hw : ((ψ (halfPlanePt 0 b)).1 : ℝ) = wallX r := (fst_halfPlanePt_eq hψ b).trans hwall
  have hpx : ((ψ (halfPlanePt d b)).1 : ℝ) ∈ Icc (0 : ℝ) 1 := (ψ (halfPlanePt d b)).1.2
  have hcs : collarShift τ ∈ Icc (0 : ℝ) 1 := collarShift_mem hτ0.le
  have hfg : f g ∈ Icc (f 0) (f 1) := ⟨hfm hg.1, hfm hg.2⟩
  have hfge : f ge ∈ Icc (f 0) (f 1) := ⟨hfm hge.1, hfm hge.2⟩
  -- the level of the point is a level of the strip
  have hL : (((ψ (halfPlanePt d b)).1 : ℝ) - (1 - 2 * wallX r) * collarShift τ + 1) / 3 ∈
      Icc (0 : ℝ) 1 := by
    cases r
    · have hω : wallX false = 0 := rfl
      rw [hω]
      constructor <;> linarith [hpx.1, hpx.2, hcs.1, hcs.2]
    · have hω : wallX true = 1 := rfl
      rw [hω]
      constructor <;> linarith [hpx.1, hpx.2, hcs.1, hcs.2]
  rw [hw, straightenPt_const_stripPt hL]
  -- the blended height is a height of the picture
  have hhh : (1 - v) * f g + v * f ge ∈ Icc (f 0) (f 1) := by
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 hv.2) (sub_nonneg.2 hfg.1),
        mul_nonneg hv.1 (sub_nonneg.2 hfge.1)]
    · nlinarith [mul_nonneg (sub_nonneg.2 hv.2) (sub_nonneg.2 hfg.2),
        mul_nonneg hv.1 (sub_nonneg.2 hfge.2)]
  rcases le_or_gt τ (1 / 8) with h8 | h8
  · -- the leg: a point of the box at the wall
    have hd0' : d = 0 := hτd h8
    have hgg : g = ge := hgd hd0'
    have hsh : collarShift τ = 1 - 4 * τ := collarShift_of_le h8
    subst hd0' hgg
    have e1 : (1 - v) * (ψ (halfPlanePt 0 b)).2 + v * (ψ (halfPlanePt 0 b)).2 =
        (ψ (halfPlanePt 0 b)).2 := by ring
    have e2 : (1 - v) * f g + v * f g = f g := by ring
    rw [e1, e2]
    rw [hw] at hL ⊢
    have hlev : (((stripPt ((wallX r - (1 - 2 * wallX r) * collarShift τ + 1) / 3)
        (ψ (halfPlanePt 0 b)).2 (f g)).1.1 : ℝ)) =
        (wallX r - (1 - 2 * wallX r) * collarShift τ + 1) / 3 :=
      congrArg Prod.fst (coords_stripPt hL (ψ (halfPlanePt 0 b)).2 (f g))
    refine Or.inr ⟨?_, ?_, ?_⟩
    · rw [hlev, hsh]
      cases r
      · have hω : wallX false = 0 := rfl
        rw [hω]
        exact ⟨by linarith, by linarith⟩
      · have hω : wallX true = 1 := rfl
        rw [hω]
        exact ⟨by linarith, by linarith⟩
    · change (ψ (halfPlanePt 0 b)).2 ∈ Icc y₀ y₁
      rcases hb with rfl | rfl
      · exact ⟨(hK.lt_snd.trans_le (min_le_left _ _)).le,
          ((le_max_left _ _).trans_lt hK.snd_lt).le⟩
      · exact ⟨(hK.lt_snd.trans_le (min_le_right _ _)).le,
          ((le_max_right _ _).trans_lt hK.snd_lt).le⟩
    · change f g ∈ Icc h₀ h₁
      exact ⟨(hK.lt_height.trans_le hfg.1).le, (hfg.2.trans_lt hK.height_lt).le⟩
  · by_cases hcase : τ ≤ 1 / 4 ∨ d ≤ ρ
    · -- near the wall: a swept point
      have hdρ : d ≤ ρ := hcase.elim hτρ id
      have hsw := hswept b hbI d ⟨hd0, hdρ⟩ (collarShift τ)
        ⟨hcs.1, (collarShift_lt_half h8).le.trans (by norm_num)⟩ v hv _ hhh
      have e1 : (1 - v) * (ψ (halfPlanePt d b)).2 + v * (ψ (halfPlanePt 0 b)).2 =
          (ψ (halfPlanePt d b)).2 + v * ((ψ (halfPlanePt 0 b)).2 - (ψ (halfPlanePt d b)).2) := by
        ring
      rw [e1]
      rcases hsw with ⟨hbox, -⟩ | ⟨p, hp, hpe⟩
      · exact Or.inr hbox
      · exact Or.inl ⟨p, hp, hpe.symm⟩
    · -- deeper: the squeeze of a point of the line
      have hv0 : v = 0 := by
        by_contra hne
        exact hcase (hvρ hne)
      have hτ4 : 1 / 4 ≤ τ := by
        by_contra hlt
        exact hcase (Or.inl (not_le.1 hlt).le)
      subst hv0
      rw [collarShift_of_ge hτ4]
      have hz : ((halfPlanePt d b, g) : EuclideanHalfSpace 2 × ℝ) ∈
          standardHalfBall ∩ {q | q.1.1 0 ≤ 231 / 100} := by
        refine ⟨⟨halfPlanePt_mem_standardHalfDisc (by linarith) hb3,
          ⟨by linarith [hg.1], by linarith [hg.2]⟩⟩, ?_⟩
        change (halfPlanePt d b).val 0 ≤ 231 / 100
        rw [halfPlanePt_val_zero, max_eq_left hd0]
        exact hd
      refine Or.inl ⟨Prod.map ψ f (halfPlanePt d b, g), ⟨_, hz, rfl⟩, ?_⟩
      rw [← stripPt_coords (Prod.map ψ f (halfPlanePt d b, g)), collarPt_stripPt (coords_fst_mem _)]
      change stripPt ((((ψ (halfPlanePt d b)).1 : ℝ) + 1) / 3) (ψ (halfPlanePt d b)).2 (f g) = _
      congr 1 <;> ring

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {ju jl : Fin m} {eu el : Bool}

/-- **The straightened strands of the collar lie in the free region.**  The points of the two
strands of the collar of the first germ lie in the free region, and so do the points between
them and the straight legs, near the wall.  Let `(c, a)` be a strand parametrisation of speeds
`20` in the picture `(ψ, f)` at the wall `r` and `[y₀, y₁] × [h₀, h₁]` a rectangle of the
picture.  There are a depth `ρ` and a width `δ₁` such that for every width `δ ≤ δ₁`, each strand
(`bb = true` the upper one) and every distance `τ > 0` of `strandZone δ` from its end, the core
point of the collar of the strand, moved at its level by the fraction `v ∈ [0, 1]` towards the
leg of the strand, lies in the free region; if `v ≠ 0`, only when the point is in the leg or
the junction (`τ ≤ 1/4`) or of a depth `≤ ρ`. -/
theorem _root_.Skein.KRel.IsStrandParam.exists_depth_forall_mem_exchangeFree
    (hs : IsStrandParam orientation ψ f c a ju jl eu el 20 20) (r : Bool)
    (hwall : ((ψ 0).1 : ℝ) = wallX r) {y₀ y₁ h₀ h₁ : ℝ} (hK : IsPictureRect ψ f y₀ y₁ h₀ h₁) :
    ∃ ρ δ₁ : ℝ, 0 < ρ ∧ 0 < δ₁ ∧ δ₁ ≤ 1 ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₁, ∀ bb : Bool,
      ∀ τ ∈ strandZone δ, 0 < τ → ∀ v ∈ Icc (0 : ℝ) 1,
        (v ≠ 0 → τ ≤ 1 / 4 ∨ 20 * collarParam δ 1 τ ≤ ρ) →
        straightenPt (fun _ => v) (pictureEnd ψ f bb).1 (pictureEnd ψ f bb).2
            (collarArc δ 1 (clampArc a (cond bb ju jl)) (fromEnd (cond bb eu el) τ, 0)) ∈
          exchangeFree r ψ f (Icc y₀ y₁ ×ˢ Icc h₀ h₁) := by
  have hψ := hs.chart
  have hf := hs.height
  obtain ⟨ρ', hρ', hswept⟩ := exists_depth_forall_swept_mem hψ hf r hwall hK.lt_snd hK.snd_lt
    hK.lt_height hK.height_lt hK.mem_image (β := 231 / 100) (by norm_num)
  have hρ : 0 < min ρ' 1 := lt_min hρ' one_pos
  refine ⟨min ρ' 1, min (min ρ' 1 / 20) (1 / 2), hρ, lt_min (by positivity) (by norm_num),
    (min_le_right _ _).trans (by norm_num), fun δ hδ bb τ hτz hτ0 v hv hvρ => ?_⟩
  have hδI : δ ∈ Icc (0 : ℝ) 1 :=
    ⟨hδ.1.le, hδ.2.trans ((min_le_right _ _).trans (by norm_num))⟩
  have hτ : τ ∈ Icc (0 : ℝ) (3 / 4) := hτz.1
  have hκ0 : 0 ≤ collarParam δ 1 τ := (collarParam_mem hδI 1 ⟨hτ.1, by linarith [hτ.2]⟩).1
  have hδρ : 20 * δ ≤ min ρ' 1 := by
    have := hδ.2.trans (min_le_left _ _)
    linarith
  -- the depth of the point of the strand
  have hquarter : τ ≤ 1 / 4 → 20 * collarParam δ 1 τ ≤ min ρ' 1 := by
    intro hq
    rw [collarParam_time_one_of_le_quarter δ hq]
    have h1 : δ * collarStep τ ≤ δ := mul_le_of_le_one_right hδ.1.le (collarStep_mem τ).2
    linarith
  have hκ231 : 20 * collarParam δ 1 τ ≤ 231 / 100 := by
    rcases hτz.2 with hq | hq
    · exact (hquarter hq).trans ((min_le_right _ _).trans (by norm_num))
    · exact hq
  have heighth : τ ≤ 1 / 8 → 20 * collarParam δ 1 τ = 0 := by
    intro h8
    rw [collarParam_time_one_of_le δ h8, mul_zero]
  have hswept' : ∀ b ∈ Icc (-1 : ℝ) 1, ∀ d ∈ Icc (0 : ℝ) (min ρ' 1), ∀ cs ∈ Icc (0 : ℝ) (3 / 4),
      ∀ v ∈ Icc (0 : ℝ) 1, ∀ hh ∈ Icc (f 0) (f 1),
        (stripPt ((((ψ (halfPlanePt d b)).1 : ℝ) - (1 - 2 * wallX r) * cs + 1) / 3)
            ((ψ (halfPlanePt d b)).2 + v * ((ψ (halfPlanePt 0 b)).2 - (ψ (halfPlanePt d b)).2))
            hh ∈ collarWallBox r (Icc y₀ y₁ ×ˢ Icc h₀ h₁) ∧
          cond r (2 / 3 < (((ψ (halfPlanePt d b)).1 : ℝ) - (1 - 2 * wallX r) * cs + 1) / 3)
            ((((ψ (halfPlanePt d b)).1 : ℝ) - (1 - 2 * wallX r) * cs + 1) / 3 < 1 / 3)) ∨
        ∃ p ∈ Prod.map ψ f '' (standardHalfBall ∩ {q | q.1.1 0 ≤ 231 / 100}),
          stripPt ((((ψ (halfPlanePt d b)).1 : ℝ) - (1 - 2 * wallX r) * cs + 1) / 3)
            ((ψ (halfPlanePt d b)).2 + v * ((ψ (halfPlanePt 0 b)).2 - (ψ (halfPlanePt d b)).2))
            hh = collarPt p :=
    fun b hb d hd => hswept b hb d ⟨hd.1, hd.2.trans (min_le_left _ _)⟩
  cases bb
  · -- the lower strand
    have key := straightenPt_stripPt_mem_exchangeFree hψ hf r hwall hK hswept'
      (b := 1) (Or.inl rfl) hτ0 (mul_nonneg (by norm_num) hκ0) hκ231 heighth hquarter
      (g := 0 / 4) (ge := 0) ⟨by norm_num, by norm_num⟩ ⟨le_rfl, zero_le_one⟩
      (fun _ => by norm_num) hv hvρ
    have e := hs.collarArc_lower hδI hτ (hκ231.trans (by norm_num))
      (by norm_num : |(0 : ℝ)| ≤ 1 / 2)
    change straightenPt (fun _ => v) (ψ (halfPlanePt 0 1)).2 (f 0)
      (collarArc δ 1 (clampArc a jl) (fromEnd el τ, 0)) ∈ _
    rw [e]
    exact key
  · -- the upper strand
    have h0 := Real.smoothTransition.nonneg (1 - 20 * collarParam δ 1 τ)
    have h1 := Real.smoothTransition.le_one (1 - 20 * collarParam δ 1 τ)
    have key := straightenPt_stripPt_mem_exchangeFree hψ hf r hwall hK hswept'
      (b := -1) (Or.inr rfl) hτ0 (mul_nonneg (by norm_num) hκ0) hκ231 heighth hquarter
      (g := Real.smoothTransition (1 - 20 * collarParam δ 1 τ) + 0 / 4) (ge := 1)
      ⟨by linarith, by linarith⟩ ⟨zero_le_one, le_rfl⟩
      (fun h => by
        rw [h, sub_zero, Real.smoothTransition.one_of_one_le le_rfl]
        norm_num) hv hvρ
    have e := hs.collarArc_upper hδI hτ (hκ231.trans (by norm_num))
      (by norm_num : |(0 : ℝ)| ≤ 1 / 2)
    change straightenPt (fun _ => v) (ψ (halfPlanePt 0 (-1))).2 (f 1)
      (collarArc δ 1 (clampArc a ju) (fromEnd eu τ, 0)) ∈ _
    rw [e]
    exact key

end Skein.Bigon
