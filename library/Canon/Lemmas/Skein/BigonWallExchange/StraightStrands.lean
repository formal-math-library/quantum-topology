/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonRules.CollarAgree
import Canon.Lemmas.Skein.BigonWallExchange.StraightenStrands
import Canon.Lemmas.Skein.BigonWallExchange.StrandFree
import Canon.Lemmas.Skein.BigonWallExchange.StrandLevel

/-!
# The straightened strands of the first germ of an exchange, band by band

The collar of the first germ of an exchange of states at a wall of the strip has two strands
which leave the wall along the two lines of the chart of the picture.  After they are made
straight near the wall (`Skein.KRel.IsStrandParam.exists_straighten`), every band of the two
strands, up to the depth `231/100` of the chart, is a straight band over the end of its strand
at a level of the wall side, or a straightened squeezed strand band; and every band of these
two kinds occurs.  This is the list against which the legs of the third germ are matched.

## Main results

* `Skein.KRel.IsStrandParam.collarArc_strand`: the two strands of the collar, in coordinates.
* `Skein.Bigon.exists_collarLevel_eq`, `Skein.Bigon.exists_chartLevel_eq`: the levels taken
  along the leg and the junction of a strand, and along a line of the chart.
* `Skein.KRel.IsStrandParam.exists_straightStrands`: the straightened strands and the list of
  their bands.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {ju jl : Fin m} {eu el : Bool} {R : Type*} [CommRing R]


/-- The squeeze of a point of a strand of the picture, in coordinates. -/
theorem collarPt_pictureStrand (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (f : ℝ → ℝ)
    (bb : Bool) (d s : ℝ) :
    collarPt (pictureStrand ψ f bb (d, s)) =
      stripPt ((((ψ (halfPlanePt d (cond bb (-1) 1))).1 : ℝ) + 1) / 3)
        (ψ (halfPlanePt d (cond bb (-1) 1))).2 (pictureStrand ψ f bb (d, s)).2 := by
  have h : pictureStrand ψ f bb (d, s) =
      stripPt ((ψ (halfPlanePt d (cond bb (-1) 1))).1 : ℝ)
        (ψ (halfPlanePt d (cond bb (-1) 1))).2 (pictureStrand ψ f bb (d, s)).2 := by
    cases bb <;>
      simp [pictureStrand, upperStrand_apply, lowerStrand_apply, stripPt]
  rw [h, collarPt_stripPt (ψ (halfPlanePt d (cond bb (-1) 1))).1.2]
  rw [← h]

/-- **The two strands of the collar, in coordinates.**  At the distance `τ ≤ 3/4` from its
end, as long as the depth `20 · collarParam δ 1 τ` is at most `5/2`, the collar of the upper
(`bb = true`) or lower strand of a strand parametrisation of speeds `20` is the point of the
strand of the picture at this depth, slid towards the wall by `collarShift τ` and squeezed. -/
theorem _root_.Skein.KRel.IsStrandParam.collarArc_strand
    (hs : IsStrandParam orientation ψ f c a ju jl eu el 20 20) {δ : ℝ}
    (hδ : δ ∈ Icc (0 : ℝ) 1) (bb : Bool) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (3 / 4))
    (hκ : 20 * collarParam δ 1 τ ≤ 5 / 2) {s : ℝ} (hs' : |s| ≤ 1 / 2) :
    collarArc δ 1 (clampArc a (cond bb ju jl)) (fromEnd (cond bb eu el) τ, s) =
      stripPt ((((ψ (halfPlanePt (20 * collarParam δ 1 τ) (cond bb (-1) 1))).1 : ℝ) -
          (1 - 2 * ((ψ 0).1 : ℝ)) * collarShift τ + 1) / 3)
        (ψ (halfPlanePt (20 * collarParam δ 1 τ) (cond bb (-1) 1))).2
        (pictureStrand ψ f bb (20 * collarParam δ 1 τ, s)).2 := by
  cases bb
  · simp only [cond_false]
    rw [hs.collarArc_lower hδ hτ hκ hs', fst_halfPlanePt_eq hs.chart]
    rfl
  · simp only [cond_true]
    rw [hs.collarArc_upper hδ hτ hκ hs', fst_halfPlanePt_eq hs.chart]
    rfl

/-- The level of the collar of a line of the chart takes, on the leg and the junction, every
value between the wall and the squeezed level of the end of the junction. -/
theorem exists_collarLevel_eq (hψ : IsOrientedHalfDisc orientation ψ) (δ b : ℝ) {v : ℝ}
    (hv : v ∈ uIcc ((ψ 0).1 : ℝ)
      ((((ψ (halfPlanePt (20 * collarParam δ 1 (1 / 4)) b)).1 : ℝ) + 1) / 3)) :
    ∃ τ ∈ Icc (0 : ℝ) (1 / 4),
      (((ψ (halfPlanePt (20 * collarParam δ 1 τ) b)).1 : ℝ) -
        (1 - 2 * ((ψ 0).1 : ℝ)) * collarShift τ + 1) / 3 = v := by
  set L : ℝ → ℝ := fun τ => (((ψ (halfPlanePt (20 * collarParam δ 1 τ) b)).1 : ℝ) -
    (1 - 2 * ((ψ 0).1 : ℝ)) * collarShift τ + 1) / 3 with hL
  have hc : Continuous L := by
    have h1 : Continuous fun τ : ℝ => halfPlanePt (20 * collarParam δ 1 τ) b :=
      continuous_halfPlanePt.comp
        ((continuous_const.mul (continuous_iff_continuousAt.2 fun t =>
          (hasDerivAt_collarParam δ 1 t).continuousAt)).prodMk continuous_const)
    have h2 : Continuous fun τ : ℝ => ((ψ (halfPlanePt (20 * collarParam δ 1 τ) b)).1 : ℝ) :=
      continuous_subtype_val.comp (continuous_fst.comp (hψ.1.continuous.comp h1))
    exact ((h2.sub (continuous_const.mul contDiff_collarShift.continuous)).add
      continuous_const).div_const 3
  have h0 : L 0 = ((ψ 0).1 : ℝ) := by
    simp only [hL, collarParam_zero, mul_zero, fst_halfPlanePt_eq hψ,
      collarShift_of_le (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    ring
  have h4 : L (1 / 4) = (((ψ (halfPlanePt (20 * collarParam δ 1 (1 / 4)) b)).1 : ℝ) + 1) / 3 := by
    simp only [hL, collarShift_of_ge (le_refl (1 / 4 : ℝ))]
    ring
  rw [← h0, ← h4] at hv
  have := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1 / 4) (f := L) hc.continuousOn hv
  rwa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at this

/-- The level of a line of the chart takes every value between the wall and its value at a
depth, up to this depth. -/
theorem exists_chartLevel_eq (hψ : IsOrientedHalfDisc orientation ψ) (b : ℝ) {d₁ : ℝ}
    (hd₁ : 0 ≤ d₁) {v : ℝ}
    (hv : v ∈ uIcc ((ψ 0).1 : ℝ) ((ψ (halfPlanePt d₁ b)).1 : ℝ)) :
    ∃ d ∈ Icc (0 : ℝ) d₁, ((ψ (halfPlanePt d b)).1 : ℝ) = v := by
  have hc : Continuous fun d : ℝ => ((ψ (halfPlanePt d b)).1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp (hψ.1.continuous.comp
      (continuous_halfPlanePt.comp (continuous_id.prodMk continuous_const))))
  rw [← fst_halfPlanePt_eq hψ b] at hv
  have := intermediate_value_uIcc (a := (0 : ℝ)) (b := d₁) hc.continuousOn hv
  rwa [uIcc_of_le hd₁] at this


/-- **The straightened strands of the first germ of an exchange.**  Let `(c, a)` be a strand
parametrisation, of speeds `20`, in the picture `(ψ, f)` at the wall `r`, `[y₀, y₁] × [h₀, h₁]`
a rectangle of the picture and `lam₀` a level before the squeezed wall.  For every small
width `δ` which is a collar width and for which the free region meets the cores of the collar
only along the two strands, there are a level cut `θ` beyond `lam₀` and arcs `A'` such that
`(C₁, A')` is a germ with the values of the collar, straight near the walls, equal to the
collar off the parts of the two strands at the distances `τ ≥ 1/8` of `strandZone δ` from their
ends, and a width `σ > 0` such that, the bands read for `|s| ≤ σ`:

* every band of a strand of `A'`, at a distance `τ` of `strandZone δ` from its end, is a
  straight band at a level of the wall side or a straightened squeezed strand band of a depth
  of `[0, 231/100]`;
* every straight band of a level of the wall side, the wall excepted, and every straightened
  squeezed strand band of a depth of `[0, 231/100]` is a band of the strand of `A'`;
* the points of the two strands, of `A'` and of the collar, lie in the free region.

The leg and the junction of a strand (`τ ≤ 1/4`) are straight, at the levels from the wall to
the squeezed level of the end of the junction, each of which is taken
(`exists_collarLevel_eq`); the levels below the squeezed wall are the levels of the squeezed
line at small depths (`exists_chartLevel_eq`, `exists_depth_forall_chartLevel_le`), where the
cut is `1`; beyond the junction the strand is the straightened squeezed strand at the depth
`20 · collarParam δ 1 τ`, and every depth from that of the junction on is taken
(`image_collarParam_one_Icc`).  The cut is chosen beyond the levels of the depths from which
the points moved towards the legs could leave the free region
(`IsStrandParam.exists_depth_forall_mem_exchangeFree`, `exists_depth_forall_level_lt`). -/
theorem _root_.Skein.KRel.IsStrandParam.exists_straightStrands
    (hs : IsStrandParam orientation ψ f c a ju jl eu el 20 20) (r : Bool)
    (hwall : ((ψ 0).1 : ℝ) = wallX r) {y₀ y₁ h₀ h₁ : ℝ} (hK : IsPictureRect ψ f y₀ y₁ h₀ h₁)
    (w : Rˣ) (b : Bool) {lam₀ : ℝ} (hlam₀ : cond r (lam₀ < 2 / 3) (1 / 3 < lam₀)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀, IsCollarWidth c (clampArc a) δ →
      (∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
        core (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (clampArc a j)) k s ∈
          exchangeFree r ψ f (Icc y₀ y₁ ×ˢ Icc h₀ h₁) →
        (k = Sum.inr ju ∧ ∃ τ ∈ Icc (0 : ℝ) (3 / 4), s = fromEnd eu τ ∧
          (τ ≤ 1 / 4 ∨ 20 * collarParam δ 1 τ ≤ 231 / 100)) ∨
        (k = Sum.inr jl ∧ ∃ τ ∈ Icc (0 : ℝ) (3 / 4), s = fromEnd el τ ∧
          (τ ≤ 1 / 4 ∨ 20 * collarParam δ 1 τ ≤ 231 / 100))) →
      ∃ (A' : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (θ : ℝ → ℝ) (lamb lams σ : ℝ),
        IsLevelCut r θ lamb lams ∧ cond r (lam₀ < lamb) (lamb < lam₀) ∧ 0 < σ ∧
        IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
          (fun i => collarClosed 1 (c i)) A' ∧
        (∀ (s t : List ℤˣ) (x : R),
          IsGermValue w b (fun i => collarClosed 1 (c i))
            (fun j => collarArc δ 1 (clampArc a j)) s t x →
          IsGermValue w b (fun i => collarClosed 1 (c i)) A' s t x) ∧
        IsStraightEnded (fun i => collarClosed 1 (c i)) A' ∧
        (∀ (j : Fin m), ∀ t ∈ Icc (0 : ℝ) 1,
          (∀ bb : Bool, ∀ τ ∈ strandZone δ, 1 / 8 ≤ τ →
            ¬(j = cond bb ju jl ∧ t = fromEnd (cond bb eu el) τ)) →
          ∀ s, A' j (t, s) = collarArc δ 1 (clampArc a j) (t, s)) ∧
        (∀ bb : Bool, ∀ τ ∈ strandZone δ,
          (∃ v : ℝ, cond r (2 / 3 ≤ v ∧ v ≤ 1) (0 ≤ v ∧ v ≤ 1 / 3) ∧
            ∀ s, |s| ≤ σ → A' (cond bb ju jl) (fromEnd (cond bb eu el) τ, s) =
              stripPt v (pictureEnd ψ f bb).1 (pictureEndHeight f bb s)) ∨
          ∃ d ∈ Icc (0 : ℝ) (231 / 100), ∀ s, |s| ≤ σ →
            A' (cond bb ju jl) (fromEnd (cond bb eu el) τ, s) = straightStrand θ ψ f bb (d, s)) ∧
        (∀ bb : Bool, ∀ v : ℝ, cond r (2 / 3 ≤ v ∧ v < 1) (0 < v ∧ v ≤ 1 / 3) →
          ∃ τ ∈ strandZone δ, ∀ s, |s| ≤ σ →
            A' (cond bb ju jl) (fromEnd (cond bb eu el) τ, s) =
              stripPt v (pictureEnd ψ f bb).1 (pictureEndHeight f bb s)) ∧
        (∀ bb : Bool, ∀ d ∈ Icc (0 : ℝ) (231 / 100), ∃ τ ∈ strandZone δ, ∀ s, |s| ≤ σ →
          A' (cond bb ju jl) (fromEnd (cond bb eu el) τ, s) = straightStrand θ ψ f bb (d, s)) ∧
        ∀ bb : Bool, ∀ τ ∈ strandZone δ, 0 < τ →
          A' (cond bb ju jl) (fromEnd (cond bb eu el) τ, 0) ∈
              exchangeFree r ψ f (Icc y₀ y₁ ×ˢ Icc h₀ h₁) ∧
            collarArc δ 1 (clampArc a (cond bb ju jl)) (fromEnd (cond bb eu el) τ, 0) ∈
              exchangeFree r ψ f (Icc y₀ y₁ ×ˢ Icc h₀ h₁) := by
  have hψ := hs.chart
  have hb1 : ∀ bb : Bool, |(cond bb (-1) 1 : ℝ)| ≤ 1 := fun bb => by cases bb <;> norm_num
  have hbI : ∀ bb : Bool, (cond bb (-1) 1 : ℝ) ∈ Icc (-1 : ℝ) 1 := fun bb => by
    cases bb <;> norm_num
  -- the depth up to which the swept points are free, and the depth of monotone levels
  obtain ⟨ρf, δf, hρf, hδf, hδf1, hfree⟩ := hs.exists_depth_forall_mem_exchangeFree r hwall hK
  obtain ⟨ρ₀, hρ₀, hρ₀', hmono⟩ := exists_depth_forall_chartLevel_le hψ
  set ρ : ℝ := min ρf 1 with hρdef
  have hρ : 0 < ρ := lt_min hρf one_pos
  -- the levels of the depths from `ρ` on keep a distance from the wall
  have hgap : ∀ bb : Bool, ∃ g : ℝ, 0 < g ∧ ∀ d ∈ Icc ρ (5 / 2),
      g < |((ψ (halfPlanePt d (cond bb (-1) 1))).1 : ℝ) - ((ψ 0).1 : ℝ)| := by
    intro bb
    obtain ⟨ρ₂, hρ₂, hρ₂', h2⟩ := exists_depth_forall_level_lt hψ (hb1 bb) hρ
    obtain ⟨ρ₃, hρ₃, -, h3⟩ := exists_depth_forall_level_lt hψ (hb1 bb) hρ₂
    have hρ1 : ρ ≤ 1 := min_le_right _ _
    refine ⟨_, lt_of_le_of_lt (abs_nonneg _)
      (h3 0 ⟨le_rfl, hρ₃.le⟩ ρ₂ ⟨le_rfl, by linarith⟩), fun d hd => h2 ρ₂ ⟨hρ₂.le, le_rfl⟩ d hd⟩
  obtain ⟨gt, hgt, hgt'⟩ := hgap true
  obtain ⟨gf, hgf, hgf'⟩ := hgap false
  set g : ℝ := min gt gf with hgdef
  have hg : 0 < g := lt_min hgt hgf
  have hgd : ∀ bb : Bool, ∀ d ∈ Icc ρ (5 / 2),
      g < |((ψ (halfPlanePt d (cond bb (-1) 1))).1 : ℝ) - ((ψ 0).1 : ℝ)| := by
    intro bb d hd
    cases bb
    · exact lt_of_le_of_lt (min_le_right _ _) (hgf' d hd)
    · exact lt_of_le_of_lt (min_le_left _ _) (hgt' d hd)
  -- the level of the straightening
  have hlam₀' : cond r (cond r (max lam₀ (2 / 3 - g / 3)) (min lam₀ (1 / 3 + g / 3)) < 2 / 3)
      (1 / 3 < cond r (max lam₀ (2 / 3 - g / 3)) (min lam₀ (1 / 3 + g / 3))) := by
    cases r
    · simp only [cond_false] at hlam₀ ⊢
      exact lt_min hlam₀ (by linarith)
    · simp only [cond_true] at hlam₀ ⊢
      exact max_lt hlam₀ (by linarith)
  obtain ⟨θ, lamb, lams, δN, hlev, hθs, hθ01, hθ0, hθ1, hδN, hδN1, hN⟩ :=
    hs.exists_straighten rfl rfl r hwall hK.lt_snd hK.snd_lt hK.lt_height hK.height_lt
      hK.mem_image w b hlam₀'
  refine ⟨min (min δN δf) (min (ρ₀ / 20) (min (ρ / 20) (1 / 10))), by positivity,
    (min_le_left _ _).trans ((min_le_left _ _).trans hδN1), fun δ hδ hwidth hF1 => ?_⟩
  have hδN' : δ ≤ δN := hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδf' : δ ≤ δf := hδ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδρ₀ : 20 * δ ≤ ρ₀ := by
    have := hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hδρ : 20 * δ ≤ ρ := by
    have := hδ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hδ8 : δ ≤ 1 / 10 :=
    hδ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδI : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le, by linarith⟩
  have hδO : δ ∈ Ioc (0 : ℝ) 1 := ⟨hδ.1, by linarith⟩
  obtain ⟨hJ, hJ', -, A', σ, hσ, hσ', hgerm, hval, hstr, hunch, hup, hlo⟩ :=
    hN δ ⟨hδ.1, hδN'⟩ hwidth hF1
  -- the change of the parameter
  have hκ0 : ∀ τ ∈ Icc (0 : ℝ) (3 / 4), 0 ≤ collarParam δ 1 τ := fun τ hτ =>
    (collarParam_mem hδI 1 ⟨hτ.1, by linarith [hτ.2]⟩).1
  have hκ4 : ∀ τ ∈ Icc (0 : ℝ) (1 / 4), collarParam δ 1 τ ≤ δ := by
    intro τ hτ
    rw [collarParam_time_one_of_le_quarter δ hτ.2]
    have := (collarStep_mem τ).2
    nlinarith [hδ.1]
  -- the two strands of `A'`, in one form
  have hform : ∀ bb : Bool, ∀ τ ∈ Icc (0 : ℝ) (3 / 4), 20 * collarParam δ 1 τ ≤ 5 / 2 →
      ∀ s, |s| ≤ σ → A' (cond bb ju jl) (fromEnd (cond bb eu el) τ, s) =
        straightenPt θ (pictureEnd ψ f bb).1 (pictureEndHeight f bb s)
          (collarArc δ 1 (clampArc a (cond bb ju jl)) (fromEnd (cond bb eu el) τ, s)) := by
    intro bb
    cases bb
    · exact hlo
    · exact hup
  have hJb : ∀ bb : Bool, ∀ τ ∈ Icc (0 : ℝ) (1 / 4),
      θ ((collarArc δ 1 (clampArc a (cond bb ju jl)) (fromEnd (cond bb eu el) τ, 0)).1.1 : ℝ) =
        1 := by
    intro bb τ hτ
    cases bb
    · exact (hJ τ hτ).2
    · exact (hJ τ hτ).1
  have hJ'b : ∀ bb : Bool, ∀ d ∈ Icc (0 : ℝ) (20 * collarParam δ 1 (1 / 4)),
      θ ((((ψ (halfPlanePt d (cond bb (-1) 1))).1 : ℝ) + 1) / 3) = 1 := by
    intro bb d hd
    cases bb
    · exact (hJ' d hd).2
    · exact (hJ' d hd).1
  -- the level of a point of a strand of the collar
  have hLmem : ∀ (bb : Bool) (τ : ℝ), 0 ≤ τ →
      (((ψ (halfPlanePt (20 * collarParam δ 1 τ) (cond bb (-1) 1))).1 : ℝ) -
        (1 - 2 * ((ψ 0).1 : ℝ)) * collarShift τ + 1) / 3 ∈ Icc (0 : ℝ) 1 := by
    intro bb τ hτ
    have hx := (ψ (halfPlanePt (20 * collarParam δ 1 τ) (cond bb (-1) 1))).1.2
    have hcs := collarShift_mem hτ
    rw [hwall]
    cases r
    · simp only [wallX, cond_false]
      constructor <;> linarith [hx.1, hx.2, hcs.1, hcs.2]
    · simp only [wallX, cond_true]
      constructor <;> linarith [hx.1, hx.2, hcs.1, hcs.2]
  have hlevel : ∀ bb : Bool, ∀ τ ∈ Icc (0 : ℝ) (3 / 4), 20 * collarParam δ 1 τ ≤ 5 / 2 →
      ∀ s, |s| ≤ 1 / 2 →
      ((collarArc δ 1 (clampArc a (cond bb ju jl)) (fromEnd (cond bb eu el) τ, s)).1.1 : ℝ) =
        (((ψ (halfPlanePt (20 * collarParam δ 1 τ) (cond bb (-1) 1))).1 : ℝ) -
          (1 - 2 * ((ψ 0).1 : ℝ)) * collarShift τ + 1) / 3 := by
    intro bb τ hτ hκ s hs'
    rw [hs.collarArc_strand hδI bb hτ hκ hs']
    simp only [stripPt, projIcc_of_mem zero_le_one (hLmem bb τ hτ.1)]
  -- the legs and the junctions are straight
  have hleg : ∀ bb : Bool, ∀ τ ∈ Icc (0 : ℝ) (1 / 4), ∀ s, |s| ≤ σ →
      A' (cond bb ju jl) (fromEnd (cond bb eu el) τ, s) =
        stripPt ((((ψ (halfPlanePt (20 * collarParam δ 1 τ) (cond bb (-1) 1))).1 : ℝ) -
          (1 - 2 * ((ψ 0).1 : ℝ)) * collarShift τ + 1) / 3)
          (pictureEnd ψ f bb).1 (pictureEndHeight f bb s) := by
    intro bb τ hτ s hs'
    have hτ' : τ ∈ Icc (0 : ℝ) (3 / 4) := ⟨hτ.1, by linarith [hτ.2]⟩
    have hκ : 20 * collarParam δ 1 τ ≤ 5 / 2 := by linarith [hκ4 τ hτ]
    have hs2 : |s| ≤ 1 / 2 := hs'.trans hσ'
    have h1 : θ ((collarArc δ 1 (clampArc a (cond bb ju jl))
        (fromEnd (cond bb eu el) τ, s)).1.1 : ℝ) = 1 := by
      rw [hlevel bb τ hτ' hκ s hs2, ← hlevel bb τ hτ' hκ 0 (by norm_num)]
      exact hJb bb τ hτ
    rw [hform bb τ hτ' hκ s hs', straightenPt_of_eq_one _ _ h1, hlevel bb τ hτ' hκ s hs2]
  -- beyond the junctions the strands are the straightened squeezed strands
  have hdeep : ∀ bb : Bool, ∀ τ ∈ Icc (1 / 4 : ℝ) (3 / 4), 20 * collarParam δ 1 τ ≤ 5 / 2 →
      ∀ s, |s| ≤ σ → A' (cond bb ju jl) (fromEnd (cond bb eu el) τ, s) =
        straightStrand θ ψ f bb (20 * collarParam δ 1 τ, s) := by
    intro bb τ hτ hκ s hs'
    have hτ' : τ ∈ Icc (0 : ℝ) (3 / 4) := ⟨by linarith [hτ.1], hτ.2⟩
    rw [hform bb τ hτ' hκ s hs', hs.collarArc_strand hδI bb hτ' hκ (hs'.trans hσ'),
      collarShift_of_ge hτ.1, mul_zero, sub_zero, straightStrand, collarPt_pictureStrand]
  -- a straightened squeezed strand at a level of weight `1` is straight
  have hss : ∀ (bb : Bool) (d : ℝ),
      θ ((((ψ (halfPlanePt d (cond bb (-1) 1))).1 : ℝ) + 1) / 3) = 1 → ∀ s,
      straightStrand θ ψ f bb (d, s) =
        stripPt ((((ψ (halfPlanePt d (cond bb (-1) 1))).1 : ℝ) + 1) / 3)
          (pictureEnd ψ f bb).1 (pictureEndHeight f bb s) := by
    intro bb d hd s
    have hx := (ψ (halfPlanePt d (cond bb (-1) 1))).1.2
    have hmem : (((ψ (halfPlanePt d (cond bb (-1) 1))).1 : ℝ) + 1) / 3 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hl : ((collarPt (pictureStrand ψ f bb (d, s))).1.1 : ℝ) =
        (((ψ (halfPlanePt d (cond bb (-1) 1))).1 : ℝ) + 1) / 3 := by
      rw [collarPt_pictureStrand]
      simp only [stripPt, projIcc_of_mem zero_le_one hmem]
    rw [straightStrand, straightenPt_of_eq_one _ _ (by rw [hl]; exact hd), hl]
  refine ⟨A', θ, lamb, lams, σ, ⟨hθs, hθ01, ?_, hθ0, hθ1⟩, ?_, hσ, hgerm, hval, hstr, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- the two levels of the cut
    cases r
    · exact ⟨hlev.1, hlev.2.1⟩
    · exact ⟨hlev.2.1, hlev.2.2⟩
  · -- the cut is beyond `lam₀`
    cases r
    · exact lt_of_lt_of_le hlev.2.2 (min_le_left _ _)
    · exact lt_of_le_of_lt (le_max_left _ _) hlev.1
  · -- off the strands the arcs are the collar
    intro j t ht H s
    refine hunch j t ht ?_ ?_ s
    · rintro ⟨hj, τ, hτ, hκ, hτt⟩
      exact H true τ ⟨⟨by linarith [hτ.1], hτ.2⟩, Or.inr (by linarith)⟩ hτ.1 ⟨hj, hτt⟩
    · rintro ⟨hj, τ, hτ, hκ, hτt⟩
      exact H false τ ⟨⟨by linarith [hτ.1], hτ.2⟩, Or.inr (by linarith)⟩ hτ.1 ⟨hj, hτt⟩
  · -- the bands of the strands
    rintro bb τ ⟨hτ, hz⟩
    by_cases hτ4 : τ ≤ 1 / 4
    · have hτq : τ ∈ Icc (0 : ℝ) (1 / 4) := ⟨hτ.1, hτ4⟩
      have hκ : 20 * collarParam δ 1 τ ≤ 5 / 2 := by linarith [hκ4 τ hτq]
      have hmem := hLmem bb τ hτ.1
      have hθL : θ ((((ψ (halfPlanePt (20 * collarParam δ 1 τ) (cond bb (-1) 1))).1 : ℝ) -
          (1 - 2 * ((ψ 0).1 : ℝ)) * collarShift τ + 1) / 3) = 1 := by
        rw [← hlevel bb τ hτ hκ 0 (by norm_num)]
        exact hJb bb τ hτq
      by_cases hv : cond r
          (2 / 3 ≤ (((ψ (halfPlanePt (20 * collarParam δ 1 τ) (cond bb (-1) 1))).1 : ℝ) -
            (1 - 2 * ((ψ 0).1 : ℝ)) * collarShift τ + 1) / 3)
          ((((ψ (halfPlanePt (20 * collarParam δ 1 τ) (cond bb (-1) 1))).1 : ℝ) -
            (1 - 2 * ((ψ 0).1 : ℝ)) * collarShift τ + 1) / 3 ≤ 1 / 3)
      · refine Or.inl ⟨_, ?_, hleg bb τ hτq⟩
        cases r
        · exact ⟨hmem.1, hv⟩
        · exact ⟨hv, hmem.2⟩
      · right
        have hcs := collarShift_mem hτ.1
        obtain ⟨d, hd, hdv⟩ := exists_chartLevel_eq hψ (cond bb (-1) 1)
          (d₁ := 20 * collarParam δ 1 τ) (mul_nonneg (by norm_num) (hκ0 τ hτ))
          (v := ((ψ (halfPlanePt (20 * collarParam δ 1 τ) (cond bb (-1) 1))).1 : ℝ) -
            (1 - 2 * ((ψ 0).1 : ℝ)) * collarShift τ) (by
            rw [mem_uIcc]
            rw [hwall] at hv ⊢
            cases r
            · simp only [wallX, cond_false, not_le] at hv ⊢
              exact Or.inl ⟨by linarith, by linarith [hcs.1]⟩
            · simp only [wallX, cond_true, not_le] at hv ⊢
              exact Or.inr ⟨by linarith [hcs.1], by linarith⟩)
        refine ⟨d, ⟨hd.1, hd.2.trans (by linarith [hκ4 τ hτq])⟩, fun s hs' => ?_⟩
        have hLd : (((ψ (halfPlanePt d (cond bb (-1) 1))).1 : ℝ) + 1) / 3 =
            (((ψ (halfPlanePt (20 * collarParam δ 1 τ) (cond bb (-1) 1))).1 : ℝ) -
              (1 - 2 * ((ψ 0).1 : ℝ)) * collarShift τ + 1) / 3 := by rw [hdv]
        rw [hleg bb τ hτq s hs', hss bb d (by rw [hLd]; exact hθL) s, hLd]
    · have h231 := hz.resolve_left hτ4
      exact Or.inr ⟨20 * collarParam δ 1 τ, ⟨mul_nonneg (by norm_num) (hκ0 τ hτ), h231⟩,
        hdeep bb τ ⟨(not_le.1 hτ4).le, hτ.2⟩ (by linarith)⟩
  · -- every straight band of the wall side occurs
    intro bb v hv
    have hx := (ψ (halfPlanePt (20 * collarParam δ 1 (1 / 4)) (cond bb (-1) 1))).1.2
    obtain ⟨τ, hτ, hτv⟩ := exists_collarLevel_eq hψ δ (cond bb (-1) 1) (v := v) (by
      rw [mem_uIcc, hwall]
      cases r
      · simp only [wallX, cond_false] at hv ⊢
        exact Or.inl ⟨hv.1.le, by linarith [hx.1]⟩
      · simp only [wallX, cond_true] at hv ⊢
        exact Or.inr ⟨by linarith [hx.2], hv.2.le⟩)
    refine ⟨τ, ⟨⟨hτ.1, by linarith [hτ.2]⟩, Or.inl hτ.2⟩, fun s hs' => ?_⟩
    rw [hleg bb τ hτ s hs', hτv]
  · -- every straightened squeezed strand band occurs
    intro bb d hd
    have hq : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) (1 / 4) := ⟨by norm_num, le_rfl⟩
    by_cases hd4 : 20 * collarParam δ 1 (1 / 4) ≤ d
    · have him : d / 20 ∈ collarParam δ 1 '' Icc (1 / 4 : ℝ) (3 / 4) := by
        rw [image_collarParam_one_Icc hδO]
        exact ⟨by linarith, by linarith [hκ4 (1 / 4) hq, hd.2]⟩
      obtain ⟨τ, hτ, hτd⟩ := him
      have hκd : 20 * collarParam δ 1 τ = d := by rw [hτd]; ring
      refine ⟨τ, ⟨⟨by linarith [hτ.1], hτ.2⟩, Or.inr (by rw [hκd]; exact hd.2)⟩,
        fun s hs' => ?_⟩
      rw [hdeep bb τ hτ (by rw [hκd]; linarith [hd.2]) s hs', hκd]
    · have hd4 := not_le.1 hd4
      have hθd := hJ'b bb d ⟨hd.1, hd4.le⟩
      have hx := (ψ (halfPlanePt d (cond bb (-1) 1))).1.2
      have hm := hmono _ (hbI bb) d ⟨hd.1, by linarith [hκ4 (1 / 4) hq]⟩
        (20 * collarParam δ 1 (1 / 4))
        ⟨mul_nonneg (by norm_num) (hκ0 _ ⟨by norm_num, by norm_num⟩),
          by linarith [hκ4 (1 / 4) hq]⟩ hd4.le
      obtain ⟨τ, hτ, hτv⟩ := exists_collarLevel_eq hψ δ (cond bb (-1) 1)
        (v := (((ψ (halfPlanePt d (cond bb (-1) 1))).1 : ℝ) + 1) / 3) (by
        rw [mem_uIcc]
        rw [hwall] at hm ⊢
        cases r
        · simp only [wallX, cond_false] at hm ⊢
          exact Or.inl ⟨by linarith [hx.1], by linarith⟩
        · simp only [wallX, cond_true] at hm ⊢
          exact Or.inr ⟨by linarith, by linarith [hx.2]⟩)
      refine ⟨τ, ⟨⟨hτ.1, by linarith [hτ.2]⟩, Or.inl hτ.2⟩, fun s hs' => ?_⟩
      rw [hleg bb τ hτ s hs', hss bb d hθd s, hτv]
  · -- the points of the two strands lie in the free region
    rintro bb τ ⟨hτ, hz⟩ hτpos
    have hκ : 20 * collarParam δ 1 τ ≤ 5 / 2 := by
      rcases hz with h | h
      · linarith [hκ4 τ ⟨hτ.1, h⟩]
      · linarith
    have hfr := hfree δ ⟨hδ.1, hδf'⟩ bb τ ⟨hτ, hz⟩ hτpos
    constructor
    · rw [hform bb τ hτ hκ 0 (by rw [abs_zero]; exact hσ.le), pictureEndHeight_zero ψ f bb]
      refine hfr (θ ((collarArc δ 1 (clampArc a (cond bb ju jl))
        (fromEnd (cond bb eu el) τ, 0)).1.1 : ℝ)) (hθ01 _) fun hne => ?_
      by_contra hcon
      obtain ⟨h4, hρ'⟩ := not_or.1 hcon
      have h4 := not_le.1 h4
      have hρ' := not_le.1 hρ'
      apply hne
      rw [hlevel bb τ hτ hκ 0 (by norm_num), collarShift_of_ge h4.le, mul_zero, sub_zero]
      have hgd' := hgd bb (20 * collarParam δ 1 τ) ⟨(min_le_left _ _).trans hρ'.le, hκ⟩
      have hx := (ψ (halfPlanePt (20 * collarParam δ 1 τ) (cond bb (-1) 1))).1.2
      apply hθ0
      rw [hwall] at hgd'
      cases r
      · simp only [wallX, cond_false, sub_zero] at hgd' hlev ⊢
        rw [abs_of_nonneg hx.1] at hgd'
        have := hlev.2.2.trans_le (min_le_right _ _)
        linarith
      · simp only [wallX, cond_true] at hgd' hlev ⊢
        rw [abs_of_nonpos (by linarith [hx.2])] at hgd'
        have := (le_max_right _ _).trans_lt hlev.1
        linarith
    · have := hfr 0 ⟨le_rfl, zero_le_one⟩ fun h => absurd rfl h
      rwa [straightenPt_of_eq_zero _ _ rfl] at this

end Skein.Bigon
