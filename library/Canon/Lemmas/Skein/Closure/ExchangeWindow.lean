/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Skein.EndGaugeBoundary
import Canon.Lemmas.Skein.EndNormal.Uniform
import Canon.Lemmas.Skein.TangleComponents
import Canon.Lemmas.Skein.TangleStates

/-!
# Two straight ends of a boundary tangle in a chart at the boundary: preparations

The exchange of the states of two ends of a stated tangle
(`Skein.StatedSkein.exists_mk_ofParam_stateExchange`) brings the two ends into the standard
picture of the two strands in a chart at the boundary.  This file holds the three preparations
which do not mention the skein module.

## Main statements

* `Skein.exists_isHeightChange_affine_affine`: a change of heights which is affine with one
  slope about two given levels.
* `Skein.dipProfile`: the height profile of a strand which goes down by one level, stays there
  and comes back.
* `Skein.IsTangleParam.exists_pos_forall_mem_window`: near a segment of the boundary, in a
  window of heights which meets no other end, a boundary tangle with two straight ends in a
  chart consists of the two straight ribbons only.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

open KRel (fromEnd)

/-! ### Heights -/

/-- **A change of heights with two affine parts.**  For two levels `hb < ha` which are at
least `4 ρ` apart there is a smooth change of heights which is `z ↦ hb + 4 ρ z` for
`z ≤ 1 / 4` and `z ↦ ha + 4 ρ (z - 1)` for `z ≥ 3 / 4`: it carries the segments
`[-1/4, 1/4]` and `[3/4, 5/4]` of the standard pictures to the segments of half-length `ρ` about
`hb` and `ha`. -/
theorem exists_isHeightChange_affine_affine {ha hb ρ : ℝ} (hρ : 0 < ρ) (h4 : 4 * ρ ≤ ha - hb) :
    ∃ f : ℝ → ℝ, IsHeightChange f ∧ (∀ z, z ≤ 1 / 4 → f z = hb + 4 * ρ * z) ∧
      ∀ z, 3 / 4 ≤ z → f z = ha + 4 * ρ * (z - 1) := by
  have hd₀ : ∀ t : ℝ, HasDerivAt (fun z : ℝ => hb + 4 * ρ * z) (4 * ρ) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul (4 * ρ)).const_add hb
  have hd₁ : ∀ t : ℝ, HasDerivAt (fun z : ℝ => ha + 4 * ρ * (z - 1)) (4 * ρ) t := fun t => by
    simpa using (((hasDerivAt_id t).sub_const 1).const_mul (4 * ρ)).const_add ha
  obtain ⟨f, hf, hf', hl, hr⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 1 / 4) (b := 3 / 4) (by norm_num) (f₀ := fun z => hb + 4 * ρ * z)
    (f₁ := fun z => ha + 4 * ρ * (z - 1)) isOpen_univ isOpen_univ (subset_univ _)
    (subset_univ _) (by fun_prop : ContDiff ℝ ∞ fun z : ℝ => hb + 4 * ρ * z).contDiffOn
    (by fun_prop : ContDiff ℝ ∞ fun z : ℝ => ha + 4 * ρ * (z - 1)).contDiffOn
    (fun t _ => by rw [(hd₀ t).deriv]; positivity)
    (fun t _ => by rw [(hd₁ t).deriv]; positivity) (fun t _ => by nlinarith)
  exact ⟨f, ⟨hf, hf'⟩, hl, hr⟩

/-- The profile of a dip: the height `1` at `0`, going down to `0` on `[0, 1/4]`, equal to `0`
on `[1/4, 2]`, coming back to `1` on `[2, 9/4]` and equal to `1` from there on.  On
`[0, 7/4]` it is the profile `x ↦ smoothTransition (1 - 4 x)` of the upper standard strand, read
at four times the speed. -/
def dipProfile (x : ℝ) : ℝ :=
  Real.smoothTransition (1 - 4 * x) + Real.smoothTransition (4 * x - 8)

/-- The profile of a dip is smooth. -/
theorem contDiff_dipProfile : ContDiff ℝ ∞ dipProfile :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).add
    (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- Up to `7 / 4` the dip is the profile of the upper standard strand. -/
theorem dipProfile_of_le {x : ℝ} (hx : x ≤ 7 / 4) :
    dipProfile x = Real.smoothTransition (1 - 4 * x) := by
  have h0 : Real.smoothTransition (4 * x - 8) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [dipProfile, h0, add_zero]

/-- From `9 / 4` on the dip is over. -/
theorem dipProfile_of_ge {x : ℝ} (hx : 9 / 4 ≤ x) : dipProfile x = 1 := by
  have h0 : Real.smoothTransition (1 - 4 * x) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h1 : Real.smoothTransition (4 * x - 8) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [dipProfile, h0, h1, zero_add]

/-- The dip starts at the height `1`. -/
theorem dipProfile_zero : dipProfile 0 = 1 := by
  rw [dipProfile_of_le (by norm_num), Real.smoothTransition.one_of_one_le (by norm_num)]

/-- The dip has its values in `[0, 1]`. -/
theorem dipProfile_mem_Icc (x : ℝ) : dipProfile x ∈ Icc (0 : ℝ) 1 := by
  rcases le_or_gt x (7 / 4) with hx | hx
  · rw [dipProfile_of_le hx]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · have h0 : Real.smoothTransition (1 - 4 * x) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [dipProfile, h0, zero_add]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-! ### The window of two straight ends -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **Near the boundary a tangle with two straight ends is its two ribbons.**  Let the ends
`qa` and `qb` of a boundary tangle be, up to the distance `δ`, the straight ribbons of
half-height `ρ` at the heights `ha` and `hb` over the segments `x₁ = -1` and `x₁ = 1` of a chart
`ψ` at the boundary, and let no point of another end over the boundary component of the chart
have its height in the window `[lo, hi]`.  Then there is `x₁ > 0` such that every point of the
tangle over a point `ψ (x, y)`, `0 ≤ x ≤ x₁`, `|y| ≤ 3`, at a height `z` of the window lies on
one of the two ribbons: `y = -1` and `|z - ha| ≤ ρ`, or `y = 1` and `|z - hb| ≤ ρ`. -/
theorem IsTangleParam.exists_pos_forall_mem_window [T2Space S]
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) {ψ : EuclideanHalfSpace 2 → S}
    (hψ : IsOrientedHalfDisc o ψ) {qa qb : Fin m × Bool} {δ ρ ha hb lo hi : ℝ} (hδ : 0 < δ)
    (hρ : 0 < ρ)
    (hwa : ∀ τ ∈ Icc (0 : ℝ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      a qa.1 (fromEnd qa.2 τ, s) = (ψ (halfPlanePt τ (-1)), ha + ρ * s))
    (hwb : ∀ τ ∈ Icc (0 : ℝ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      a qb.1 (fromEnd qb.2 τ, s) = (ψ (halfPlanePt τ 1), hb + ρ * s))
    (hout : ∀ q : Fin m × Bool, q ≠ qa → q ≠ qb →
      connectedComponentIn ((𝓡∂ 2).boundary S) (a q.1 (endParam q.2, 0)).1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) (ψ 0) →
      ∀ s ∈ Icc (-1 : ℝ) 1, (a q.1 (endParam q.2, s)).2 ∉ Icc lo hi) :
    ∃ x₁ : ℝ, 0 < x₁ ∧ ∀ x ∈ Icc (0 : ℝ) x₁, ∀ y ∈ Icc (-3 : ℝ) 3, ∀ z ∈ Icc lo hi,
      (ψ (halfPlanePt x y), z) ∈ bandSystemSet c a →
        (y = -1 ∧ |z - ha| ≤ ρ) ∨ (y = 1 ∧ |z - hb| ≤ ρ) := by
  classical
  -- the tangle without the two windows
  set Rj : Fin m → Set (ℝ × ℝ) := fun j =>
    bandRect ∩ ⋂ e : Bool, {p : ℝ × ℝ | ((j, e) = qa ∨ (j, e) = qb) → δ ≤ fromEnd e p.1}
    with hRj
  have hRc : ∀ j, IsCompact (Rj j) := by
    intro j
    refine (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_iInter fun e => ?_)
    by_cases h : (j, e) = qa ∨ (j, e) = qb
    · simp only [h, forall_true_left]
      exact isClosed_le continuous_const ((KRel.contDiff_fromEnd e).continuous.comp continuous_fst)
    · simp [h]
  set K' : Set (S × ℝ) := bandSet c ∪ ⋃ j, a j '' Rj j with hK'
  have hK'c : IsClosed K' := by
    refine (hp.isClosed_tanglePiece none).union (isClosed_iUnion_of_finite fun j => ?_)
    exact ((hRc j).image_of_continuousOn
      ((hp.1.2.1 j).continuousOn.mono inter_subset_left)).isClosed
  have hK'sub : K' ⊆ bandSystemSet c a := by
    rintro p (hp' | hp')
    · exact Or.inl hp'
    · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp'
      exact Or.inr (mem_iUnion.2 ⟨j, q, hq.1, rfl⟩)
  have hfe0 : ∀ e : Bool, fromEnd e (endParam e) = 0 := fun e => by
    rw [← KRel.fromEnd_zero, KRel.fromEnd_fromEnd]
  -- a point of the windowed part of the tangle which lies on a window
  have hwin : ∀ q : Fin m × Bool, q = qa ∨ q = qb → ∀ p' ∈ bandRect, fromEnd q.2 p'.1 < δ →
      a q.1 p' ∉ K' := by
    rintro ⟨j, e⟩ hq p' hp' hlt (hmem | hmem)
    · exact Set.disjoint_left.1 hp.1.2.2.2.2.2 hmem (mem_iUnion.2 ⟨j, p', hp', rfl⟩)
    · obtain ⟨j', q', hq', he⟩ := mem_iUnion.1 hmem
      obtain ⟨rfl, rfl⟩ := hp.1.2.2.2.1 j' j q' hq'.1 p' hp' he
      have := mem_iInter.1 hq'.2 e hq
      exact absurd (lt_of_le_of_lt this hlt) (lt_irrefl _)
  -- the chart with heights
  set G : ℝ × ℝ × ℝ → S × ℝ := fun q => (ψ (halfPlanePt q.1 q.2.1), q.2.2) with hG
  have hGc : Continuous G :=
    (hψ.1.continuous.comp (continuous_halfPlanePt.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).prodMk
      (continuous_snd.comp continuous_snd)
  have hC₀ : IsCompact (({0} : Set ℝ) ×ˢ (Icc (-3 : ℝ) 3 ×ˢ Icc lo hi)) :=
    isCompact_singleton.prod (isCompact_Icc.prod isCompact_Icc)
  have hC₁ : IsClosed (G ⁻¹' K') := hK'c.preimage hGc
  have hdisj : Disjoint (({0} : Set ℝ) ×ˢ (Icc (-3 : ℝ) 3 ×ˢ Icc lo hi)) (G ⁻¹' K') := by
    rw [Set.disjoint_left]
    rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩ hmem
    obtain rfl : x = 0 := hx
    have hmem' : (ψ (halfPlanePt 0 y), z) ∈ K' := hmem
    have hb : (ψ (halfPlanePt 0 y), z) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
      rw [TangleStack.mem_boundary_prod_real_iff]
      exact (hψ.2.2.2 _).2 (by rw [halfPlanePt_val_zero, max_self])
    obtain ⟨e', he'⟩ := hp.exists_mem_endSegment (hK'sub hmem') hb
    obtain ⟨s, hs, hse⟩ := he'
    have hrect := endParam_mem_bandRect e'.2 hs
    by_cases hq : e' = qa ∨ e' = qb
    · have hse' : a e'.1 (endParam e'.2, s) = (ψ (halfPlanePt 0 y), z) := hse
      refine hwin e' hq _ hrect ?_ (hse' ▸ hmem')
      show fromEnd e'.2 (endParam e'.2) < δ
      rw [hfe0]
      exact hδ
    · rw [not_or] at hq
      have hcomp : connectedComponentIn ((𝓡∂ 2).boundary S) (a e'.1 (endParam e'.2, 0)).1 =
          connectedComponentIn ((𝓡∂ 2).boundary S) (ψ 0) := by
        rw [← hp.fst_eq_of_mem_endSegment ⟨s, hs, hse⟩]
        exact IsOrientedHalfDisc.connectedComponentIn_eq hψ y
      refine hout e' hq.1 hq.2 hcomp s hs ?_
      have : (a e'.1 (endParam e'.2, s)).2 = z := congrArg Prod.snd hse
      rw [this]
      exact hz
  obtain ⟨ε, hε, hdisj'⟩ := hdisj.exists_thickenings hC₀ hC₁
  refine ⟨min (ε / 2) 3, lt_min (by positivity) (by norm_num), fun x hx y hy z hz hmem => ?_⟩
  have hx3 : x ≤ 3 := hx.2.trans (min_le_right _ _)
  have hxε : x < ε := lt_of_le_of_lt (hx.2.trans (min_le_left _ _)) (by linarith)
  -- the point is not a point of the windowed part
  have hnot : (ψ (halfPlanePt x y), z) ∉ K' := by
    intro hK
    have hth : ((x, y, z) : ℝ × ℝ × ℝ) ∈
        Metric.thickening ε (({0} : Set ℝ) ×ˢ (Icc (-3 : ℝ) 3 ×ˢ Icc lo hi)) := ?_
    · exact Set.disjoint_left.1 hdisj' hth (Metric.self_subset_thickening hε _ hK)
    rw [Metric.mem_thickening_iff]
    refine ⟨(0, y, z), ⟨rfl, hy, hz⟩, ?_⟩
    rw [Prod.dist_eq, Prod.dist_eq]
    simp only [dist_self, Real.dist_eq, sub_zero]
    rw [abs_of_nonneg hx.1]
    simpa using ⟨hxε, hε⟩
  rcases hmem with hmem | hmem
  · exact absurd (Or.inl hmem) hnot
  obtain ⟨j, p', hp', he⟩ := mem_iUnion.1 hmem
  have hnR : p' ∉ Rj j := fun hR => hnot (Or.inr (mem_iUnion.2 ⟨j, p', hR, he⟩))
  have hex : ∃ e : Bool, ((j, e) = qa ∨ (j, e) = qb) ∧ fromEnd e p'.1 < δ := by
    by_contra hcon
    exact hnR ⟨hp', mem_iInter.2 fun e hq => not_lt.1 fun hlt => hcon ⟨e, hq, hlt⟩⟩
  obtain ⟨e, hq, hlt⟩ := hex
  have hτ : fromEnd e p'.1 ∈ Icc (0 : ℝ) δ := ⟨(KRel.fromEnd_mem_Icc e hp'.1).1, hlt.le⟩
  have hτ1 : fromEnd e p'.1 ≤ 1 := (KRel.fromEnd_mem_Icc e hp'.1).2
  have hp'eq : p' = (fromEnd e (fromEnd e p'.1), p'.2) := by
    rw [KRel.fromEnd_fromEnd]
  have habs : ∀ h₀ : ℝ, z = h₀ + ρ * p'.2 → |z - h₀| ≤ ρ := by
    intro h₀ hz'
    rw [hz', add_sub_cancel_left, abs_mul, abs_of_pos hρ]
    exact mul_le_of_le_one_right hρ.le (abs_le.2 hp'.2)
  have hinj : ∀ y₀ : ℝ, |y₀| ≤ 3 →
      ψ (halfPlanePt (fromEnd e p'.1) y₀) = ψ (halfPlanePt x y) → y = y₀ := by
    intro y₀ hy₀ hψe
    have := hψ.2.2.1 (halfPlanePt_mem_standardHalfDisc (hτ1.trans (by norm_num)) hy₀)
      (halfPlanePt_mem_standardHalfDisc hx3 (abs_le.2 hy)) hψe
    have h1 := congrArg (fun v : EuclideanHalfSpace 2 => v.val 1) this
    simpa only [halfPlanePt_val_one] using h1.symm
  rcases hq with hq | hq
  · left
    have h1 := hwa _ hτ p'.2 hp'.2
    rw [← hq] at h1
    rw [← hp'eq, he] at h1
    exact ⟨hinj (-1) (by norm_num) (congrArg Prod.fst h1).symm,
      habs ha (congrArg Prod.snd h1)⟩
  · right
    have h1 := hwb _ hτ p'.2 hp'.2
    rw [← hq] at h1
    rw [← hp'eq, he] at h1
    exact ⟨hinj 1 (by norm_num) (congrArg Prod.fst h1).symm, habs hb (congrArg Prod.snd h1)⟩

end Skein
