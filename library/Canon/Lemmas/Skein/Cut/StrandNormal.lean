/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.StraightDefs
import Canon.Lemmas.Skein.TangleEnds
import Canon.Lemmas.Skein.Wall.StandardStrands

/-!
# The normal form of a boundary tangle along strands at its ends

A strand which leaves an end of a rectangle of a boundary tangle (`Skein.IsEndStrand`) can be
made the beginning of the rectangle: the rectangle has a parametrisation which is the strand,
run through at a constant speed, near this end (`Skein.IsTangleParam.exists_arc_normalForm`).
This file does this in place, the two ends of every rectangle keeping their names, and for a
finite family of pairwise disjoint strands at different ends at once.

## Main statements

* `Skein.IsEndStrand.mem_endSegment`: the end of a strand lies in the end of the rectangle.
* `Skein.IsTangleParam.exists_normalForm_endStrand`: the normal form along one strand.
* `Skein.IsEndStrand.endSegment_subset`: the end of a strand is the whole end of the rectangle.
* `Skein.IsEndStrand.shrink`: the beginning of a strand is a strand.
* `Skein.IsTangleParam.exists_normalForm_endStrands`: the normal form along finitely many
  pairwise disjoint strands.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ}
  {k : Fin m} {e : Bool} {F : ℝ × ℝ → S × ℝ}

/-- At the distance `1` from an end the parameter is the parameter of the other end. -/
theorem KRel.fromEnd_one (e : Bool) : KRel.fromEnd e 1 = endParam (!e) := by
  cases e <;> simp [endParam]

/-- The parameters at a distance strictly between `0` and `1` from an end lie strictly between
the two ends. -/
theorem KRel.fromEnd_mem_Ioo (e : Bool) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    KRel.fromEnd e τ ∈ Ioo (0 : ℝ) 1 := by
  cases e
  · exact hτ
  · exact ⟨by simp [hτ.2], by simp [hτ.1]⟩

/-- The middle of the end of a strand which leaves the end `e` of a rectangle is a point of this
end. -/
theorem IsEndStrand.zero_mem_endSegment (hF : IsEndStrand a k e F) :
    F (0, 0) ∈ endSegment a (k, e) := by
  obtain ⟨s, hs, h⟩ := hF.end_eq
  exact ⟨s, hs, by rw [h, KRel.fromEnd_zero]⟩

/-- The end `t = 0` of a strand which leaves the end `e` of a rectangle of a boundary tangle
lies in this end. -/
theorem IsEndStrand.mem_endSegment [T2Space S] (hp : IsTangleParam (𝓡∂ 2) X c a)
    (hF : IsEndStrand a k e F) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    F (0, s) ∈ endSegment a (k, e) := by
  set θ := rectTransition (a k) F with hθ
  have hmem : ∀ x ∈ Icc (-1 : ℝ) 1, ((0, x) : ℝ × ℝ) ∈ bandRect := fun x hx =>
    ⟨⟨le_rfl, zero_le_one⟩, hx⟩
  have hval : ∀ x ∈ Icc (-1 : ℝ) 1, (θ (0, x)).1 = 0 ∨ (θ (0, x)).1 = 1 := fun x hx => by
    rw [← hp.1.2.2.2.2.1 k _ (rectTransition_mem hF.image_subset (hmem x hx)),
      apply_rectTransition hF.image_subset (hmem x hx)]
    exact (hF.mem_boundary_iff _ (hmem x hx)).2 rfl
  have hcont : ContinuousOn (fun x : ℝ => (θ (0, x)).1) (Icc (-1 : ℝ) 1) :=
    continuous_fst.comp_continuousOn
      ((Skein.continuousOn_rectTransition hF.contMDiffOn.continuousOn (hp.1.2.1 k).continuousOn
        (hp.injOn_arc k) hF.image_subset).comp
        (by fun_prop : Continuous fun x : ℝ => ((0, x) : ℝ × ℝ)).continuousOn hmem)
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have h00 : (θ (0, 0)).1 = endParam e := by
    obtain ⟨s₀, hs₀, h1⟩ := hF.end_eq
    rw [KRel.fromEnd_zero] at h1
    rw [hθ, rectTransition_eq (hp.injOn_arc k) (endParam_mem_bandRect e hs₀) h1.symm]
  have key : (θ (0, s)).1 = endParam e := by
    by_contra hne
    have hsub : uIcc 0 s ⊆ Icc (-1 : ℝ) 1 := uIcc_subset_Icc h0 hs
    have hmid : (1 / 2 : ℝ) ∈ uIcc (θ (0, 0)).1 (θ (0, s)).1 := by
      rw [h00, mem_uIcc]
      rcases hval s hs with h1 | h1 <;> cases e <;> simp [endParam] at hne ⊢ <;>
        first
        | exact absurd h1 hne
        | (rw [h1]; norm_num)
    obtain ⟨x, hx, hx2⟩ := intermediate_value_uIcc (hcont.mono hsub) hmid
    rcases hval x (hsub hx) with h2 | h2 <;>
    · simp only at hx2
      rw [h2] at hx2
      norm_num at hx2
  refine ⟨(θ (0, s)).2, (rectTransition_mem hF.image_subset (hmem s hs)).2, ?_⟩
  show a k (endParam e, (θ (0, s)).2) = F (0, s)
  rw [← key]
  exact apply_rectTransition hF.image_subset (hmem s hs)

/-- A strand of a rectangle of a boundary tangle is a strand of the rectangle in every
parametrisation with the same rectangles whose ends lie in the ends with the same names. -/
theorem IsEndStrand.congr (hp : IsTangleParam (𝓡∂ 2) X c a) (hp' : IsTangleParam (𝓡∂ 2) X c a')
    (hF : IsEndStrand a k e F) (himg : a' k '' bandRect = a k '' bandRect)
    (hend : ∀ ε, endSegment a' ε ⊆ endSegment a ε) : IsEndStrand a' k e F := by
  refine ⟨hF.contMDiffOn, hF.injOn, hF.injective_mfderivWithin, himg ▸ hF.image_subset,
    hF.mem_boundary_iff, hF.strictMonoOn, fun p hpR h0 h1 => himg ▸ hF.exists_nhds p hpR h0 h1,
    ?_⟩
  have h00 : ((0, 0) : ℝ × ℝ) ∈ bandRect :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, zero_le_one⟩⟩
  obtain ⟨q, hq, hqF⟩ : F (0, 0) ∈ a' k '' bandRect :=
    himg ▸ hF.image_subset (mem_image_of_mem F h00)
  have hqb : q.1 = 0 ∨ q.1 = 1 := by
    rw [← hp'.1.2.2.2.2.1 k q hq, hqF]
    exact (hF.mem_boundary_iff _ h00).2 rfl
  obtain ⟨e', he'⟩ : ∃ e' : Bool, q.1 = endParam e' := by
    rcases hqb with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have hmem : F (0, 0) ∈ endSegment a' (k, e') := ⟨q.2, hq.2, by rw [← hqF, ← he']⟩
  have hee : ((k, e') : Fin m × Bool) = (k, e) :=
    hp.eq_of_mem_endSegment (hend _ hmem) hF.zero_mem_endSegment
  obtain rfl : e' = e := congrArg Prod.snd hee
  exact ⟨q.2, hq.2, by rw [KRel.fromEnd_zero, ← hqF, ← he']⟩

/-- **The normal form of a rectangle of a boundary tangle along a strand at one of its ends**,
the ends keeping their names.  Let the strand `F` leave the end `e` of the rectangle `a k` of a
boundary tangle.  For `1/8 ≤ ρ < 1` the rectangle has a parametrisation `a' k`, the other bands
and the set of the rectangle being kept, with `a' k (t, s) = F (8 ρ t, s)` for the points at
the distance `t ≤ 1/8` from the end `e`; the points at a distance at least `1/2` from this end
outside the strand keep their parameters. -/
theorem IsTangleParam.exists_normalForm_endStrand [T2Space S] [IsManifold (𝓡∂ 2) ∞ S]
    (hp : IsTangleParam (𝓡∂ 2) X c a) (hF : IsEndStrand a k e F) {ρ : ℝ} (hρ : 1 / 8 ≤ ρ)
    (hρ1 : ρ < 1) :
    ∃ a' : Fin m → ℝ × ℝ → S × ℝ, IsTangleParam (𝓡∂ 2) X c a' ∧
      bandSystemSet c a' = bandSystemSet c a ∧ (∀ k', k' ≠ k → a' k' = a k') ∧
      a' k '' bandRect = a k '' bandRect ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 8), ∀ s ∈ Icc (-1 : ℝ) 1,
        a' k (KRel.fromEnd e t, s) = F (8 * ρ * t, s)) ∧
      ∀ p ∈ bandRect, 1 / 2 ≤ KRel.fromEnd e p.1 → a k p ∉ F '' bandRect → a' k p = a k p := by
  cases e with
  | false =>
    obtain ⟨a', h1, h2, -, h4, h5, h6, h7⟩ := IsTangleParam.exists_arc_normalForm.{_, _, _, 0}
      hp k hF.contMDiffOn hF.injOn hF.injective_mfderivWithin hF.image_subset hF.mem_boundary_iff
      (by simpa using hF.end_eq) hF.strictMonoOn hF.exists_nhds hρ hρ1
    exact ⟨a', h1, h2, h4, h5, h6, h7⟩
  | true =>
    -- read the rectangle backwards, take the normal form, and read it backwards again
    have hmem : ∀ p ∈ bandRect, ((1 - p.1, p.2) : ℝ × ℝ) ∈ bandRect := fun p hpR =>
      ⟨⟨by linarith [hpR.1.2], by linarith [hpR.1.1]⟩, hpR.2⟩
    have himg : ∀ {b b' : ℝ × ℝ → S × ℝ}, (∀ p, b' p = b (1 - p.1, p.2)) →
        b' '' bandRect = b '' bandRect := by
      intro b b' hrev
      ext x
      constructor
      · rintro ⟨p, hpR, rfl⟩
        exact ⟨_, hmem p hpR, (hrev p).symm⟩
      · rintro ⟨p, hpR, rfl⟩
        refine ⟨(1 - p.1, p.2), hmem p hpR, ?_⟩
        rw [hrev]
        simp
    obtain ⟨a₁, -, hp₁, hset₁, -, hrev₁, hoth₁⟩ :=
      KRel.exists_param_reverse hp (fun _ _ => ()) k
    have himg₁ := himg hrev₁
    obtain ⟨a₂, hp₂, hset₂, -, hoth₂, himg₂, hnf, hfar⟩ :=
      IsTangleParam.exists_arc_normalForm.{_, _, _, 0} hp₁ k
      hF.contMDiffOn hF.injOn hF.injective_mfderivWithin (himg₁ ▸ hF.image_subset)
      hF.mem_boundary_iff
      (by
        obtain ⟨s, hs, h⟩ := hF.end_eq
        exact ⟨s, hs, by rw [h, hrev₁]; simp⟩)
      hF.strictMonoOn (fun p hpR h0 h1 => himg₁ ▸ hF.exists_nhds p hpR h0 h1) hρ hρ1
    obtain ⟨a₃, -, hp₃, hset₃, -, hrev₃, hoth₃⟩ :=
      KRel.exists_param_reverse hp₂ (fun _ _ => ()) k
    refine ⟨a₃, hp₃, hset₃.trans (hset₂.trans hset₁),
      fun k' hk' => ((hoth₃ k' hk').trans (hoth₂ k' hk')).trans (hoth₁ k' hk'),
      ((himg hrev₃).trans himg₂).trans himg₁, fun t ht s hs => ?_, fun p hpR hp2 hpF => ?_⟩
    · rw [hrev₃, ← hnf t ht s hs]
      simp
    · have h1 : a₁ k (1 - p.1, p.2) = a k p := by
        rw [hrev₁]
        simp
      rw [hrev₃, hfar _ (hmem p hpR) (by simpa using hp2) (by rw [h1]; exact hpF), h1]

/-- The end `t = 0` of a strand which leaves the end `e` of a rectangle of a boundary tangle is
the whole end. -/
theorem IsEndStrand.endSegment_subset [T2Space S] [IsManifold (𝓡∂ 2) ∞ S]
    (hp : IsTangleParam (𝓡∂ 2) X c a) (hF : IsEndStrand a k e F) :
    endSegment a (k, e) ⊆ (fun s => F (0, s)) '' Icc (-1 : ℝ) 1 := by
  obtain ⟨a', hp', -, -, himg, hnf, hfar⟩ :=
    hp.exists_normalForm_endStrand hF (le_refl (1 / 8)) (by norm_num)
  rintro _ ⟨s, hs, rfl⟩
  have hsR : (endParam e, s) ∈ bandRect := endParam_mem_bandRect e hs
  obtain ⟨q, hq, hqe⟩ : a k (endParam e, s) ∈ a' k '' bandRect :=
    himg ▸ mem_image_of_mem _ hsR
  have hqb : q.1 = 0 ∨ q.1 = 1 := by
    rw [← hp'.1.2.2.2.2.1 k q hq, hqe, hp.1.2.2.2.2.1 k _ hsR]
    exact endParam_mem e
  by_cases hqe' : q.1 = endParam e
  · refine ⟨q.2, hq.2, ?_⟩
    have h1 := hnf 0 ⟨le_rfl, by norm_num⟩ q.2 hq.2
    rw [KRel.fromEnd_zero, mul_zero] at h1
    have h2 : (endParam e, q.2) = q := Prod.ext hqe'.symm rfl
    show F (0, q.2) = a k (endParam e, s)
    rw [← h1, h2, hqe]
  · exfalso
    have hq1 : q.1 = endParam (!e) := by
      cases e <;> simp only [endParam, Bool.not_false, Bool.not_true, cond_true, cond_false]
        at hqe' ⊢
      · exact hqb.resolve_left hqe'
      · exact hqb.resolve_right hqe'
    have hnot : a k q ∉ F '' bandRect := by
      rintro ⟨r, hr, hre⟩
      have hr0 : r.1 = 0 := (hF.mem_boundary_iff r hr).1
        (by rw [hre, hp.1.2.2.2.2.1 k q hq]; exact hqb)
      have h1 : F r ∈ endSegment a (k, e) := by
        have h2 := hF.mem_endSegment hp hr.2
        rwa [← hr0] at h2
      have h2 : a k q ∈ endSegment a (k, !e) := ⟨q.2, hq.2, by rw [← hq1]⟩
      have h3 := hp.eq_of_mem_endSegment (hre ▸ h1) h2
      simp at h3
    have hfar' : a' k q = a k q :=
      hfar q hq (by rw [hq1, ← KRel.fromEnd_one, KRel.fromEnd_fromEnd]; norm_num) hnot
    exact hqe' (congrArg Prod.fst (hp.injOn_arc k hsR hq (hqe.symm.trans hfar'))).symm

/-! ### The beginning of a strand -/

/-- The map `(t, s) ↦ (δ t, s)` of the plane. -/
noncomputable def strandScale (δ : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (δ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp]
theorem strandScale_apply (δ : ℝ) (p : ℝ × ℝ) : strandScale δ p = (δ * p.1, p.2) :=
  rfl

theorem strandScale_mem_bandRect {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) : strandScale δ p ∈ bandRect :=
  ⟨⟨mul_nonneg hδ hp.1.1, mul_le_one₀ hδ1 hp.1.1 hp.1.2⟩, hp.2⟩

theorem strandScale_injective {δ : ℝ} (hδ : δ ≠ 0) : Injective (strandScale δ) := by
  intro p q h
  simp only [strandScale_apply, Prod.mk.injEq] at h
  exact Prod.ext (mul_left_cancel₀ hδ h.1) h.2

/-- **The beginning of a strand is a strand.** -/
theorem IsEndStrand.shrink [T2Space S] (hF : IsEndStrand a k e F) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) : IsEndStrand a k e (F ∘ strandScale δ) := by
  have hmaps : MapsTo (strandScale δ) bandRect bandRect := fun p hp =>
    strandScale_mem_bandRect hδ.le hδ1 hp
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (strandScale δ) :=
    (strandScale δ).contDiff.contMDiff
  have hsub : (F ∘ strandScale δ) '' bandRect ⊆ F '' bandRect := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hmaps hp, rfl⟩
  refine ⟨hF.contMDiffOn.comp hsm.contMDiffOn hmaps,
    fun p hp q hq h => strandScale_injective hδ.ne' (hF.injOn (hmaps hp) (hmaps hq) h),
    fun p hp => ?_, hsub.trans hF.image_subset, fun p hp => ?_, ?_, fun p hp h0 h1 => ?_, ?_⟩
  · -- the chain rule
    have hu := TangleStack.uniqueMDiffOn_bandRect p hp
    have hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (strandScale δ) bandRect p :=
      hsm.mdifferentiableAt (by simp) |>.mdifferentiableWithinAt
    have hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F bandRect
        (strandScale δ p) :=
      hF.contMDiffOn.mdifferentiableOn (by simp) _ (hmaps hp)
    rw [mfderivWithin_comp p hg hf hmaps hu, mfderivWithin_eq_fderivWithin,
      (strandScale δ).fderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.1 hu)]
    exact (hF.injective_mfderivWithin _ (hmaps hp)).comp (strandScale_injective hδ.ne')
  · rw [comp_apply, hF.mem_boundary_iff _ (hmaps hp), strandScale_apply]
    simp [hδ.ne']
  · simpa using hF.strictMonoOn
  · -- a neighbourhood which misses the rest of the strand
    have hq : strandScale δ p ∈ bandRect := hmaps hp
    have hq0 : 0 < (strandScale δ p).1 := mul_pos hδ h0
    have hq1 : (strandScale δ p).1 < δ := by
      rw [strandScale_apply]
      exact mul_lt_of_lt_one_right hδ h1
    obtain ⟨V, hV, hVsub⟩ := hF.exists_nhds _ hq hq0 (hq1.trans_le hδ1)
    have hC : IsCompact (F '' (Icc δ 1 ×ˢ Icc (-1 : ℝ) 1)) :=
      (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (hF.contMDiffOn.continuousOn.mono (prod_mono (Icc_subset_Icc_left hδ.le) subset_rfl))
    have hnot : F (strandScale δ p) ∉ F '' (Icc δ 1 ×ˢ Icc (-1 : ℝ) 1) := by
      rintro ⟨r, hr, hre⟩
      have hrR : r ∈ bandRect := ⟨⟨hδ.le.trans hr.1.1, hr.1.2⟩, hr.2⟩
      have h2 := hF.injOn hrR hq hre
      rw [h2] at hr
      exact absurd hr.1.1 (not_le.2 hq1)
    refine ⟨V ∩ (F '' (Icc δ 1 ×ˢ Icc (-1 : ℝ) 1))ᶜ,
      Filter.inter_mem hV (hC.isClosed.isOpen_compl.mem_nhds hnot), ?_⟩
    rintro x ⟨⟨hxV, hxC⟩, hxR⟩
    obtain ⟨r, hr, rfl⟩ := hVsub ⟨hxV, hxR⟩
    have hrδ : r.1 < δ := by
      by_contra hle
      exact hxC ⟨r, ⟨⟨not_lt.1 hle, hr.1.2⟩, hr.2⟩, rfl⟩
    refine ⟨(r.1 / δ, r.2), ⟨⟨div_nonneg hr.1.1 hδ.le, (div_le_one hδ).2 hrδ.le⟩, hr.2⟩, ?_⟩
    rw [comp_apply, strandScale_apply]
    simp only
    rw [mul_div_cancel₀ _ hδ.ne']
  · obtain ⟨s, hs, h⟩ := hF.end_eq
    exact ⟨s, hs, by rw [← h, comp_apply, strandScale_apply]; simp⟩

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- A continuous map of the rectangle which sends the end `t = 0` into an open set sends a
beginning of the rectangle into it. -/
theorem exists_pos_image_subset_of_end {F : ℝ × ℝ → S × ℝ} (hF : ContinuousOn F bandRect)
    {U : Set (S × ℝ)} (hU : IsOpen U) (h0 : ∀ s ∈ Icc (-1 : ℝ) 1, F (0, s) ∈ U) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ F '' (Icc 0 δ₀ ×ˢ Icc (-1 : ℝ) 1) ⊆ U := by
  obtain ⟨O, hO, hOU⟩ := continuousOn_iff'.1 hF U hU
  have hsub : ({0} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 ⊆ O := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    obtain rfl : t = 0 := ht
    have h1 : ((0, s) : ℝ × ℝ) ∈ F ⁻¹' U ∩ bandRect := ⟨h0 s hs, ⟨le_rfl, zero_le_one⟩, hs⟩
    rw [hOU] at h1
    exact h1.1
  obtain ⟨u, v, hu, -, h0u, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hO hsub
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hu 0 (h0u rfl)
  refine ⟨min (r / 2) 1, lt_min (half_pos hr) one_pos, ?_⟩
  rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
  have hpu : p.1 ∈ u := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hp1.1]
    exact (hp1.2.trans (min_le_left _ _)).trans_lt (half_lt_self hr)
  have hpR : p ∈ bandRect := ⟨⟨hp1.1, hp1.2.trans (min_le_right _ _)⟩, hp2⟩
  have h1 : p ∈ O ∩ bandRect := ⟨huv ⟨hpu, hv hp2⟩, hpR⟩
  rw [← hOU] at h1
  exact h1.1

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- Two continuous maps of the rectangle whose ends `t = 0` do not meet have beginnings which do
not meet. -/
theorem exists_pos_disjoint_image_of_end [T2Space S] {F F' : ℝ × ℝ → S × ℝ}
    (hF : ContinuousOn F bandRect) (hF' : ContinuousOn F' bandRect)
    (hdisj : Disjoint ((fun s => F (0, s)) '' Icc (-1 : ℝ) 1)
      ((fun s => F' (0, s)) '' Icc (-1 : ℝ) 1)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, δ ≤ δ₀ →
      Disjoint (F '' (Icc 0 δ ×ˢ Icc (-1 : ℝ) 1)) (F' '' (Icc 0 δ ×ˢ Icc (-1 : ℝ) 1)) := by
  have hcont : ∀ {G : ℝ × ℝ → S × ℝ}, ContinuousOn G bandRect →
      IsCompact ((fun s => G (0, s)) '' Icc (-1 : ℝ) 1) := fun {G} hG =>
    isCompact_Icc.image_of_continuousOn (hG.comp (by fun_prop) fun s hs =>
      ⟨⟨le_rfl, zero_le_one⟩, hs⟩)
  obtain ⟨U, U', hU, hU', hKU, hKU', hUU'⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hcont hF) (hcont hF') hdisj
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_pos_image_subset_of_end hF hU fun s hs =>
    hKU (mem_image_of_mem _ hs)
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_pos_image_subset_of_end hF' hU' fun s hs =>
    hKU' (mem_image_of_mem _ hs)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ => hUU'.mono ?_ ?_⟩
  · exact (image_mono (prod_mono (Icc_subset_Icc_right (hδ.trans (min_le_left _ _)))
      subset_rfl)).trans h₁
  · exact (image_mono (prod_mono (Icc_subset_Icc_right (hδ.trans (min_le_right _ _)))
      subset_rfl)).trans h₂

/-- The image of the rectangle under the beginning of a map. -/
theorem image_comp_strandScale {M : Type*} (F : ℝ × ℝ → M) {δ : ℝ} (hδ : 0 < δ) :
    (F ∘ strandScale δ) '' bandRect = F '' (Icc 0 δ ×ˢ Icc (-1 : ℝ) 1) := by
  rw [image_comp]
  congr 1
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨mul_nonneg hδ.le hq.1.1, mul_le_of_le_one_right hδ.le hq.1.2⟩, hq.2⟩
  · rintro ⟨hp1, hp2⟩
    refine ⟨(p.1 / δ, p.2), ⟨⟨div_nonneg hp1.1 hδ.le, (div_le_one hδ).2 hp1.2⟩, hp2⟩, ?_⟩
    rw [strandScale_apply]
    exact Prod.ext (mul_div_cancel₀ _ hδ.ne') rfl

/-- **Strands at different ends have disjoint beginnings.**  Finitely many strands which leave
different ends of the rectangles of a boundary tangle have beginnings, all of the same length,
which are pairwise disjoint. -/
theorem IsTangleParam.exists_pos_pairwise_disjoint_shrink [T2Space S]
    (hp : IsTangleParam (𝓡∂ 2) X c a) (T : Finset (Fin m × Bool))
    {G : Fin m × Bool → ℝ × ℝ → S × ℝ} (hG : ∀ ε ∈ T, IsEndStrand a ε.1 ε.2 (G ε)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ ε ∈ T, ∀ ε' ∈ T, ε ≠ ε' →
      Disjoint ((G ε ∘ strandScale δ) '' bandRect) ((G ε' ∘ strandScale δ) '' bandRect) := by
  have key : ∀ ε ∈ T, ∀ ε' ∈ T, ε ≠ ε' → ∀ᶠ δ : ℝ in 𝓝[>] 0,
      Disjoint ((G ε ∘ strandScale δ) '' bandRect) ((G ε' ∘ strandScale δ) '' bandRect) := by
    intro ε hε ε' hε' hne
    have hdisj : Disjoint ((fun s => G ε (0, s)) '' Icc (-1 : ℝ) 1)
        ((fun s => G ε' (0, s)) '' Icc (-1 : ℝ) 1) := by
      rw [Set.disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', he⟩
      have he' : G ε' (0, s') = G ε (0, s) := he
      exact hne (hp.eq_of_mem_endSegment ((hG ε hε).mem_endSegment hp hs)
        (he' ▸ (hG ε' hε').mem_endSegment hp hs'))
    obtain ⟨δ₀, hδ₀, h⟩ := exists_pos_disjoint_image_of_end
      (hG ε hε).contMDiffOn.continuousOn (hG ε' hε').contMDiffOn.continuousOn hdisj
    filter_upwards [Ioc_mem_nhdsGT hδ₀] with δ hδ
    rw [image_comp_strandScale _ hδ.1, image_comp_strandScale _ hδ.1]
    exact h δ hδ.2
  have hall : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ ε ∈ T, ∀ ε' ∈ T, ε ≠ ε' →
      Disjoint ((G ε ∘ strandScale δ) '' bandRect) ((G ε' ∘ strandScale δ) '' bandRect) := by
    rw [Filter.eventually_all_finset]
    intro ε hε
    rw [Filter.eventually_all_finset]
    intro ε' hε'
    by_cases hne : ε = ε'
    · exact Filter.Eventually.of_forall fun δ h => absurd hne h
    · exact (key ε hε ε' hε' hne).mono fun δ h _ => h
  obtain ⟨δ, hδ, hδ'⟩ := (hall.and (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
  exact ⟨δ, hδ'.1, hδ'.2, hδ⟩

/-! ### The normal form along finitely many strands -/

/-- **The normal form of a boundary tangle along strands at its ends.**  Let `G ε`, for the ends
`ε` in a finite set `T`, be pairwise disjoint strands which leave the ends `ε` of the rectangles
of a boundary tangle.  For `1/8 ≤ ρ < 1` the tangle has a parametrisation with the same closed
bands and the same rectangles, the ends keeping their names, in which every strand is the
beginning of its rectangle: `a' ε.1 (t, s) = G ε (8 ρ t, s)` for the points at the distance
`t ≤ 1/8` from the end `ε`. -/
theorem IsTangleParam.exists_normalForm_endStrands [T2Space S] [IsManifold (𝓡∂ 2) ∞ S]
    (hp : IsTangleParam (𝓡∂ 2) X c a) (T : Finset (Fin m × Bool))
    {G : Fin m × Bool → ℝ × ℝ → S × ℝ} (hG : ∀ ε ∈ T, IsEndStrand a ε.1 ε.2 (G ε))
    (hdisj : ∀ ε ∈ T, ∀ ε' ∈ T, ε ≠ ε' → Disjoint (G ε '' bandRect) (G ε' '' bandRect))
    {ρ : ℝ} (hρ : 1 / 8 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ a' : Fin m → ℝ × ℝ → S × ℝ, IsTangleParam (𝓡∂ 2) X c a' ∧
      bandSystemSet c a' = bandSystemSet c a ∧ (∀ k, a' k '' bandRect = a k '' bandRect) ∧
      (∀ ε, endSegment a' ε ⊆ endSegment a ε) ∧
      ∀ ε ∈ T, ∀ t ∈ Icc (0 : ℝ) (1 / 8), ∀ s ∈ Icc (-1 : ℝ) 1,
        a' ε.1 (KRel.fromEnd ε.2 t, s) = G ε (8 * ρ * t, s) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨a, hp, rfl, fun _ => rfl, fun _ => subset_rfl, by simp⟩
  | insert ε₀ T hε₀ ih =>
    obtain ⟨b, hb, hbset, hbimg, hbend, hbnf⟩ := ih
      (fun ε hε => hG ε (Finset.mem_insert_of_mem hε))
      (fun ε hε ε' hε' => hdisj ε (Finset.mem_insert_of_mem hε) ε' (Finset.mem_insert_of_mem hε'))
    obtain ⟨k₀, e₀⟩ := ε₀
    have hG₀ : IsEndStrand b k₀ e₀ (G (k₀, e₀)) :=
      (hG _ (Finset.mem_insert_self _ _)).congr hp hb (hbimg k₀) hbend
    obtain ⟨b', hb', hb'set, hb'oth, hb'img, hb'nf, hb'far⟩ :=
      hb.exists_normalForm_endStrand hG₀ hρ hρ1
    -- the end of the rectangle `k₀` other than `e₀` is not moved
    have hother : ∀ s ∈ Icc (-1 : ℝ) 1, b' k₀ (endParam (!e₀), s) = b k₀ (endParam (!e₀), s) := by
      intro s hs
      have hsR : (endParam (!e₀), s) ∈ bandRect := endParam_mem_bandRect _ hs
      refine hb'far _ hsR (by rw [← KRel.fromEnd_one, KRel.fromEnd_fromEnd]; norm_num) ?_
      rintro ⟨r, hr, hre⟩
      have hr0 : r.1 = 0 := (hG₀.mem_boundary_iff r hr).1
        (by rw [hre, hb.1.2.2.2.2.1 k₀ _ hsR]; exact endParam_mem _)
      have h1 : G (k₀, e₀) r ∈ endSegment b (k₀, e₀) := by
        have h2 := hG₀.mem_endSegment hb hr.2
        rwa [← hr0] at h2
      have h4 : b k₀ (endParam (!e₀), s) ∈ endSegment b (k₀, !e₀) := ⟨s, hs, rfl⟩
      have h3 := hb.eq_of_mem_endSegment (hre ▸ h1) h4
      simp at h3
    refine ⟨b', hb', hb'set.trans hbset, fun k => ?_, fun ε => ?_, fun ε hε t ht s hs => ?_⟩
    · by_cases hk : k = k₀
      · rw [hk, hb'img, hbimg]
      · rw [hb'oth k hk, hbimg]
    · refine Subset.trans ?_ (hbend ε)
      obtain ⟨k, e⟩ := ε
      by_cases hk : k = k₀
      · subst hk
        rintro _ ⟨s, hs, rfl⟩
        by_cases he : e = e₀
        · subst he
          have h1 := hb'nf 0 ⟨le_rfl, by norm_num⟩ s hs
          rw [KRel.fromEnd_zero, mul_zero] at h1
          show b' k (endParam e, s) ∈ _
          rw [h1]
          exact hG₀.mem_endSegment hb hs
        · obtain rfl : e = !e₀ := by cases e <;> cases e₀ <;> simp at he ⊢
          show b' k (endParam (!e₀), s) ∈ _
          rw [hother s hs]
          exact ⟨s, hs, rfl⟩
      · unfold endSegment
        rw [hb'oth k hk]
    · rcases Finset.mem_insert.1 hε with rfl | hεT
      · exact hb'nf t ht s hs
      · by_cases hk : ε.1 = k₀
        · -- the strand at the other end of the rectangle `k₀` is far from the end `e₀`
          have hne : ε ≠ (k₀, e₀) := fun h => hε₀ (h ▸ hεT)
          have he : ε.2 = !e₀ := by
            obtain ⟨k, e⟩ := ε
            simp only at hk
            subst hk
            cases e <;> cases e₀ <;> simp at hne ⊢
          have ht1 : (8 * ρ * t, s) ∈ bandRect :=
            ⟨⟨by have := ht.1; positivity, by nlinarith [ht.1, ht.2]⟩, hs⟩
          have hpR : (KRel.fromEnd ε.2 t, s) ∈ bandRect :=
            ⟨KRel.fromEnd_mem_Icc _ ⟨ht.1, ht.2.trans (by norm_num)⟩, hs⟩
          have hval := hbnf ε hεT t ht s hs
          rw [hk] at hval ⊢
          rw [hb'far _ hpR ?_ ?_, hval]
          · rw [he, KRel.fromEnd_not, KRel.fromEnd_fromEnd]
            linarith [ht.2]
          · rw [hval]
            exact fun h => (Set.disjoint_left.1 (hdisj ε (Finset.mem_insert_of_mem hεT) _
              (Finset.mem_insert_self _ _) hne)) (mem_image_of_mem _ ht1) h
        · rw [hb'oth _ hk]
          exact hbnf ε hεT t ht s hs

end Skein
