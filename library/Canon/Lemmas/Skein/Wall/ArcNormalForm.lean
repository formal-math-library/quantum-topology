/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.ArcReparam
import Canon.Lemmas.Skein.Wall.RectConjugation

/-!
# Normal form of a rectangle of a boundary tangle along a strand

Let `F` be an embedded rectangle, a *strand*, inside the rectangle `a j` of a boundary tangle,
which meets the boundary exactly in its end `t = 0`, this end lying in the end `t = 0` of `a j`.
The strand read in the parameters of the rectangle is the transition
`Skein.rectTransition (a j) F`, an embedding of the rectangle `[0, 1] × [-1, 1]` into itself
which maps the end `t = 0` into the end `t = 0`
(`Skein.IsTangleParam.rectTransition_strand_end`), upwards
(`Skein.IsTangleParam.strictMonoOn_rectTransition_strand`), and does not reach the end `t = 1`
(`Skein.IsTangleParam.rectTransition_strand_fst_lt`).  The normal form of such an embedding
(`Skein.exists_rect_normalForm`) gives a reparametrisation of the rectangle `a j` which is the
strand near the end (`Skein.IsTangleParam.exists_arc_normalForm`).
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-! ### The transition from a strand inside a rectangle of a boundary tangle -/

section Strand

variable (hp : IsTangleParam I X c a) (j : Fin m) {F : ℝ × ℝ → S × ℝ}
  (hFsub : F '' bandRect ⊆ a j '' bandRect)
  (hFbd : ∀ p ∈ bandRect, (F p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ p.1 = 0))

include hp hFsub hFbd

/-- The transition from a strand which meets the boundary exactly in its end `t = 0` reaches the
ends of the rectangle only from that end. -/
theorem IsTangleParam.rectTransition_strand_fst {p : ℝ × ℝ} (hpR : p ∈ bandRect)
    (h : (rectTransition (a j) F p).1 = 0 ∨ (rectTransition (a j) F p).1 = 1) : p.1 = 0 := by
  rw [← hp.1.2.2.2.2.1 j _ (rectTransition_mem hFsub hpR), apply_rectTransition hFsub hpR] at h
  exact (hFbd p hpR).1 h

variable [T2Space S] (hF : ContinuousOn F bandRect)
  (hF0 : ∃ s ∈ Icc (-1 : ℝ) 1, F (0, 0) = a j (0, s))

include hF hF0

/-- The transition from a strand maps its end `t = 0` into the end `t = 0` of the rectangle. -/
theorem IsTangleParam.rectTransition_strand_end {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    (rectTransition (a j) F (0, s)).1 = 0 := by
  set θ := rectTransition (a j) F with hθ
  have hmem : ∀ x ∈ Icc (-1 : ℝ) 1, ((0, x) : ℝ × ℝ) ∈ bandRect := fun x hx =>
    ⟨⟨le_rfl, zero_le_one⟩, hx⟩
  have hval : ∀ x ∈ Icc (-1 : ℝ) 1, (θ (0, x)).1 = 0 ∨ (θ (0, x)).1 = 1 := fun x hx => by
    rw [← hp.1.2.2.2.2.1 j _ (rectTransition_mem hFsub (hmem x hx)),
      apply_rectTransition hFsub (hmem x hx)]
    exact (hFbd _ (hmem x hx)).2 rfl
  have hcont : ContinuousOn (fun x : ℝ => (θ (0, x)).1) (Icc (-1 : ℝ) 1) :=
    continuous_fst.comp_continuousOn
      ((Skein.continuousOn_rectTransition hF (hp.1.2.1 j).continuousOn (hp.injOn_arc j)
        hFsub).comp (by fun_prop : Continuous fun x : ℝ => ((0, x) : ℝ × ℝ)).continuousOn hmem)
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have h00 : (θ (0, 0)).1 = 0 := by
    obtain ⟨s₀, hs₀, h1⟩ := hF0
    rw [hθ, rectTransition_eq (hp.injOn_arc j) (hmem s₀ hs₀) h1.symm]
  by_contra hne
  have h1 : (θ (0, s)).1 = 1 := (hval s hs).resolve_left hne
  have hsub : uIcc 0 s ⊆ Icc (-1 : ℝ) 1 := uIcc_subset_Icc h0 hs
  have hmid : (1 / 2 : ℝ) ∈ uIcc (θ (0, 0)).1 (θ (0, s)).1 := by
    rw [h00, h1, mem_uIcc]
    norm_num
  obtain ⟨x, hx, hx2⟩ := intermediate_value_uIcc (hcont.mono hsub) hmid
  rcases hval x (hsub hx) with h2 | h2 <;>
  · simp only at hx2
    rw [h2] at hx2
    norm_num at hx2

/-- The transition from a strand does not reach the end `t = 1` of the rectangle. -/
theorem IsTangleParam.rectTransition_strand_fst_lt {p : ℝ × ℝ} (hpR : p ∈ bandRect) :
    (rectTransition (a j) F p).1 < 1 := by
  refine lt_of_le_of_ne (rectTransition_mem hFsub hpR).1.2 fun h1 => ?_
  have h2 : p = (0, p.2) :=
    Prod.ext (hp.rectTransition_strand_fst j hFsub hFbd hpR (Or.inr h1)) rfl
  rw [h2] at h1
  exact one_ne_zero (h1.symm.trans (hp.rectTransition_strand_end j hFsub hFbd hF hF0 hpR.2))

/-- The transition from a strand whose end `t = 0` is run through upwards runs through the end
`t = 0` of the rectangle upwards. -/
theorem IsTangleParam.strictMonoOn_rectTransition_strand
    (hFmono : StrictMonoOn (fun s => (F (0, s)).2) (Icc (-1) 1)) :
    StrictMonoOn (fun s => (rectTransition (a j) F (0, s)).2) (Icc (-1 : ℝ) 1) := by
  set θ := rectTransition (a j) F with hθ
  have hmem : ∀ x ∈ Icc (-1 : ℝ) 1, ((0, x) : ℝ × ℝ) ∈ bandRect := fun x hx =>
    ⟨⟨le_rfl, zero_le_one⟩, hx⟩
  have hrepr : ∀ s ∈ Icc (-1 : ℝ) 1, F (0, s) = a j (0, (θ (0, s)).2) := by
    intro s hs
    have h2 : θ (0, s) = (0, (θ (0, s)).2) :=
      Prod.ext (hp.rectTransition_strand_end j hFsub hFbd hF hF0 hs) rfl
    rw [← h2]
    exact (apply_rectTransition hFsub (hmem s hs)).symm
  intro s₁ hs₁ s₂ hs₂ hlt
  have h1 : (F (0, s₁)).2 < (F (0, s₂)).2 := hFmono hs₁ hs₂ hlt
  rw [hrepr s₁ hs₁, hrepr s₂ hs₂] at h1
  exact ((hp.2.2.1 j 0 (mem_insert _ _)).lt_iff_lt (rectTransition_mem hFsub (hmem s₁ hs₁)).2
    (rectTransition_mem hFsub (hmem s₂ hs₂)).2).1 h1

end Strand

/-- **Normal form of a rectangle of a boundary tangle along a strand.**  Let `F` be an embedded
rectangle (a *strand*) inside the rectangle `a j` of a boundary tangle, which meets the boundary
exactly in its end `t = 0`, this end lying in the end `t = 0` of `a j` and being run through
upwards, and which is a neighbourhood in `a j` of its points with `0 < t < 1`.  Then for
`1/8 ≤ ρ < 1` the rectangle `a j` can be reparametrised, the other bands, the set of the
rectangle and the ends being kept, such that `a' j (t, s) = F (8 ρ t, s)` for `t ≤ 1/8`; the
points `a j p` with `p.1 ≥ 1/2` outside the strand keep their parameters. -/
theorem IsTangleParam.exists_arc_normalForm [T2Space S] [IsManifold I ∞ S]
    (hp : IsTangleParam I X c a) (j : Fin m) {F : ℝ × ℝ → S × ℝ}
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ F bandRect) (hFinj : InjOn F bandRect)
    (hFd : ∀ p ∈ bandRect,
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) F bandRect p))
    (hFsub : F '' bandRect ⊆ a j '' bandRect)
    (hFbd : ∀ p ∈ bandRect, (F p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ p.1 = 0))
    (hF0 : ∃ s ∈ Icc (-1 : ℝ) 1, F (0, 0) = a j (0, s))
    (hFmono : StrictMonoOn (fun s => (F (0, s)).2) (Icc (-1) 1))
    (hFopen : ∀ p ∈ bandRect, 0 < p.1 → p.1 < 1 →
      ∃ V ∈ 𝓝 (F p), V ∩ a j '' bandRect ⊆ F '' bandRect)
    {ρ : ℝ} (hρ : 1 / 8 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ a' : Fin m → ℝ × ℝ → S × ℝ, IsTangleParam I X c a' ∧
      bandSystemSet c a' = bandSystemSet c a ∧
      (∀ {L : Type*} (σ : Fin m → Bool → L), bandEnds a' σ = bandEnds a σ) ∧
      (∀ j', j' ≠ j → a' j' = a j') ∧ a' j '' bandRect = a j '' bandRect ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 8), ∀ s ∈ Icc (-1 : ℝ) 1, a' j (t, s) = F (8 * ρ * t, s)) ∧
      ∀ p ∈ bandRect, 1 / 2 ≤ p.1 → a j p ∉ F '' bandRect → a' j p = a j p := by
  classical
  -- the strand read in the parameters of the rectangle
  set θ := rectTransition (a j) F with hθ
  have haj : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (a j) bandRect := hp.1.2.1 j
  have hθmem : MapsTo θ bandRect bandRect := fun p hpR => rectTransition_mem hFsub hpR
  have hθa : ∀ p ∈ bandRect, a j (θ p) = F p := fun p hpR => apply_rectTransition hFsub hpR
  have hθinj : InjOn θ bandRect := fun p hpR q hqR h =>
    hFinj hpR hqR (by rw [← hθa p hpR, ← hθa q hqR, h])
  have hθlt : ∀ p ∈ bandRect, (θ p).1 < 1 := fun p hpR =>
    hp.rectTransition_strand_fst_lt j hFsub hFbd hF.continuousOn hF0 hpR
  have hθopen : ∀ p ∈ bandRect, 0 < p.1 → p.1 < 1 → θ '' bandRect ∈ 𝓝[bandRect] (θ p) := by
    intro p hpR h0 h1
    obtain ⟨V, hV, hVsub⟩ := hFopen p hpR h0 h1
    have h2 : a j ⁻¹' V ∈ 𝓝[bandRect] (θ p) :=
      (haj.continuousOn (θ p) (hθmem hpR)).preimage_mem_nhdsWithin (by rwa [hθa p hpR])
    filter_upwards [h2, self_mem_nhdsWithin] with q hqV hqR
    obtain ⟨r, hr, hrq⟩ := hVsub ⟨hqV, mem_image_of_mem _ hqR⟩
    exact ⟨r, hr, rectTransition_eq (hp.injOn_arc j) hqR hrq.symm⟩
  obtain ⟨Θ, hΘ, hΘbij, hΘder, hΘθ, hΘid, hΘend⟩ := exists_rect_normalForm
    (Skein.contDiffOn_rectTransition hF haj (hp.injOn_arc j) hFsub (hp.1.2.2.1 j)) hθmem hθinj
    (fun p hpR => Skein.injective_fderivWithin_rectTransition hF haj (hp.injOn_arc j) hFsub
      (hp.1.2.2.1 j) hpR (hFd p hpR))
    (fun s hs => hp.rectTransition_strand_end j hFsub hFbd hF.continuousOn hF0 hs)
    (hp.strictMonoOn_rectTransition_strand j hFsub hFbd hF.continuousOn hF0 hFmono)
    hθlt hθopen hρ hρ1
  -- reparametrise the rectangle `j` by `Θ` and keep the others
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 8) := ⟨le_rfl, by norm_num⟩
  have hΘmono : ∀ t ∈ ({0, 1} : Set ℝ), StrictMonoOn (fun s => (Θ (t, s)).2) (Icc (-1) 1) := by
    rintro t (rfl | rfl)
    · refine (hp.strictMonoOn_rectTransition_strand j hFsub hFbd hF.continuousOn hF0
        hFmono).congr fun s hs => ?_
      show (θ (0, s)).2 = (Θ (0, s)).2
      rw [hΘθ 0 h0mem s hs, mul_zero]
    · refine (strictMonoOn_id (α := ℝ)).congr fun s hs => ?_
      have hmem : ((1, s) : ℝ × ℝ) ∈ bandRect := ⟨⟨zero_le_one, le_rfl⟩, hs⟩
      have hnot : ((1, s) : ℝ × ℝ) ∉ θ '' bandRect := by
        rintro ⟨q, hq, hq1⟩
        have := hθlt q hq
        rw [hq1] at this
        exact lt_irrefl _ this
      show s = (Θ (1, s)).2
      rw [hΘid _ hmem (by norm_num) hnot]
  obtain ⟨h1, h2, h3⟩ := hp.comp_arc (Θ := Function.update (fun _ => id) j Θ)
    (fun j' => by
      rcases eq_or_ne j' j with rfl | hj
      · rw [update_self]
        exact hΘ
      · rw [update_of_ne hj]
        exact contDiffOn_id)
    (fun j' => by
      rcases eq_or_ne j' j with rfl | hj
      · rw [update_self]
        exact hΘbij
      · rw [update_of_ne hj]
        exact bijOn_id _)
    (fun j' p hpR => by
      rcases eq_or_ne j' j with rfl | hj
      · rw [update_self]
        exact hΘder p hpR
      · rw [update_of_ne hj, fderivWithin_id (uniqueDiffOn_bandRect p hpR)]
        exact injective_id)
    (fun j' p hpR => by
      rcases eq_or_ne j' j with rfl | hj
      · rw [update_self]
        exact hΘend p hpR
      · rw [update_of_ne hj]
        exact ⟨Iff.rfl, Iff.rfl⟩)
    (fun j' t ht => by
      rcases eq_or_ne j' j with rfl | hj
      · rw [update_self]
        exact hΘmono t ht
      · rw [update_of_ne hj]
        exact strictMonoOn_id)
  refine ⟨fun j' => a j' ∘ Function.update (fun _ => id) j Θ j', h1, h2, h3, fun j' hj => ?_, ?_,
    fun t ht s hs => ?_, fun p hpR hp2 hpF => ?_⟩
  · simp only [update_of_ne hj, comp_id]
  · simp only [update_self]
    rw [image_comp, hΘbij.image_eq]
  · have hmem : ((8 * ρ * t, s) : ℝ × ℝ) ∈ bandRect := by
      refine ⟨⟨by nlinarith [ht.1], by nlinarith [ht.1, ht.2]⟩, hs⟩
    simp only [update_self, comp_apply]
    rw [hΘθ t ht s hs, hθa _ hmem]
  · have hnot : p ∉ θ '' bandRect := by
      rintro ⟨q, hq, rfl⟩
      exact hpF ⟨q, hq, (hθa q hq).symm⟩
    simp only [update_self, comp_apply]
    rw [hΘid p hpR hp2 hnot]

end Skein
