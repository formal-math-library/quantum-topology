/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CollarSides
import Canon.Lemmas.Skein.Cut.CollarTransition
import Canon.Lemmas.Skein.Cut.CollarNoTouch
import Canon.Lemmas.Skein.Cut.CollarChart
import Canon.Lemmas.Skein.Cut.StraightDefs
import Canon.Lemmas.Skein.Wall.Reparam

/-!
# The collar of a segment over the wall

Let a tangle of the cut surface sweep out the preimage of a tangle of the glued surface.  An end
of the tangle upstairs over the wall has a partner, another end with the same image, and the two
half bands at these ends fit to one smooth band: they are the two halves of a collar of the
common segment in the tangle downstairs, and the lengthwise curves of the collar cross the wall
at the segment.

## Main results

* `Skein.IsTangleParam.isEndStrand_endPart`: the part of a rectangle at an end is a strand of
  the rectangle which leaves this end.
* `Skein.IsWallCut.exists_collar`: the collar.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

namespace Skein

universe u

variable {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {o : Manifold.Orientation (𝓡∂ 2) S}
  {j : S₁ → S} {W : Set S}

omit [IsManifold (𝓡∂ 2) ∞ S₁] in
/-- The part of a rectangle of a tangle at an end, shorter than the rectangle, is a strand of
the rectangle which leaves this end. -/
theorem IsTangleParam.isEndStrand_endPart [T2Space S₁] {n₁ m₁ : ℕ}
    {c₁ : Fin n₁ → ℝ × ℝ → S₁ × ℝ} {a₁ : Fin m₁ → ℝ × ℝ → S₁ × ℝ}
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) c₁ a₁) (k : Fin m₁) (e : Bool) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) : IsEndStrand a₁ k e fun p => a₁ k (endPart e c p) := by
  have hmem : ∀ {r : ℝ × ℝ}, r ∈ bandRect → endPart e c r ∈ bandRect := fun hr =>
    endPart_mem_bandRect e hc0.le hc1.le hr
  refine ⟨h₁.contMDiffOn_endPart k e hc0.le hc1.le, fun p hp q hq hpq =>
    endPart_injective e hc0.ne' (h₁.1.2.2.2.1 k k _ (hmem hp) _ (hmem hq) hpq).2,
    fun p hp => h₁.injective_mfderivWithin_endPart k e hc0 hc1.le hp, ?_,
    fun p hp => h₁.endPart_mem_boundary_iff k e hc0 hc1 hp, ?_, fun p hp hp0 hp1 => ?_,
    ⟨0, ⟨by norm_num, by norm_num⟩, by simp [endPart]⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hmem hp, rfl⟩
  · have h := h₁.2.2.1 k _ (endParam_mem e)
    simpa [endPart, KRel.fromEnd_zero] using h
  · -- the rest of the rectangle is compact and misses the point
    set R : Set (ℝ × ℝ) := {q | q ∈ bandRect ∧ c ≤ KRel.fromEnd e q.1} with hR
    have hRc : IsCompact R := by
      refine isCompact_bandRect.of_isClosed_subset ?_ fun q hq => hq.1
      exact isCompact_bandRect.isClosed.inter (isClosed_le continuous_const
        ((KRel.continuous_fromEnd e).comp continuous_fst))
    have hC : IsClosed (a₁ k '' R) :=
      (hRc.image_of_continuousOn ((h₁.1.2.1 k).continuousOn.mono fun q hq => hq.1)).isClosed
    refine ⟨(a₁ k '' R)ᶜ, hC.isOpen_compl.mem_nhds ?_, ?_⟩
    · rintro ⟨q, hq, hqp⟩
      have h1 := (h₁.1.2.2.2.1 k k _ hq.1 _ (hmem hp) hqp).2
      have h2 : KRel.fromEnd e q.1 = c * p.1 := by
        rw [h1]
        exact KRel.fromEnd_fromEnd e _
      have h3 := hq.2
      rw [h2] at h3
      nlinarith
    · rintro _ ⟨hx, q, hq, rfl⟩
      have hlt : KRel.fromEnd e q.1 < c := by
        by_contra hle
        exact hx ⟨q, ⟨hq, not_lt.1 hle⟩, rfl⟩
      have h0 := (KRel.fromEnd_mem_Icc e hq.1).1
      refine ⟨(KRel.fromEnd e q.1 / c, q.2), ⟨⟨div_nonneg h0 hc0.le,
        (div_le_one hc0).2 hlt.le⟩, hq.2⟩, ?_⟩
      change a₁ k (KRel.fromEnd e (c * (KRel.fromEnd e q.1 / c)), q.2) = a₁ k q
      rw [mul_div_cancel₀ _ hc0.ne', KRel.fromEnd_fromEnd]

/-- **The collar of a segment over the wall.**  Let the tangle `(c₁, a₁)` of the cut surface
sweep out the preimage of the tangle `(cl₀, a₀)` of the glued surface, and let the end `e` of
the rectangle `a₁ k` lie over the wall.  Then there are another end `(k', e')` and a collar `Q`
of the common image of the two ends in the tangle of the glued surface, smooth on the square
`[-1, 1]²`, whose half `y ≤ 0` is the image of a strand `F` of `a₁ k` at `e` and whose half
`y ≥ 0` is the image of a strand `F'` of `a₁ k'` at `e'`; the curves `y ↦ Q (y, s)` cross the
wall at `y = 0`. -/
theorem IsWallCut.exists_collar [T2Space S₁] (h : IsWallCut o₁ o j W) {n₁ m₁ n₀ m₀ : ℕ}
    {c₁ : Fin n₁ → ℝ × ℝ → S₁ × ℝ} {a₁ : Fin m₁ → ℝ × ℝ → S₁ × ℝ}
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) c₁ a₁)
    {cl₀ : Fin n₀ → ℝ × ℝ → S × ℝ} {a₀ : Fin m₀ → ℝ × ℝ → S × ℝ}
    (h₀ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) cl₀ a₀)
    (hset : bandSystemSet c₁ a₁ = Prod.map j id ⁻¹' bandSystemSet cl₀ a₀)
    (k : Fin m₁) (e : Bool) (hk : j (a₁ k (KRel.fromEnd e 0, 0)).1 ∈ W) :
    ∃ (k' : Fin m₁) (e' : Bool) (Q : ℝ × ℝ → S × ℝ) (F F' : ℝ × ℝ → S₁ × ℝ),
      (k', e') ≠ (k, e) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Q (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
      IsEndStrand a₁ k e F ∧ IsEndStrand a₁ k' e' F' ∧
      (∀ p ∈ bandRect, Prod.map j id (F p) = Q (-p.1, p.2)) ∧
      (∀ p ∈ bandRect, Prod.map j id (F' p) = Q (p.1, p.2)) ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, IsCrossingAtB W (fun y => (Q (y, s)).1) 0 := by
  have hj := h.isCutMap
  have hT2 : T2Space S := hj.t2Space
  have hkx : j (a₁ k (endParam e, 0)).1 ∈ W := by rwa [← KRel.fromEnd_zero]
  -- the partner of the end
  obtain ⟨⟨k', e'⟩, hne', hjx', hseg, hN⟩ := h.exists_partner_endSegment h₁ hset (k, e) hkx
  simp only at hne' hjx' hN
  have hne : (k', e') ≠ (k, e) := fun heq => hne' (by rw [Prod.mk.injEq] at heq; rw [heq.1, heq.2])
  have hk' : j (a₁ k' (KRel.fromEnd e' 0, 0)).1 ∈ W := by
    rw [KRel.fromEnd_zero, hjx']
    exact hkx
  have h3 : (0 : ℝ) < 1 / 3 := by norm_num
  have h3' : (1 / 3 : ℝ) < 1 := by norm_num
  -- the thirds of the two rectangles at the two ends
  set A : ℝ × ℝ → S × ℝ := fun p => Prod.map j id (a₁ k (endPart e (1 / 3) p)) with hA
  set A' : ℝ × ℝ → S × ℝ := fun p => Prod.map j id (a₁ k' (endPart e' (1 / 3) p)) with hA'
  have hthird : ∀ (e : Bool) (p : ℝ × ℝ), (KRel.fromEnd e (p.1 / 3), p.2) = endPart e (1 / 3) p :=
    fun e p => by
      simp only [endPart]
      congr 2
      ring
  have hA0 : ∀ s : ℝ, A (0, s) = Prod.map j id (a₁ k (endParam e, s)) := fun s => by
    simp [hA, endPart, KRel.fromEnd_zero]
  have hA'0 : ∀ s : ℝ, A' (0, s) = Prod.map j id (a₁ k' (endParam e', s)) := fun s => by
    simp [hA', endPart, KRel.fromEnd_zero]
  have hAinj : InjOn A bandRect := hj.injOn_prodMap_endPart h₁ k e h3 h3'
  have hA'inj : InjOn A' bandRect := hj.injOn_prodMap_endPart h₁ k' e' h3 h3'
  have hmeet : ∀ p ∈ bandRect, ∀ p' ∈ bandRect, A p = A' p' → p.1 = 0 ∧ p'.1 = 0 :=
    fun p hp p' hp' hpp => hj.prodMap_endPart_eq h₁ hne h3 h3 (by norm_num) hp hp' hpp
  have hAwall : ∀ p ∈ bandRect, ((A p).1 ∈ W ↔ p.1 = 0) := fun p hp =>
    hj.prodMap_endPart_mem_wall_iff h₁ k e hk h3 h3' hp
  have hA'wall : ∀ p ∈ bandRect, ((A' p).1 ∈ W ↔ p.1 = 0) := fun p hp =>
    hj.prodMap_endPart_mem_wall_iff h₁ k' e' hk' h3 h3' hp
  -- the common segment
  have hsegA : ∀ s ∈ Icc (-1 : ℝ) 1, ∃ s' ∈ Icc (-1 : ℝ) 1, A' (0, s') = A (0, s) := by
    intro s hs
    have h1 : A (0, s) ∈ Prod.map j id '' endSegment a₁ (k', e') := by
      rw [hseg, hA0]
      exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    obtain ⟨_, ⟨s', hs', rfl⟩, h2⟩ := h1
    exact ⟨s', hs', by rw [hA'0]; exact h2⟩
  have hsegA' : ∀ s' ∈ Icc (-1 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1, A (0, s) = A' (0, s') := by
    intro s' hs'
    have h1 : A' (0, s') ∈ Prod.map j id '' endSegment a₁ (k, e) := by
      rw [← hseg, hA'0]
      exact ⟨_, ⟨s', hs', rfl⟩, rfl⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, h2⟩ := h1
    exact ⟨s, hs, by rw [hA0]; exact h2⟩
  have hH : StrictMonoOn (fun s => (A (0, s)).2) (Icc (-1 : ℝ) 1) := by
    have := h₁.2.2.1 k _ (endParam_mem e)
    simpa [hA0] using this
  have hH' : StrictMonoOn (fun s => (A' (0, s)).2) (Icc (-1 : ℝ) 1) := by
    have := h₁.2.2.1 k' _ (endParam_mem e')
    simpa [hA'0] using this
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h1m : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hint : ∀ s ∈ Ioo (-1 : ℝ) 1, ∃ s' ∈ Ioo (-1 : ℝ) 1, A (0, s) = A' (0, s') := by
    intro s hs
    obtain ⟨s', hs', hss'⟩ := hsegA s (Ioo_subset_Icc_self hs)
    refine ⟨s', ⟨lt_of_le_of_ne hs'.1 ?_, lt_of_le_of_ne hs'.2 ?_⟩, hss'.symm⟩
    · rintro rfl
      obtain ⟨s₁, hs₁, h1⟩ := hsegA (-1) hm1
      have h2 : (A' (0, -1)).2 ≤ (A' (0, s₁)).2 := hH'.monotoneOn hm1 hs₁ hs₁.1
      have h4 : (A (0, -1)).2 < (A (0, s)).2 := hH hm1 (Ioo_subset_Icc_self hs) hs.1
      rw [h1, hss'] at h2
      exact absurd h2 (not_le.2 h4)
    · rintro rfl
      obtain ⟨s₁, hs₁, h1⟩ := hsegA 1 h1m
      have h2 : (A' (0, s₁)).2 ≤ (A' (0, 1)).2 := hH'.monotoneOn hs₁ h1m hs₁.2
      have h4 : (A (0, s)).2 < (A (0, 1)).2 := hH (Ioo_subset_Icc_self hs) h1m hs.2
      rw [h1, hss'] at h2
      exact absurd h2 (not_le.2 h4)
  -- the band chart of the band through the segment, and the two transitions
  have hseg' : (fun s => Prod.map j id (a₁ k' (KRel.fromEnd e' 0, s))) '' Icc (-1 : ℝ) 1 =
      (fun s => Prod.map j id (a₁ k (KRel.fromEnd e 0, s))) '' Icc (-1 : ℝ) 1 := by
    have := hseg
    simp only [endSegment, image_image] at this
    simpa only [KRel.fromEnd_zero] using this
  obtain ⟨b, θ, θ', hb, hθ₀, hθ₀', hcompat⟩ := h.exists_isBandChart h₁ h₀ hset k k' e e' hk hseg'
  have hθ : IsBandTransition b A θ := by
    have : (fun p : ℝ × ℝ => Prod.map j id (a₁ k (KRel.fromEnd e (p.1 / 3), p.2))) = A :=
      funext fun p => by rw [hthird]
    rwa [this] at hθ₀
  have hθ' : IsBandTransition b A' θ' := by
    have : (fun p : ℝ × ℝ => Prod.map j id (a₁ k' (KRel.fromEnd e' (p.1 / 3), p.2))) = A' :=
      funext fun p => by rw [hthird]
    rwa [this] at hθ₀'
  have hmeetθ : ∀ p ∈ bandRect, ∀ p' ∈ bandRect, θ p = θ' p' → p.1 = 0 ∧ p'.1 = 0 :=
    fun p hp p' hp' hpp => hmeet p hp p' hp' (by
      rw [← hθ.apply_eq p hp, ← hθ'.apply_eq p' hp', hpp])
  -- the end curve meets the edges of the strip only in its end points
  have hlt : ∀ s ∈ Ioo (-1 : ℝ) 1, |(θ (0, s)).2| < 1 := by
    intro s hs
    obtain ⟨s', hs', hss'⟩ := hint s hs
    refine abs_snd_lt_one_of_meet hθ.contDiffOn hθ'.contDiffOn hθ.injective_fderivWithin
      hθ'.injective_fderivWithin hθ.abs_snd_le hθ'.abs_snd_le hmeetθ hs hs'
      (hcompat s (Ioo_subset_Icc_self hs) s' (Ioo_subset_Icc_self hs') ?_)
    rw [KRel.fromEnd_zero, KRel.fromEnd_zero, ← hA0, ← hA'0]
    exact hss'
  -- a neighbourhood of the segment in which the tangle is the two thirds
  obtain ⟨N, hNo, hVN, hNB⟩ := hN (1 / 3) h3
  have hfN : ∀ s ∈ Icc (-1 : ℝ) 1, A (0, s) ∈ N := fun s hs => by
    rw [hA0]
    exact hVN ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  have hNB' : ∀ q ∈ N ∩ bandSystemSet cl₀ a₀, q ∈ A '' bandRect ∨ q ∈ A' '' bandRect := by
    intro q hq
    obtain ⟨t, ht, s, hs, hts⟩ := hNB q hq
    have hmem : ((3 * t, s) : ℝ × ℝ) ∈ bandRect :=
      ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hs⟩
    have hpar : ∀ e : Bool, endPart e (1 / 3) (3 * t, s) = (KRel.fromEnd e t, s) := fun e => by
      simp only [endPart]
      congr 2
      ring
    rcases hts with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inl ⟨(3 * t, s), hmem, by simp only [hA, hpar]⟩
    · exact Or.inr ⟨(3 * t, s), hmem, by simp only [hA', hpar]⟩
  -- the collar
  obtain ⟨Q, η, hη0, hη1, hQs, hQd, hQi, hQB, hQA, hQmiss, hQopen⟩ :=
    hb.exists_collar hθ hAinj hlt hNo hfN
  have hsub : bandRect ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun p hp =>
    ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2⟩
  have hQ0 : ∀ s ∈ Icc (-1 : ℝ) 1, Q (0, s) = A (0, s) := fun s hs => by
    have := hQA (0, s) ⟨⟨le_rfl, zero_le_one⟩, hs⟩
    simpa using this
  have himg : Q '' bandRect ⊆ A' '' bandRect := by
    rintro _ ⟨p, hp, rfl⟩
    rcases hp.1.1.eq_or_lt with h0 | h0
    · obtain ⟨s', hs', h1⟩ := hsegA p.2 hp.2
      refine ⟨(0, s'), ⟨⟨le_rfl, zero_le_one⟩, hs'⟩, ?_⟩
      have hp' : p = (0, p.2) := Prod.ext h0.symm rfl
      rw [h1, hp', hQ0 p.2 hp.2]
    · have hQp := hQB ⟨p, hsub hp, rfl⟩
      rcases hNB' (Q p) ⟨hQp.2, hQp.1⟩ with h1 | h1
      · exact absurd h1 (hQmiss p (hsub hp) h0)
      · exact h1
  -- the half `y ≥ 0` of the collar read in the third of the partner
  obtain ⟨ψ, hψs, hψm, hψ₀⟩ := exists_contDiffOn_rect_transition (hQs.mono hsub)
    (hj.contMDiffOn_prodMap_endPart h₁ k' e' h3.le h3'.le) hA'inj
    (fun q hq => hj.injective_mfderivWithin_prodMap_endPart h₁ k' e' h3 h3'.le hq) himg
  have hψ : ∀ p ∈ bandRect, A' (ψ p) = Q p := hψ₀
  have hψ0 : ∀ p ∈ bandRect, ((ψ p).1 = 0 ↔ p.1 = 0) := by
    intro p hp
    constructor
    · intro h0
      by_contra hp0
      have hpos : 0 < p.1 := lt_of_le_of_ne hp.1.1 (Ne.symm hp0)
      obtain ⟨s, hs, h1⟩ := hsegA' (ψ p).2 (hψm hp).2
      refine hQmiss p (hsub hp) hpos ⟨(0, s), ⟨⟨le_rfl, zero_le_one⟩, hs⟩, ?_⟩
      have h2 : ψ p = (0, (ψ p).2) := Prod.ext h0 rfl
      rw [h1, ← h2, hψ p hp]
    · intro h0
      have hp' : p = (0, p.2) := Prod.ext h0 rfl
      have h1 : (A' (ψ p)).1 ∈ W := by
        rw [hψ p hp, hp', hQ0 p.2 hp.2]
        exact (hAwall (0, p.2) ⟨⟨le_rfl, zero_le_one⟩, hp.2⟩).2 rfl
      exact (hA'wall _ (hψm hp)).1 h1
  -- the two strands
  have hη3 : (0 : ℝ) < η / 3 := by positivity
  have hη3' : η / 3 < 1 := by linarith
  set F : ℝ × ℝ → S₁ × ℝ := fun p => a₁ k (endPart e (η / 3) p) with hF
  set F' : ℝ × ℝ → S₁ × ℝ := fun p => a₁ k' (endPart e' (1 / 3) (ψ p)) with hF'
  have hFQ : ∀ p ∈ bandRect, Prod.map j id (F p) = Q (-p.1, p.2) := by
    intro p hp
    rw [hQA p hp]
    have hpar : endPart e (1 / 3) (η * p.1, p.2) = endPart e (η / 3) p := by
      simp only [endPart]
      congr 2
      ring
    simp only [hA, hF, hpar]
  have hF'Q : ∀ p ∈ bandRect, Prod.map j id (F' p) = Q p := fun p hp => hψ p hp
  have hFstrand : IsEndStrand a₁ k e F := h₁.isEndStrand_endPart k e hη3 hη3'
  have hF'mem : ∀ p ∈ bandRect, endPart e' (1 / 3) (ψ p) ∈ bandRect := fun p hp =>
    endPart_mem_bandRect e' h3.le h3'.le (hψm hp)
  have hF'bd : ∀ p ∈ bandRect,
      (F' p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ) ↔ p.1 = 0) := fun p hp =>
    (h₁.endPart_mem_boundary_iff k' e' h3 h3' (hψm hp)).trans (hψ0 p hp)
  have hF'smooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ F' bandRect :=
    (h₁.contMDiffOn_endPart k' e' h3.le h3'.le).comp hψs.contMDiffOn hψm
  have hF'strand : IsEndStrand a₁ k' e' F' := by
    refine ⟨hF'smooth, ?_, ?_, ?_, hF'bd, ?_, ?_, ?_⟩
    · intro p hp q hq hpq
      have hQpq : Q p = Q q := by rw [← hF'Q p hp, ← hF'Q q hq, hpq]
      exact hQi (hsub hp) (hsub hq) hQpq
    · intro p hp
      have hu := TangleStack.uniqueMDiffOn_bandRect p hp
      have hQp : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Q
          (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p :=
        (hQs p (hsub hp)).mdifferentiableWithinAt (by simp)
      have h1 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Q bandRect p =
          mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Q
            (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p :=
        mfderivWithin_subset hsub hu hQp
      have h2 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Q bandRect p =
          mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
            (Prod.map j (id : ℝ → ℝ) ∘ F') bandRect p :=
        mfderivWithin_congr (fun q hq => (hF'Q q hq).symm) (hF'Q p hp).symm
      have h4 : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Q bandRect p) := by
        rw [h1]
        exact hQd p (hsub hp)
      rw [h2, mfderiv_comp_mfderivWithin p (hj.contMDiff_prodMap.mdifferentiableAt (by simp))
        ((hF'smooth p hp).mdifferentiableWithinAt (by simp)) hu] at h4
      exact Injective.of_comp h4
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hF'mem p hp, rfl⟩
    · have hht : ∀ s ∈ Icc (-1 : ℝ) 1, (F' (0, s)).2 = (A (0, s)).2 := fun s hs => by
        have h1 := hF'Q (0, s) ⟨⟨le_rfl, zero_le_one⟩, hs⟩
        rw [hQ0 s hs] at h1
        exact congrArg (fun z : S × ℝ => z.2) h1
      intro s hs s' hs' hss'
      change (F' (0, s)).2 < (F' (0, s')).2
      rw [hht s hs, hht s' hs']
      exact hH hs hs' hss'
    · intro p hp hp0 hp1
      have hpI : p ∈ Ioo (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨by linarith, hp1⟩, hp.2⟩
      have hU : {q : ℝ × ℝ | 0 < q.1} ∈ 𝓝 p :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds hp0
      obtain ⟨O, hO, hOB⟩ := hQopen p hpI _ hU
      refine ⟨Prod.map j id ⁻¹' O, ?_, ?_⟩
      · refine hj.contMDiff_prodMap.continuous.continuousAt.preimage_mem_nhds ?_
        rw [hF'Q p hp]
        exact hO
      · rintro x ⟨hxO, hxk⟩
        have hxB : Prod.map j id x ∈ bandSystemSet cl₀ a₀ := by
          have hx1 : x ∈ bandSystemSet c₁ a₁ := Or.inr (mem_iUnion.2 ⟨k', hxk⟩)
          rwa [hset] at hx1
        obtain ⟨q, ⟨hq0, hqs⟩, hqx⟩ := hOB ⟨hxO, hxB⟩
        have hq0' : 0 < q.1 := hq0
        have hq : q ∈ bandRect := ⟨⟨hq0'.le, hqs.1.2⟩, hqs.2⟩
        have hnb : F' q ∉ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ) := fun hbd =>
          hq0'.ne' ((hF'bd q hq).1 hbd)
        exact ⟨q, hq, hj.prodMap_eq_of_notMem_boundary ((hF'Q q hq).trans hqx) hnb⟩
    · have h00 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect :=
        ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, by norm_num⟩⟩
      have h0 : (ψ (0, 0)).1 = 0 := (hψ0 _ h00).2 rfl
      refine ⟨(ψ (0, 0)).2, (hψm h00).2, ?_⟩
      simp [hF', endPart, h0]
  -- the lengthwise curves cross the wall
  have hcross : ∀ s ∈ Icc (-1 : ℝ) 1, IsCrossingAtB W (fun y => (Q (y, s)).1) 0 := by
    intro s hs
    obtain ⟨U, hU, φ, hφ, hWU, V, hV, V', hV', hpos, hneg⟩ :=
      h.exists_sides_of_ne hkx hne' hjx'
    have hs0 : ((0 : ℝ), s) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, hs⟩
    have hx : (F (0, s)).1 = (a₁ k (endParam e, 0)).1 := by
      have h1 : F (0, s) = a₁ k (endParam e, s) := by simp [hF, endPart, KRel.fromEnd_zero]
      rw [h1]
      exact (h₁.2.1 k _ (endParam_mem e) s hs).2
    have hx' : (F' (0, s)).1 = (a₁ k' (endParam e', 0)).1 := by
      have h0 : (ψ (0, s)).1 = 0 := (hψ0 _ hs0).2 rfl
      have h1 : F' (0, s) = a₁ k' (endParam e', (ψ (0, s)).2) := by
        simp [hF', endPart, h0, KRel.fromEnd_zero]
      rw [h1]
      exact (h₁.2.1 k' _ (endParam_mem e') _ (hψm hs0).2).2
    have hγ0 : (Q (0, s)).1 = j (a₁ k (endParam e, 0)).1 := by
      have h1 := hFQ (0, s) hs0
      simp only [neg_zero] at h1
      rw [← h1, ← hx]
      rfl
    refine ⟨U, ?_, φ, hφ, hWU, Or.inr ⟨?_, ?_⟩⟩
    · change U ∈ 𝓝 (Q (0, s)).1
      rw [hγ0]
      exact hU
    · -- before the segment: the strand of the given end
      have hmaps : MapsTo (fun τ : ℝ => ((-τ, s) : ℝ × ℝ)) (Icc (-1) 0) bandRect :=
        fun τ hτ => ⟨⟨by linarith [hτ.2], by linarith [hτ.1]⟩, hs⟩
      have hc : ContinuousWithinAt (fun τ : ℝ => (F (-τ, s)).1) (Icc (-1) 0) 0 := by
        have h1 : ContinuousWithinAt F bandRect ((fun τ : ℝ => ((-τ, s) : ℝ × ℝ)) 0) := by
          simpa using hFstrand.contMDiffOn.continuousOn _ hs0
        have h2 : ContinuousWithinAt (fun τ : ℝ => ((-τ, s) : ℝ × ℝ)) (Icc (-1) 0) 0 :=
          (by fun_prop : Continuous fun τ : ℝ => ((-τ, s) : ℝ × ℝ)).continuousWithinAt
        exact continuous_fst.continuousAt.comp_continuousWithinAt
          (ContinuousWithinAt.comp (g := F) (f := fun τ : ℝ => ((-τ, s) : ℝ × ℝ)) h1 h2 hmaps)
      have hmem : Icc (-1 : ℝ) 0 ∈ 𝓝[<] (0 : ℝ) :=
        mem_of_superset (Ioo_mem_nhdsLT (by norm_num)) Ioo_subset_Icc_self
      have hev : ∀ᶠ τ in 𝓝[<] (0 : ℝ), (F (-τ, s)).1 ∈ V := by
        have h5 : Tendsto (fun τ : ℝ => (F (-τ, s)).1) (𝓝[Icc (-1) 0] 0)
            (𝓝 (a₁ k (endParam e, 0)).1) := by
          have h6 := hc.tendsto
          simpa [hx] using h6
        exact (h5.mono_left (nhdsWithin_le_of_mem hmem)).eventually hV
      filter_upwards [hev, Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with τ hτV hτ
      have hτm : ((-τ, s) : ℝ × ℝ) ∈ bandRect := hmaps (Ioo_subset_Icc_self hτ)
      have hnb : (F (-τ, s)).1 ∉ (𝓡∂ 2).boundary S₁ := fun hbd => by
        have h7 := (hFstrand.mem_boundary_iff _ hτm).1
          (TangleStack.mem_boundary_prod_real_iff.2 hbd)
        have h8 : -τ = 0 := h7
        linarith [hτ.2]
      have hQτ : (Q (τ, s)).1 = j (F (-τ, s)).1 := by
        have h9 := hFQ (-τ, s) hτm
        simp only [neg_neg] at h9
        rw [← h9]
        rfl
      change 0 < φ (Q (τ, s)).1
      rw [hQτ]
      exact (hpos _ hτV hnb).2
    · -- after the segment: the strand of the partner
      have hmaps : MapsTo (fun τ : ℝ => ((τ, s) : ℝ × ℝ)) (Icc 0 1) bandRect :=
        fun τ hτ => ⟨hτ, hs⟩
      have hc : ContinuousWithinAt (fun τ : ℝ => (F' (τ, s)).1) (Icc 0 1) 0 := by
        have h1 : ContinuousWithinAt F' bandRect ((fun τ : ℝ => ((τ, s) : ℝ × ℝ)) 0) :=
          hF'smooth.continuousOn _ hs0
        have h2 : ContinuousWithinAt (fun τ : ℝ => ((τ, s) : ℝ × ℝ)) (Icc 0 1) 0 :=
          (by fun_prop : Continuous fun τ : ℝ => ((τ, s) : ℝ × ℝ)).continuousWithinAt
        exact continuous_fst.continuousAt.comp_continuousWithinAt
          (ContinuousWithinAt.comp (g := F') (f := fun τ : ℝ => ((τ, s) : ℝ × ℝ)) h1 h2 hmaps)
      have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
        mem_of_superset (Ioo_mem_nhdsGT (by norm_num)) Ioo_subset_Icc_self
      have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), (F' (τ, s)).1 ∈ V' := by
        have h5 : Tendsto (fun τ : ℝ => (F' (τ, s)).1) (𝓝[Icc 0 1] 0)
            (𝓝 (a₁ k' (endParam e', 0)).1) := by
          have h6 := hc.tendsto
          simpa [hx'] using h6
        exact (h5.mono_left (nhdsWithin_le_of_mem hmem)).eventually hV'
      filter_upwards [hev, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with τ hτV hτ
      have hτm : ((τ, s) : ℝ × ℝ) ∈ bandRect := hmaps (Ioo_subset_Icc_self hτ)
      have hnb : (F' (τ, s)).1 ∉ (𝓡∂ 2).boundary S₁ := fun hbd => by
        have h7 := (hF'bd _ hτm).1 (TangleStack.mem_boundary_prod_real_iff.2 hbd)
        have h8 : τ = 0 := h7
        linarith [hτ.1]
      have hQτ : (Q (τ, s)).1 = j (F' (τ, s)).1 := by
        rw [← hF'Q (τ, s) hτm]
        rfl
      change φ (Q (τ, s)).1 < 0
      rw [hQτ]
      exact (hneg _ hτV hnb).2
  exact ⟨k', e', Q, F, F', hne, hQs, hFstrand, hF'strand, hFQ, hF'Q, hcross⟩

end Skein
