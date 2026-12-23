/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.Lift
import Canon.Lemmas.Skein.Cut.StrandNormal

/-!
# The pieces of a tangle with a lift are a matched system of cut bands

Let `j : S₁ → S` cut the surface `S` along the wall `W`, and let the preimage of a set `B` of
`S × ℝ` be a boundary tangle of the cut surface.  If the two ends of the tangle at every
segment over the wall have strands which are the two halves of a smooth collar of the segment
(`Skein.IsEndCollar`), the tangle has a parametrisation whose rectangles, pushed down to
`S × ℝ`, are a matched system of bands cut along the wall (`Skein.IsMatchedCutBandSystem`)
which sweeps out `B`.

## Main definitions

* `Skein.IsEndCollar j W a ε ε' Q F F'`: the strands `F` and `F'` at the ends `ε` and `ε'` of a
  tangle of the cut surface are the two halves of the collar `Q`, which crosses the wall.

## Main statements

* `Skein.IsCrossingAtB.comp_mul`: a crossing after a linear change of the parameter.
* `Skein.IsCutMap.isBandFamily_prodMap`: the images of the closed bands of the cut surface.
* `Skein.IsCutMap.isMatchedCutBandSystem_prodMap`: the images of the bands of a tangle of the
  cut surface whose ends over the wall are in normal form along the halves of collars.
* `Skein.IsCutMap.exists_isMatchedCutBandSystem_of_collar`: the matched system, from a collar at
  every end over the wall.

The collars are chosen once for each segment (that of the smaller of its two ends in the
lexicographic order), the strands are shortened until they are pairwise disjoint, and the
tangle is brought into normal form along all of them
(`Skein.IsTangleParam.exists_normalForm_endStrands`).
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

namespace Skein

/-! ### Crossings and linear changes of the parameter -/

section Crossing

variable {S : Type*} [TopologicalSpace S]

/-- A linear change of the parameter with positive factor maps the left of `0` to the left of
`0`, and a negative one to the right, and conversely. -/
theorem tendsto_mul_nhdsWithin_zero {κ : ℝ} (hκ : κ ≠ 0) :
    (0 < κ ∧ Tendsto (fun y : ℝ => κ * y) (𝓝[<] 0) (𝓝[<] 0) ∧
        Tendsto (fun y : ℝ => κ * y) (𝓝[>] 0) (𝓝[>] 0)) ∨
      (κ < 0 ∧ Tendsto (fun y : ℝ => κ * y) (𝓝[<] 0) (𝓝[>] 0) ∧
        Tendsto (fun y : ℝ => κ * y) (𝓝[>] 0) (𝓝[<] 0)) := by
  have hc : ∀ l : Filter ℝ, l ≤ 𝓝 0 → Tendsto (fun y : ℝ => κ * y) l (𝓝 0) := fun l hl =>
    ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (mul_zero κ)).mono_left hl
  rcases lt_or_gt_of_ne hκ with h | h
  · refine Or.inr ⟨h, ?_, ?_⟩
    · exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hc _ nhdsWithin_le_nhds)
        (eventually_of_mem self_mem_nhdsWithin fun y hy => mul_pos_of_neg_of_neg h hy)
    · exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hc _ nhdsWithin_le_nhds)
        (eventually_of_mem self_mem_nhdsWithin fun y hy => mul_neg_of_neg_of_pos h hy)
  · refine Or.inl ⟨h, ?_, ?_⟩
    · exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hc _ nhdsWithin_le_nhds)
        (eventually_of_mem self_mem_nhdsWithin fun y hy => mul_neg_of_pos_of_neg h hy)
    · exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hc _ nhdsWithin_le_nhds)
        (eventually_of_mem self_mem_nhdsWithin fun y hy => mul_pos h hy)

/-- A curve which crosses a set at the parameter `0` crosses it at `0` after a linear change of
the parameter. -/
theorem IsCrossingAtB.comp_mul {c : Set S} {γ : ℝ → S} (h : IsCrossingAtB c γ 0) {κ : ℝ}
    (hκ : κ ≠ 0) : IsCrossingAtB c (fun y => γ (κ * y)) 0 := by
  obtain ⟨U, hU, φ, hφ, hcU, hs⟩ := h
  refine ⟨U, by simpa using hU, φ, hφ, hcU, ?_⟩
  rcases tendsto_mul_nhdsWithin_zero hκ with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩
  · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hl.eventually h1, hr.eventually h2⟩
    · exact Or.inr ⟨hl.eventually h1, hr.eventually h2⟩
  · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨hl.eventually h2, hr.eventually h1⟩
    · exact Or.inl ⟨hl.eventually h2, hr.eventually h1⟩

end Crossing

variable {S₁ S : Type*} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {j : S₁ → S} {W : Set S}
  {n m : ℕ} {c₁ : Fin n → ℝ × ℝ → S₁ × ℝ} {a : Fin m → ℝ × ℝ → S₁ × ℝ}

/-! ### The images of the bands of a tangle of the cut surface -/

namespace IsCutMap

/-- A point of the thickened cut surface which is not a boundary point lies over a point off
the wall which is not a boundary point. -/
theorem notMem_wall_of_isInteriorPoint (hj : IsCutMap j W) {p : S₁ × ℝ}
    (hp : ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).IsInteriorPoint p) :
    j p.1 ∉ W ∧ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).IsInteriorPoint (Prod.map j (id : ℝ → ℝ) p) := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at hp ⊢
  have h1 : ¬(j p.1 ∈ (𝓡∂ 2).boundary S ∨ j p.1 ∈ W) := fun h =>
    hp ((hj.mem_boundary_prod_iff p).2 h)
  refine ⟨fun h => h1 (Or.inr h), fun hb => h1 (Or.inl ?_)⟩
  exact TangleStack.mem_boundary_prod_real_iff.1 hb

/-- Two points of the thickened cut surface with the same image, one of which does not lie over
the wall, are equal. -/
theorem eq_of_prodMap_eq (hj : IsCutMap j W) {p q : S₁ × ℝ}
    (h : Prod.map j (id : ℝ → ℝ) p = Prod.map j (id : ℝ → ℝ) q) (hp : j p.1 ∉ W) : p = q :=
  Prod.ext (hj.eq_of_notMem_wall (congrArg (fun r : S × ℝ => r.1) h) hp)
    (congrArg (fun r : S × ℝ => r.2) h)

/-- The images in the thickened surface of closed bands of the thickened cut surface are closed
bands off the wall. -/
theorem isBandFamily_prodMap (hj : IsCutMap j W)
    (hc : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c₁) :
    IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun i => Prod.map j (id : ℝ → ℝ) ∘ c₁ i) ∧
      ∀ i s t, |t| ≤ 1 → (Prod.map j (id : ℝ → ℝ) (c₁ i (s, t))).1 ∉ W := by
  obtain ⟨hsm, hper, hder, hemb, hint⟩ := hc
  refine ⟨⟨fun i => hj.contMDiff_prodMap.comp (hsm i),
    fun i s t => congrArg (Prod.map j (id : ℝ → ℝ)) (hper i s t), fun i s t ht => ?_,
    fun i i' s t s' t' ht ht' h => ?_, fun i s t ht => ?_⟩, fun i s t ht => ?_⟩
  · have h1 : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Prod.map j (id : ℝ → ℝ)) (c₁ i (s, t)) :=
      hj.contMDiff_prodMap.mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (c₁ i) (s, t) :=
      (hsm i).mdifferentiableAt (by simp)
    rw [mfderiv_comp (s, t) h1 h2]
    exact (hj.injective_mfderiv_prodMap _).comp (hder i s t ht)
  · exact hemb i i' s t s' t' ht ht'
      (hj.eq_of_prodMap_eq h (hj.notMem_wall_of_isInteriorPoint (hint i s t ht)).1)
  · exact (hj.notMem_wall_of_isInteriorPoint (hint i s t ht)).2
  · exact (hj.notMem_wall_of_isInteriorPoint (hint i s t ht)).1

/-- The differential along the rectangle of a map into the thickened cut surface stays
injective after the map `(z, h) ↦ (j z, h)`. -/
theorem injective_mfderivWithin_prodMap_comp (hj : IsCutMap j W) {f : ℝ × ℝ → S₁ × ℝ}
    {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) f bandRect p)
    (hinj : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) f bandRect p)) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map j (id : ℝ → ℝ) ∘ f) bandRect p) := by
  have h1 : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map j (id : ℝ → ℝ)) (f p) :=
    hj.contMDiff_prodMap.mdifferentiableAt (by simp)
  rw [mfderiv_comp_mfderivWithin p h1 hf (TangleStack.uniqueMDiffOn_bandRect p hp)]
  exact (hj.injective_mfderiv_prodMap _).comp hinj

end IsCutMap

/-- A parameter of an end of the rectangle is the parameter of the end `false` or `true`. -/
theorem exists_eq_endParam {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) : ∃ e : Bool, t = endParam e := by
  rcases ht with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-- The distance from an end tends to `0` from the right as the parameter tends to the end
inside the rectangle. -/
theorem tendsto_fromEnd_endParam (e : Bool) :
    Tendsto (KRel.fromEnd e) (𝓝[Ioo 0 1] (endParam e)) (𝓝[>] 0) := by
  have hcont : Continuous (KRel.fromEnd e) := by
    cases e
    · exact continuous_id
    · exact continuous_const.sub continuous_id
  have h0 : KRel.fromEnd e (endParam e) = 0 := by
    rw [← KRel.fromEnd_zero, KRel.fromEnd_fromEnd]
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((hcont.tendsto' _ _ h0).mono_left nhdsWithin_le_nhds)
    (eventually_of_mem self_mem_nhdsWithin fun τ hτ => (KRel.fromEnd_mem_Ioo e hτ).1)

/-- **The images of the bands of a tangle of the cut surface in normal form at the wall.**  Let
`j : S₁ → S` cut the surface `S` along the wall `W` and let `c₁`, `a` parametrise a boundary
tangle of the cut surface.  If near every end over the wall the rectangle, pushed down to
`S × ℝ`, is one half of a smooth collar `Q` of its end, run through at speed one, whose other
half is another rectangle near one of its ends, and the curves across the collar cross the
wall, then the images of the bands are a matched system of bands cut along the wall. -/
theorem IsCutMap.isMatchedCutBandSystem_prodMap (hj : IsCutMap j W)
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) c₁ a)
    (hcol : ∀ (k : Fin m) (e : Bool), j (a k (endParam e, 0)).1 ∈ W →
      ∃ (k' : Fin m) (e' : Bool) (Q : ℝ × ℝ → S × ℝ), (k', e') ≠ (k, e) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Q
          (Icc (-(1 / 8) : ℝ) (1 / 8) ×ˢ Icc (-1 : ℝ) 1) ∧
        (∀ t ∈ Icc (0 : ℝ) (1 / 8), ∀ s ∈ Icc (-1 : ℝ) 1,
          Prod.map j (id : ℝ → ℝ) (a k (KRel.fromEnd e t, s)) = Q (-t, s) ∧
            Prod.map j (id : ℝ → ℝ) (a k' (KRel.fromEnd e' t, s)) = Q (t, s)) ∧
        ∀ s ∈ Icc (-1 : ℝ) 1, IsCrossingAtB W (fun y => (Q (y, s)).1) 0) :
    IsMatchedCutBandSystem W (fun i => Prod.map j (id : ℝ → ℝ) ∘ c₁ i)
      (fun k => Prod.map j (id : ℝ → ℝ) ∘ a k) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have h08 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 8) := ⟨le_rfl, by norm_num⟩
  have hb := hp.1.2.2.2.2.1
  have hinj := hp.1.2.2.2.1
  have hvert := hp.2.1
  -- the two ends at a segment over the wall have the same image, with the same parameter
  have hQ0 : ∀ {k e k' e'} {Q : ℝ × ℝ → S × ℝ}, (∀ t ∈ Icc (0 : ℝ) (1 / 8), ∀ s ∈ Icc (-1 : ℝ) 1,
      Prod.map j (id : ℝ → ℝ) (a k (KRel.fromEnd e t, s)) = Q (-t, s) ∧
        Prod.map j (id : ℝ → ℝ) (a k' (KRel.fromEnd e' t, s)) = Q (t, s)) →
      ∀ s ∈ Icc (-1 : ℝ) 1, Prod.map j (id : ℝ → ℝ) (a k (endParam e, s)) =
        Prod.map j (id : ℝ → ℝ) (a k' (endParam e', s)) := by
    intro k e k' e' Q hQ s hs
    have h1 := hQ 0 h08 s hs
    rw [KRel.fromEnd_zero, KRel.fromEnd_zero, neg_zero] at h1
    rw [h1.1, h1.2]
  -- two different parameters with the same image lie in ends over the wall
  have K1 : ∀ k k', ∀ p ∈ bandRect, ∀ p' ∈ bandRect,
      Prod.map j (id : ℝ → ℝ) (a k p) = Prod.map j (id : ℝ → ℝ) (a k' p') →
      ¬(k = k' ∧ p = p') →
        j (a k p).1 ∈ W ∧ (∃ e, p.1 = endParam e) ∧ ∃ e', p'.1 = endParam e' := by
    intro k k' p hpR p' hpR' h hne
    have hw : j (a k p).1 ∈ W := by
      by_contra hw
      exact hne (hinj k k' p hpR p' hpR' (hj.eq_of_prodMap_eq h hw))
    have e1 : j (a k p).1 = j (a k' p').1 := congrArg (fun r : S × ℝ => r.1) h
    have hw' : j (a k' p').1 ∈ W := e1 ▸ hw
    refine ⟨hw, ?_, ?_⟩
    · exact exists_eq_endParam ((hb k p hpR).1 ((hj.mem_boundary_prod_iff _).2 (Or.inr hw)))
    · exact exists_eq_endParam ((hb k' p' hpR').1 ((hj.mem_boundary_prod_iff _).2 (Or.inr hw')))
  -- an end with the same image as an end over the wall is the other end at its segment
  have K2 : ∀ k e k₂ e₂, (k₂, e₂) ≠ (k, e) →
      (∀ s ∈ Icc (-1 : ℝ) 1, Prod.map j (id : ℝ → ℝ) (a k (endParam e, s)) =
        Prod.map j (id : ℝ → ℝ) (a k₂ (endParam e₂, s))) →
      ∀ k' e' s s', s ∈ Icc (-1 : ℝ) 1 → s' ∈ Icc (-1 : ℝ) 1 →
        Prod.map j (id : ℝ → ℝ) (a k (endParam e, s)) =
          Prod.map j (id : ℝ → ℝ) (a k' (endParam e', s')) →
        ¬(k = k' ∧ ((endParam e, s) : ℝ × ℝ) = (endParam e', s')) →
        (k', e') = (k₂, e₂) ∧ s = s' := by
    intro k e k₂ e₂ hne₂ hQ k' e' s s' hs hs' h hne
    have hR := endParam_mem_bandRect e hs
    have hR₂ := endParam_mem_bandRect e₂ hs
    have hR' := endParam_mem_bandRect e' hs'
    have h₂ := hQ s hs
    have f1 : j (a k₂ (endParam e₂, s)).1 = j (a k (endParam e, s)).1 :=
      (congrArg (fun r : S × ℝ => r.1) h₂).symm
    have f2 : j (a k (endParam e, s)).1 = j (a k' (endParam e', s')).1 :=
      congrArg (fun r : S × ℝ => r.1) h
    have g1 : (a k₂ (endParam e₂, s)).2 = (a k (endParam e, s)).2 :=
      (congrArg (fun r : S × ℝ => r.2) h₂).symm
    have g2 : (a k (endParam e, s)).2 = (a k' (endParam e', s')).2 :=
      congrArg (fun r : S × ℝ => r.2) h
    rcases hj.fibre_le_two _ _ _ f1 f2 with h3 | h3 | h3
    · obtain ⟨rfl, h4⟩ := hinj _ _ _ hR₂ _ hR (Prod.ext h3 g1)
      exact absurd (by rw [endParam_injective (congrArg Prod.fst h4)]) hne₂
    · exact absurd (hinj _ _ _ hR _ hR' (Prod.ext h3 g2)) hne
    · obtain ⟨rfl, h4⟩ := hinj _ _ _ hR₂ _ hR' (Prod.ext h3 (g1.trans g2))
      exact ⟨Prod.ext rfl (endParam_injective (congrArg Prod.fst h4)).symm,
        congrArg Prod.snd h4⟩
  refine ⟨⟨(hj.isBandFamily_prodMap hp.1.1).1, (hj.isBandFamily_prodMap hp.1.1).2,
    fun k => hj.contMDiff_prodMap.comp_contMDiffOn (hp.1.2.1 k),
    fun k p hpR => hj.injective_mfderivWithin_prodMap_comp hpR
      ((hp.1.2.1 k).mdifferentiableOn (by simp) p hpR) (hp.1.2.2.1 k p hpR),
    fun k k' p hpR p' hpR' h => ?_, fun k p hpR => ?_, ?_, fun k t ht s hs => ?_,
    fun k t ht => hp.2.2.1 k t ht, fun k t ht hw => ?_, fun k k' t ht t' ht' hne hw h => ?_⟩,
    fun k k' k'' e e' e'' _ h1 h2 => ?_, fun k e hw => ?_⟩
  · -- `eq_of_eq`
    by_cases hkp : k = k' ∧ p = p'
    · exact Or.inl hkp
    obtain ⟨hw, ⟨e, he⟩, ⟨e', he'⟩⟩ := K1 k k' p hpR p' hpR' h hkp
    obtain ⟨t, s⟩ := p
    obtain ⟨t', s'⟩ := p'
    simp only at he he'
    subst he he'
    have hw0 : j (a k (endParam e, 0)).1 ∈ W := by
      rw [← (hvert k _ (endParam_mem e) s hpR.2).2]
      exact hw
    obtain ⟨k₂, e₂, Q, hne₂, -, hQ, -⟩ := hcol k e hw0
    obtain ⟨h5, rfl⟩ := K2 k e k₂ e₂ hne₂ (hQ0 hQ) k' e' s s' hpR.2 hpR'.2 h hkp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h5
    exact Or.inr ⟨hw, rfl, hQ0 hQ⟩
  · -- `mem_iff`
    rw [← hb k p hpR]
    exact (hj.mem_boundary_prod_iff (a k p)).symm
  · -- `disjoint`
    rw [Set.disjoint_left]
    rintro x ⟨i, s, t, ht, rfl⟩ hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    obtain ⟨q, hq, hqe⟩ := hk
    have h1 : c₁ i (s, t) = a k q := hj.eq_of_prodMap_eq hqe.symm
      (hj.notMem_wall_of_isInteriorPoint (hp.1.1.2.2.2.2 i s t ht)).1
    exact Set.disjoint_left.1 hp.1.2.2.2.2.2 ⟨i, s, t, ht, rfl⟩
      (mem_iUnion.2 ⟨k, q, hq, h1.symm⟩)
  · -- `vertical`
    exact congrArg j (hvert k t ht s hs).2
  · -- `exists_partner`
    obtain ⟨e, rfl⟩ := exists_eq_endParam ht
    obtain ⟨k₂, e₂, Q, hne₂, -, hQ, -⟩ := hcol k e hw
    refine ⟨k₂, endParam e₂, endParam_mem e₂, fun h => hne₂ ?_, (hQ0 hQ 0 h0).symm⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [h1, endParam_injective h2]
  · -- `sides`
    obtain ⟨e, rfl⟩ := exists_eq_endParam ht
    obtain ⟨e', rfl⟩ := exists_eq_endParam ht'
    obtain ⟨k₂, e₂, Q, hne₂, -, hQ, hcross⟩ := hcol k e hw
    obtain ⟨h5, -⟩ := K2 k e k₂ e₂ hne₂ (hQ0 hQ) k' e' 0 0 h0 h0 h
      (fun h6 => hne (Prod.ext h6.1 (congrArg Prod.fst h6.2)))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h5
    obtain ⟨U, hU, φ, hφ, hWU, hs⟩ := hcross 0 h0
    have hQ00 : Q (0, 0) = Prod.map j (id : ℝ → ℝ) (a k (endParam e, 0)) := by
      have h1 := (hQ 0 h08 0 h0).1
      rw [KRel.fromEnd_zero, neg_zero] at h1
      exact h1.symm
    -- the rectangles near the two ends, read in the collar
    have hsmall : ∀ e₀ : Bool, ∀ᶠ τ in 𝓝[Ioo 0 1] (endParam e₀),
        KRel.fromEnd e₀ τ ∈ Icc (0 : ℝ) (1 / 8) := fun e₀ =>
      (tendsto_fromEnd_endParam e₀).eventually
        (eventually_of_mem (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8))
          fun y hy => ⟨hy.1.le, hy.2⟩)
    have hleft : ∀ᶠ τ in 𝓝[Ioo 0 1] (endParam e),
        Prod.map j (id : ℝ → ℝ) (a k (τ, 0)) = Q (-KRel.fromEnd e τ, 0) := by
      filter_upwards [hsmall e] with τ hτ
      have h1 := (hQ _ hτ 0 h0).1
      rwa [KRel.fromEnd_fromEnd] at h1
    have hright : ∀ᶠ τ in 𝓝[Ioo 0 1] (endParam e'),
        Prod.map j (id : ℝ → ℝ) (a k' (τ, 0)) = Q (KRel.fromEnd e' τ, 0) := by
      filter_upwards [hsmall e'] with τ hτ
      have h1 := (hQ _ hτ 0 h0).2
      rwa [KRel.fromEnd_fromEnd] at h1
    have htl : Tendsto (fun τ => -KRel.fromEnd e τ) (𝓝[Ioo 0 1] (endParam e)) (𝓝[<] 0) := by
      have h1 : Tendsto (fun y : ℝ => -y) (𝓝[>] 0) (𝓝[<] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).mono_left nhdsWithin_le_nhds)
          (eventually_of_mem self_mem_nhdsWithin fun y (hy : 0 < y) =>
            show -y < 0 from neg_neg_of_pos hy)
      exact h1.comp (tendsto_fromEnd_endParam e)
    have htr := tendsto_fromEnd_endParam e'
    have hU' : U ∈ 𝓝 (Q (0, 0)).1 := hU
    rw [hQ00] at hU'
    refine ⟨U, hU', φ, hφ, hWU, ?_⟩
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inr ⟨?_, ?_⟩
      · filter_upwards [htl.eventually h1, hleft] with τ h3 h4
        rw [comp_apply, h4]
        exact h3
      · filter_upwards [htr.eventually h2, hright] with τ h3 h4
        rw [comp_apply, h4]
        exact h3
    · refine Or.inl ⟨?_, ?_⟩
      · filter_upwards [htl.eventually h1, hleft] with τ h3 h4
        rw [comp_apply, h4]
        exact h3
      · filter_upwards [htr.eventually h2, hright] with τ h3 h4
        rw [comp_apply, h4]
        exact h3
  · -- `eq_or_eq`
    have hR : ∀ e₀ : Bool, ((KRel.fromEnd e₀ 0, 0) : ℝ × ℝ) ∈ bandRect := fun e₀ => by
      rw [KRel.fromEnd_zero]
      exact endParam_mem_bandRect e₀ h0
    have hee : ∀ {k₀ k₁ : Fin m} {e₀ e₁ : Bool},
        a k₀ (KRel.fromEnd e₀ 0, 0) = a k₁ (KRel.fromEnd e₁ 0, 0) → (k₀, e₀) = (k₁, e₁) := by
      intro k₀ k₁ e₀ e₁ h3
      obtain ⟨rfl, h4⟩ := hinj _ _ _ (hR e₀) _ (hR e₁) h3
      have h5 := congrArg Prod.fst h4
      simp only [KRel.fromEnd_zero] at h5
      rw [endParam_injective h5]
    rcases hj.fibre_le_two _ _ _ (congrArg (fun r : S × ℝ => r.1) h1)
      (congrArg (fun r : S × ℝ => r.1) h2) with h3 | h3 | h3
    · exact Or.inl (hee (Prod.ext h3 (congrArg (fun r : S × ℝ => r.2) h1)))
    · exact Or.inr (Or.inl (hee (Prod.ext h3 (congrArg (fun r : S × ℝ => r.2) h2))))
    · exact Or.inr (Or.inr (hee (Prod.ext h3 (congrArg (fun r : S × ℝ => r.2) (h1.trans h2)))))
  · -- `exists_collar`
    exact hcol k e (by rw [← KRel.fromEnd_zero]; exact hw)

/-! ### Collars of the segments over the wall -/

/-- The strands `F` and `F'`, which leave the ends `ε` and `ε'` of the rectangles `a` of the
thickened cut surface, are the two halves of the *collar* `Q`: the ends are different, `Q` is
smooth on the square `[-1, 1]²`, its half `y ≤ 0` is the image of `F` and its half `y ≥ 0` the
image of `F'` under `(z, h) ↦ (j z, h)`, and the curves `y ↦ Q (y, s)` cross the wall `W` at
`y = 0`. -/
structure IsEndCollar (j : S₁ → S) (W : Set S) (a : Fin m → ℝ × ℝ → S₁ × ℝ)
    (ε ε' : Fin m × Bool) (Q : ℝ × ℝ → S × ℝ) (F F' : ℝ × ℝ → S₁ × ℝ) : Prop where
  /-- The two ends are different. -/
  ne : ε' ≠ ε
  /-- The collar is smooth on the square. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Q
    (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  /-- The first strand leaves the first end. -/
  left : IsEndStrand a ε.1 ε.2 F
  /-- The second strand leaves the second end. -/
  right : IsEndStrand a ε'.1 ε'.2 F'
  /-- The image of the first strand is the half `y ≤ 0` of the collar. -/
  map_left : ∀ p ∈ bandRect, Prod.map j (id : ℝ → ℝ) (F p) = Q (-p.1, p.2)
  /-- The image of the second strand is the half `y ≥ 0` of the collar. -/
  map_right : ∀ p ∈ bandRect, Prod.map j (id : ℝ → ℝ) (F' p) = Q (p.1, p.2)
  /-- The curves across the collar cross the wall. -/
  crossing : ∀ s ∈ Icc (-1 : ℝ) 1, IsCrossingAtB W (fun y => (Q (y, s)).1) 0

namespace IsEndCollar

variable {ε ε' : Fin m × Bool} {Q : ℝ × ℝ → S × ℝ} {F F' : ℝ × ℝ → S₁ × ℝ}

/-- A collar read in a linear change of its first variable is smooth where it is defined. -/
theorem contMDiffOn_comp_strandScale (h : IsEndCollar j W a ε ε' Q F F') {κ : ℝ}
    {D : Set (ℝ × ℝ)} (hD : MapsTo (strandScale κ) D (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (Q ∘ strandScale κ) D :=
  h.contMDiffOn.comp (strandScale κ).contDiff.contMDiff.contMDiffOn hD

/-- A collar read backwards is a collar, with the two strands exchanged. -/
theorem symm (h : IsEndCollar j W a ε ε' Q F F') :
    IsEndCollar j W a ε' ε (Q ∘ strandScale (-1)) F' F := by
  refine ⟨h.ne.symm, h.contMDiffOn_comp_strandScale fun p hp => ?_, h.right, h.left,
    fun p hp => ?_, fun p hp => ?_, fun s hs => (h.crossing s hs).comp_mul (by norm_num)⟩
  · rw [strandScale_apply]
    exact ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
  · rw [h.map_right p hp, comp_apply, strandScale_apply]
    simp
  · rw [h.map_left p hp, comp_apply, strandScale_apply]
    simp

/-- The beginnings of the two strands of a collar are the two halves of a collar. -/
theorem shrink [T2Space S₁] (h : IsEndCollar j W a ε ε' Q F F') {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    IsEndCollar j W a ε ε' (Q ∘ strandScale δ) (F ∘ strandScale δ) (F' ∘ strandScale δ) := by
  refine ⟨h.ne, h.contMDiffOn_comp_strandScale fun p hp => ?_, h.left.shrink hδ hδ1,
    h.right.shrink hδ hδ1, fun p hp => ?_, fun p hp => ?_,
    fun s hs => (h.crossing s hs).comp_mul hδ.ne'⟩
  · rw [strandScale_apply]
    exact ⟨⟨by nlinarith [hp.1.1, hp.1.2], by nlinarith [hp.1.1, hp.1.2]⟩, hp.2⟩
  · rw [comp_apply, h.map_left _ (strandScale_mem_bandRect hδ.le hδ1 hp), comp_apply,
      strandScale_apply, strandScale_apply]
    simp
  · rw [comp_apply, h.map_right _ (strandScale_mem_bandRect hδ.le hδ1 hp), comp_apply,
      strandScale_apply]

variable [T2Space S₁] [IsManifold (𝓡∂ 2) ∞ S₁]

/-- Every point of the first end of a collar has the same image as a point of the second
end. -/
theorem exists_mem_endSegment (h : IsEndCollar j W a ε ε' Q F F')
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) c₁ a) {Z : S₁ × ℝ}
    (hZ : Z ∈ endSegment a ε) :
    ∃ Z' ∈ endSegment a ε', Prod.map j (id : ℝ → ℝ) Z = Prod.map j (id : ℝ → ℝ) Z' := by
  obtain ⟨s, hs, rfl⟩ := h.left.endSegment_subset hp hZ
  have hsR : ((0, s) : ℝ × ℝ) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, hs⟩
  refine ⟨F' (0, s), h.right.mem_endSegment hp hs, ?_⟩
  have h1 := h.map_left _ hsR
  rw [neg_zero] at h1
  exact h1.trans (h.map_right _ hsR).symm

/-- **At most two ends lie on a segment over the wall.**  An end which has a point with the
same image as a point of the first end of a collar, and is not this end, is the second end of
the collar. -/
theorem eq_of_prodMap_eq (h : IsEndCollar j W a ε ε' Q F F') (hj : IsCutMap j W)
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) c₁ a) {ε₁ : Fin m × Bool} (hne : ε₁ ≠ ε)
    {X X₁ : S₁ × ℝ} (hX : X ∈ endSegment a ε) (hX₁ : X₁ ∈ endSegment a ε₁)
    (he : Prod.map j (id : ℝ → ℝ) X = Prod.map j (id : ℝ → ℝ) X₁) : ε₁ = ε' := by
  obtain ⟨X', hX', he'⟩ := h.exists_mem_endSegment hp hX
  have f1 : j X₁.1 = j X.1 := (congrArg (fun r : S × ℝ => r.1) he).symm
  have f2 : j X.1 = j X'.1 := congrArg (fun r : S × ℝ => r.1) he'
  have g1 : X₁.2 = X.2 := (congrArg (fun r : S × ℝ => r.2) he).symm
  have g2 : X.2 = X'.2 := congrArg (fun r : S × ℝ => r.2) he'
  rcases hj.fibre_le_two _ _ _ f1 f2 with h3 | h3 | h3
  · obtain rfl : X₁ = X := Prod.ext h3 g1
    exact absurd (hp.eq_of_mem_endSegment hX₁ hX) hne
  · obtain rfl : X = X' := Prod.ext h3 g2
    exact absurd (hp.eq_of_mem_endSegment hX' hX) h.ne
  · obtain rfl : X₁ = X' := Prod.ext h3 (g1.trans g2)
    exact hp.eq_of_mem_endSegment hX₁ hX'

end IsEndCollar

/-! ### The matched system -/

/-- **The pieces of a tangle with a lift are a matched system of cut bands.**  Let `j : S₁ → S`
cut the surface `S` along the wall `W`, and let the boundary tangle `c₁`, `a₁` of the cut
surface sweep out the preimage of the set `B` of `S × ℝ`.  If every end `(k, e)` of the tangle
over the wall has a strand `F` which is one half of a smooth collar `Q` of its segment whose
other half is a strand `F'` at another end `(k', e')`, the curves across the collar crossing
the wall (`hcollar`), then `B` is swept out by a matched system of bands cut along the wall,
with the same numbers of closed bands and of rectangles. -/
theorem IsCutMap.exists_isMatchedCutBandSystem_of_collar [T2Space S₁] [IsManifold (𝓡∂ 2) ∞ S₁]
    (hj : IsCutMap j W) {a₁ : Fin m → ℝ × ℝ → S₁ × ℝ}
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) c₁ a₁) {B : Set (S × ℝ)}
    (hset : bandSystemSet c₁ a₁ = Prod.map j (id : ℝ → ℝ) ⁻¹' B)
    (hcollar : ∀ (k : Fin m) (e : Bool), j (a₁ k (KRel.fromEnd e 0, 0)).1 ∈ W →
      ∃ (k' : Fin m) (e' : Bool) (Q : ℝ × ℝ → S × ℝ) (F F' : ℝ × ℝ → S₁ × ℝ),
        (k', e') ≠ (k, e) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Q
          (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
        IsEndStrand a₁ k e F ∧ IsEndStrand a₁ k' e' F' ∧
        (∀ p ∈ bandRect, Prod.map j (id : ℝ → ℝ) (F p) = Q (-p.1, p.2)) ∧
        (∀ p ∈ bandRect, Prod.map j (id : ℝ → ℝ) (F' p) = Q (p.1, p.2)) ∧
        ∀ s ∈ Icc (-1 : ℝ) 1, IsCrossingAtB W (fun y => (Q (y, s)).1) 0) :
    ∃ (c : Fin n → ℝ × ℝ → S × ℝ) (A : Fin m → ℝ × ℝ → S × ℝ),
      IsMatchedCutBandSystem W c A ∧ bandSystemSet c A = B := by
  classical
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  -- a collar for every end over the wall
  have hc' : ∀ ε : Fin m × Bool, ∃ (ε' : Fin m × Bool) (Q : ℝ × ℝ → S × ℝ)
      (F F' : ℝ × ℝ → S₁ × ℝ), j (a₁ ε.1 (endParam ε.2, 0)).1 ∈ W →
        IsEndCollar j W a₁ ε ε' Q F F' := by
    intro ε
    by_cases hw : j (a₁ ε.1 (endParam ε.2, 0)).1 ∈ W
    · obtain ⟨k', e', Q, F, F', hne, hQ, hF, hF', hl, hr, hcr⟩ :=
        hcollar ε.1 ε.2 (by rw [KRel.fromEnd_zero]; exact hw)
      exact ⟨(k', e'), Q, F, F', fun _ => ⟨hne, hQ, hF, hF', hl, hr, hcr⟩⟩
    · exact ⟨ε, Prod.map j (id : ℝ → ℝ) ∘ a₁ ε.1, a₁ ε.1, a₁ ε.1, fun h => absurd h hw⟩
  choose π Q F F' hπ using hc'
  have hmid : ∀ ε : Fin m × Bool, a₁ ε.1 (endParam ε.2, 0) ∈ endSegment a₁ ε := fun ε =>
    ⟨0, h0, rfl⟩
  -- the other end of a collar lies over the wall, and its collar leads back
  have hπW : ∀ ε : Fin m × Bool, j (a₁ ε.1 (endParam ε.2, 0)).1 ∈ W →
      j (a₁ (π ε).1 (endParam (π ε).2, 0)).1 ∈ W := by
    intro ε hε
    obtain ⟨Z', hZ', he⟩ := (hπ ε hε).exists_mem_endSegment h₁ (hmid ε)
    have h1 : j (a₁ ε.1 (endParam ε.2, 0)).1 = j Z'.1 := congrArg (fun r : S × ℝ => r.1) he
    rw [← h₁.fst_eq_of_mem_endSegment hZ', ← h1]
    exact hε
  have hππ : ∀ ε : Fin m × Bool, j (a₁ ε.1 (endParam ε.2, 0)).1 ∈ W → π (π ε) = ε := by
    intro ε hε
    obtain ⟨Z', hZ', he⟩ := (hπ ε hε).exists_mem_endSegment h₁ (hmid ε)
    exact ((hπ (π ε) (hπW ε hε)).eq_of_prodMap_eq hj h₁ (hπ ε hε).ne.symm hZ' (hmid ε)
      he.symm).symm
  -- one collar for each segment: that of the smaller of its two ends
  obtain ⟨G, hG⟩ : ∃ G : Fin m × Bool → ℝ × ℝ → S₁ × ℝ,
      ∀ ε, G ε = if toLex ε < toLex (π ε) then F ε else F' (π ε) := ⟨_, fun _ => rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Fin m × Bool → ℝ × ℝ → S × ℝ,
      ∀ ε, R ε = if toLex ε < toLex (π ε) then Q ε else Q (π ε) ∘ strandScale (-1) :=
    ⟨_, fun _ => rfl⟩
  have hcolG : ∀ ε : Fin m × Bool, j (a₁ ε.1 (endParam ε.2, 0)).1 ∈ W →
      IsEndCollar j W a₁ ε (π ε) (R ε) (G ε) (G (π ε)) := by
    intro ε hε
    have hne : toLex ε ≠ toLex (π ε) := fun h => (hπ ε hε).ne (toLex.injective h).symm
    by_cases hP : toLex ε < toLex (π ε)
    · have hP' : ¬toLex (π ε) < toLex (π (π ε)) := by
        rw [hππ ε hε]
        exact lt_asymm hP
      rw [hR, hG, hG, if_pos hP, if_pos hP, if_neg hP', hππ ε hε]
      exact hπ ε hε
    · have hP' : toLex (π ε) < toLex (π (π ε)) := by
        rw [hππ ε hε]
        exact lt_of_le_of_ne (not_lt.1 hP) (Ne.symm hne)
      have h2 := (hπ (π ε) (hπW ε hε)).symm
      rw [hππ ε hε] at h2
      rw [hR, hG, hG, if_neg hP, if_neg hP, if_pos hP']
      exact h2
  -- beginnings of the strands which are pairwise disjoint
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin m × Bool),
      ∀ ε, ε ∈ T ↔ j (a₁ ε.1 (endParam ε.2, 0)).1 ∈ W :=
    ⟨Finset.univ.filter fun ε => j (a₁ ε.1 (endParam ε.2, 0)).1 ∈ W, fun ε => by simp⟩
  obtain ⟨δ, hδ, hδ1, hdisj⟩ := h₁.exists_pos_pairwise_disjoint_shrink T (G := G)
    fun ε hε => (hcolG ε ((hT ε).1 hε)).left
  have hcolδ : ∀ ε : Fin m × Bool, j (a₁ ε.1 (endParam ε.2, 0)).1 ∈ W →
      IsEndCollar j W a₁ ε (π ε) (R ε ∘ strandScale δ) (G ε ∘ strandScale δ)
        (G (π ε) ∘ strandScale δ) := fun ε hε => (hcolG ε hε).shrink hδ hδ1
  -- the normal form along these strands
  obtain ⟨a, ha, haset, -, haend, hanf⟩ := h₁.exists_normalForm_endStrands T
    (G := fun ε => G ε ∘ strandScale δ) (fun ε hε => (hcolδ ε ((hT ε).1 hε)).left) hdisj
    (le_refl (1 / 8)) (by norm_num)
  refine ⟨fun i => Prod.map j (id : ℝ → ℝ) ∘ c₁ i, fun k => Prod.map j (id : ℝ → ℝ) ∘ a k,
    hj.isMatchedCutBandSystem_prodMap ha fun k e hw => ?_, ?_⟩
  · -- the end `(k, e)` of the first parametrisation lies over the wall
    have hε : j (a₁ k (endParam e, 0)).1 ∈ W := by
      obtain ⟨s, hs, hse⟩ := haend (k, e) ⟨0, h0, rfl⟩
      have hse' : a₁ k (endParam e, s) = a k (endParam e, 0) := hse
      rw [← (h₁.2.1 k _ (endParam_mem e) s hs).2, hse']
      exact hw
    have hcol := hcolδ (k, e) hε
    refine ⟨(π (k, e)).1, (π (k, e)).2, R (k, e) ∘ strandScale δ, hcol.ne,
      hcol.contMDiffOn.mono (prod_mono (Icc_subset_Icc (by norm_num) (by norm_num)) subset_rfl),
      fun t ht s hs => ?_, hcol.crossing⟩
    have htR : ((t, s) : ℝ × ℝ) ∈ bandRect := ⟨⟨ht.1, ht.2.trans (by norm_num)⟩, hs⟩
    have ht8 : (8 : ℝ) * (1 / 8) * t = t := by ring
    constructor
    · have h1 := hanf (k, e) ((hT _).2 hε) t ht s hs
      rw [ht8] at h1
      simp only at h1
      rw [h1]
      exact hcol.map_left _ htR
    · have h1 := hanf (π (k, e)) ((hT _).2 (hπW _ hε)) t ht s hs
      rw [ht8] at h1
      rw [h1]
      exact hcol.map_right _ htR
  · rw [TangleStack.bandSystemSet_comp, haset, hset,
      image_preimage_eq _ (hj.surjective.prodMap surjective_id)]

end Skein
