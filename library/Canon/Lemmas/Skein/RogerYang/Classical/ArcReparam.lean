/-
The value of an arc does not depend on the parameters of its band.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.ArcReverse
import Canon.Lemmas.Skein.RogerYang.Classical.RectStrip
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The value of an arc in other parameters

A change of parameters of the rectangle that keeps the ends may be joined to the identity through
embeddings of the rectangle into itself: shrink the rectangle into a strip along its upper side and
interpolate there.  As the value of an arc is constant in smooth families and is the same read from
the other end, it does not depend on the parameters.

## Main statements

* `Skein.RogerYang.Classical.arcBandValue_eq_of_reparam`: changes of parameters.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Topology Teichmuller Skein.FrameSign Skein.RogerYang.Straighten

noncomputable section

namespace Skein

/-- A change of parameters followed by the flip is a change of parameters. -/
theorem IsRectReparam.endFlip_comp {Ψ : ℝ × ℝ → ℝ × ℝ} (hΨ : IsRectReparam Ψ) :
    IsRectReparam (endFlip true ∘ Ψ) := by
  refine ⟨(contDiff_endFlip true).comp_contDiffOn hΨ.contDiffOn,
    (mapsTo_endFlip true).comp hΨ.mapsTo, (endFlip_injective true).comp_injOn hΨ.injOn,
    fun q hq => ?_, fun p hp => ?_, fun p hp => ?_, fun t ht s hs => ?_, fun t ht => ?_⟩
  · obtain ⟨p, hp, e⟩ := hΨ.surjOn (mapsTo_endFlip true hq)
    exact ⟨p, hp, by simp [e, endFlip_endFlip]⟩
  · rw [fderiv_comp_fderivWithin p ((contDiff_endFlip true).differentiable (by simp) _)
      ((hΨ.contDiffOn p hp).differentiableWithinAt (by simp)) (uniqueDiffOn_rect p hp)]
    exact (injective_fderiv_endFlip true _).comp (hΨ.injective_fderivWithin p hp)
  · refine Iff.trans ?_ (hΨ.end_iff p hp)
    simp only [Function.comp_apply, endFlip, sub_eq_zero, sub_eq_self]
    exact ⟨fun h => h.elim (fun h => Or.inr h.symm) Or.inl,
      fun h => h.elim Or.inr fun h => Or.inl h.symm⟩
  · simp only [Function.comp_apply, endFlip, hΨ.end_fst t ht s hs]
  · simpa [endFlip] using hΨ.strictMonoOn t ht

namespace RogerYang.Classical

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {S : Type*} [TopologicalSpace S] {ι : S → Sbar}
  {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {p : ℍ → S} {Γ : Subgroup SL(2, ℝ)}
  {h : Puncture ι → ℝ} {E : ∀ v, EndModel ι j N p Γ v (h v)}

omit [TopologicalSpace S] in
/-- Rectangles that agree on the rectangle have the same value. -/
theorem arcBandValue_congr {β β' : ℝ × ℝ → Sbar × ℝ} (e : EqOn β β' bandRect) :
    arcBandValue E β = arcBandValue E β' := by
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, coreVelocity β t = coreVelocity β' t := fun t ht => by
    rw [coreVelocity, coreVelocity,
      mfderivWithin_congr_of_mem (fun z hz => e hz) (core_mem_bandRect ht)]
    rfl
  have hI : IsArcData E β = IsArcData E β' := by
    funext u
    simp only [IsArcData, endSlope, hd 0 (left_mem_Icc.2 zero_le_one),
      hd 1 (right_mem_Icc.2 zero_le_one), e (core_mem_bandRect (left_mem_Icc.2 zero_le_one)),
      e (core_mem_bandRect (right_mem_Icc.2 zero_le_one))]
    refine propext (exists_congr fun α => exists_congr fun v₀ => exists_congr fun v₁ =>
      and_congr_right' (and_congr_right' (and_congr_right' (and_congr_left' ?_))))
    exact forall₂_congr fun t ht => by rw [e (core_mem_bandRect (Ioo_subset_Icc_self ht))]
  have hseg : seg (fun t => rectFrame (thickenedParallelization (𝓡 2) j N) β (t, 0)) 0 1 =
      seg (fun t => rectFrame (thickenedParallelization (𝓡 2) j N) β' (t, 0)) 0 1 :=
    FundamentalGroup.segValue_congr fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      rw [rectFrame, rectFrame,
        mfderivWithin_congr_of_mem (fun z hz => e hz) (core_mem_bandRect ht),
        e (core_mem_bandRect ht)]
  simp only [arcBandValue, hseg]
  generalize IsArcData E β = P at hI
  subst hI
  rfl

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

/-- The value does not change along a family of readings of an arc in smaller rectangles. -/
theorem arcBandValue_eq_of_maps (hι : IsEmbedding ι) (hfin : (range ι)ᶜ.Finite)
    (hΓ : IsSpinGroup ι j N p Γ)
    (hj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hN : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
    {β : ℝ × ℝ → Sbar × ℝ} (hβ : IsLinkParam (range ι)ᶜ Fin.elim0 (fun _ : Fin 1 => β))
    {G : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hG : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => G q.1 q.2) (univ ×ˢ bandRect))
    (hmaps : ∀ r, MapsTo (G r) bandRect bandRect)
    (hinj : ∀ r ∈ Icc (0 : ℝ) 1, InjOn (G r) bandRect)
    (himm : ∀ r ∈ Icc (0 : ℝ) 1, ∀ q ∈ bandRect,
      Function.Injective (fderivWithin ℝ (G r) bandRect q))
    (hiff : ∀ r ∈ Icc (0 : ℝ) 1, ∀ q ∈ bandRect,
      ((G r q).1 = 0 ↔ q.1 = 0) ∧ ((G r q).1 = 1 ↔ q.1 = 1))
    (hmono : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ ({0, 1} : Set ℝ),
      StrictMonoOn (fun s => (G r (t, s)).2) (Icc (-1) 1)) :
    arcBandValue E (β ∘ G 0) = arcBandValue E (β ∘ G 1) := by
  obtain ⟨-, -, hs, -⟩ := id hβ
  refine arcBandValue_eq_of_family hι hfin hΓ hj hN hτ (fun r => β ∘ G r)
    ((hs 0).comp (f := fun q : ℝ × ℝ × ℝ => G q.1 q.2) (contMDiffOn_iff_contDiffOn.2 hG)
      fun q hq => hmaps q.1 hq.2) fun r hr => ?_
  exact hβ.comp_rect (hG.comp (f := fun q : ℝ × ℝ => ((r, q) : ℝ × ℝ × ℝ))
    (contDiff_const.prodMk contDiff_id).contDiffOn fun q hq => ⟨mem_univ _, hq⟩)
    (hmaps r) (hinj r hr) (himm r hr) (hiff r hr) (hmono r hr)

/-- A change of parameters that keeps the ends does not change the value. -/
theorem arcBandValue_eq_of_keep (hι : IsEmbedding ι) (hfin : (range ι)ᶜ.Finite)
    (hΓ : IsSpinGroup ι j N p Γ)
    (hj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hN : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
    {β β' : ℝ × ℝ → Sbar × ℝ} {Ψ : ℝ × ℝ → ℝ × ℝ}
    (hβ : IsLinkParam (range ι)ᶜ Fin.elim0 (fun _ : Fin 1 => β))
    (hβ' : IsLinkParam (range ι)ᶜ Fin.elim0 (fun _ : Fin 1 => β'))
    (hΨ : IsRectReparam Ψ) (he : ∀ q ∈ bandRect, β' (Ψ q) = β q) (h₀ : (Ψ (0, 0)).1 = 0) :
    arcBandValue E β = arcBandValue E β' := by
  obtain ⟨c, δ, hδ, hlo, hhi, hstrip⟩ := hΨ.exists_strip h₀
  set g : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, c + δ * q.2)
  have hsm : ∀ r, Real.smoothTransition r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨Real.smoothTransition.nonneg r, Real.smoothTransition.le_one r⟩
  have hg : ∀ q ∈ bandRect, g q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (c - δ) (c + δ) := fun q hq =>
    ⟨hq.1, by nlinarith [hq.2.1], by nlinarith [hq.2.2]⟩
  have hgr : ∀ q ∈ bandRect, g q ∈ bandRect := fun q hq =>
    ⟨hq.1, hlo.trans (hg q hq).2.1, (hg q hq).2.2.trans hhi⟩
  -- shrinking to the strip
  have hshrink : ∀ γ : ℝ × ℝ → Sbar × ℝ, IsLinkParam (range ι)ᶜ Fin.elim0 (fun _ : Fin 1 => γ) →
      arcBandValue E γ = arcBandValue E (γ ∘ g) := by
    intro γ hγ
    set w : ℝ → ℝ := fun r => 1 - Real.smoothTransition r + Real.smoothTransition r * δ
    set G : ℝ → ℝ × ℝ → ℝ × ℝ := fun r q => (q.1, Real.smoothTransition r * c + w r * q.2)
    have hw : ∀ r, 0 < w r := fun r => by
      simp only [w]
      rcases (hsm r).1.eq_or_lt with h | h
      · rw [← h]
        norm_num
      · nlinarith [(hsm r).2, mul_pos h hδ]
    have hGs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => G q.1 q.2 := by
      have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
      simp only [G, w]
      fun_prop
    have e0 : G 0 = id := by
      funext q
      simp [G, w, Real.smoothTransition.zero]
    have e1 : G 1 = g := by
      funext q
      simp [G, w, g, Real.smoothTransition.one]
    have key := arcBandValue_eq_of_maps (E := E) hι hfin hΓ hj hN hτ hγ hGs.contDiffOn
      (fun r q hq => ⟨hq.1, ?_⟩) (fun r _ q _ q' _ e => ?_) (fun r _ q hq => ?_)
      (fun r _ q _ => ⟨Iff.rfl, Iff.rfl⟩) fun r _ t _ s _ s' _ hlt => ?_
    · rwa [e0, e1, Function.comp_id] at key
    · have h1 : Real.smoothTransition r * (c - δ) ≥ Real.smoothTransition r * (-1) :=
        mul_le_mul_of_nonneg_left hlo (hsm r).1
      have h2 : Real.smoothTransition r * (c + δ) ≤ Real.smoothTransition r * 1 :=
        mul_le_mul_of_nonneg_left hhi (hsm r).1
      simp only [G]
      constructor <;>
        nlinarith [mul_le_mul_of_nonneg_left hq.2.1 (hw r).le,
          mul_le_mul_of_nonneg_left hq.2.2 (hw r).le]
    · simp only [G, Prod.mk.injEq] at e
      exact Prod.ext e.1 (mul_left_cancel₀ (hw r).ne' (by linarith [e.2]))
    · have hd : HasFDerivAt (G r)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (w r • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
        hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_mul (w r)).const_add _)
      rw [hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_rect q hq)]
      rintro ⟨x, y⟩ ⟨x', y'⟩ e
      simpa [(hw r).ne'] using e
    · simp only [G]
      linarith [mul_lt_mul_of_pos_left hlt (hw r)]
  -- interpolating in the strip
  set G : ℝ → ℝ × ℝ → ℝ × ℝ := fun r q =>
    (1 - Real.smoothTransition r) • g q + Real.smoothTransition r • Ψ (g q)
  have hgs : ContDiff ℝ ∞ g := by fun_prop
  have hGs : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => G q.1 q.2) (univ ×ˢ bandRect) := by
    have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    exact ((contDiff_const.sub (h.comp contDiff_fst)).smul
      (hgs.comp contDiff_snd)).contDiffOn.add ((h.comp contDiff_fst).contDiffOn.smul
        (hΨ.contDiffOn.comp (hgs.comp contDiff_snd).contDiffOn fun q hq => hgr _ hq.2))
  have hkey := arcBandValue_eq_of_maps (E := E) hι hfin hΓ hj hN hτ hβ' hGs
    (fun r q hq => (convex_Icc _ _).prod (convex_Icc _ _) (hgr q hq) (hΨ.mapsTo (hgr q hq))
      (sub_nonneg.2 (hsm r).2) (hsm r).1 (sub_add_cancel _ _))
    (fun r _ q hq q' hq' e => ?_) (fun r _ q hq => ?_) (fun r _ q hq => ?_)
    fun r _ t ht s hs s' hs' hlt => ?_
  · rw [hshrink β hβ, hshrink β' hβ']
    refine Eq.symm (Eq.trans ?_ (hkey.trans (arcBandValue_congr fun q hq => ?_)))
    · exact arcBandValue_congr fun q _ => by simp [G, Real.smoothTransition.zero]
    · simpa [G, Real.smoothTransition.one] using he _ (hgr q hq)
  · have := (hstrip _ (hsm r)).1 (hg q hq) (hg q' hq') e
    simp only [g, Prod.mk.injEq] at this
    exact Prod.ext this.1 (mul_left_cancel₀ hδ.ne' (by linarith [this.2]))
  · have hgd : HasFDerivAt g
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (δ • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_mul δ).const_add _)
    set u := Real.smoothTransition r
    have hd := (hgd.hasFDerivWithinAt.const_smul (1 - u)).add
      ((((hΨ.hasFDerivWithinAt (hgr q hq)).comp q hgd.hasFDerivWithinAt hgr)).const_smul u)
    rw [HasFDerivWithinAt.fderivWithin (f := G r) hd (uniqueDiffOn_rect q hq)]
    intro x y e
    refine sub_eq_zero.1 ?_
    have e' := sub_eq_zero.2 e
    rw [← map_sub] at e'
    have h := (hstrip u (hsm r)).2 (g q) (hg q hq) ((x - y).1, δ * (x - y).2) e'
    simp only [Prod.mk_eq_zero, mul_eq_zero, hδ.ne', false_or] at h
    exact Prod.ext h.1 h.2
  · set u := Real.smoothTransition r
    have hu := hsm r
    have h0 : q.1 = 0 → (Ψ (g q)).1 = 0 := fun h => by
      simp only [g, h]
      exact hΨ.fst_apply_of_keep h₀ (Or.inl rfl) (hgr q hq).2
    have h1 : q.1 = 1 → (Ψ (g q)).1 = 1 := fun h => by
      simp only [g, h]
      exact hΨ.fst_apply_of_keep h₀ (Or.inr rfl) (hgr q hq).2
    have hq0 : q.1 ≠ 0 → q.1 ≠ 1 → (Ψ (g q)).1 ∈ Ioo (0 : ℝ) 1 := fun a b => by
      have hne := mt (hΨ.end_iff _ (hgr q hq)).1 (by simp [g, a, b])
      rw [not_or] at hne
      exact ⟨lt_of_le_of_ne (hΨ.mapsTo (hgr q hq)).1.1 (Ne.symm hne.1),
        lt_of_le_of_ne (hΨ.mapsTo (hgr q hq)).1.2 hne.2⟩
    change ((1 - u) * q.1 + u * (Ψ (g q)).1 = 0 ↔ _) ∧ ((1 - u) * q.1 + u * (Ψ (g q)).1 = 1 ↔ _)
    by_cases a : q.1 = 0
    · simp [a, h0 a]
    by_cases b : q.1 = 1
    · simp [b, h1 b]
    have hm : (1 - u) * q.1 + u * (Ψ (g q)).1 ∈ Ioo (0 : ℝ) 1 :=
      (convex_Ioo (0 : ℝ) 1) ⟨lt_of_le_of_ne hq.1.1 (Ne.symm a), lt_of_le_of_ne hq.1.2 b⟩
        (hq0 a b) (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel _ _)
    exact ⟨iff_of_false hm.1.ne' a, iff_of_false hm.2.ne b⟩
  · set u := Real.smoothTransition r
    change (1 - u) * (c + δ * s) + u * (Ψ (t, c + δ * s)).2 <
      (1 - u) * (c + δ * s') + u * (Ψ (t, c + δ * s')).2
    have hlt' : c + δ * s < c + δ * s' := by linarith [mul_lt_mul_of_pos_left hlt hδ]
    have h2 : (Ψ (t, c + δ * s)).2 < (Ψ (t, c + δ * s')).2 := hΨ.strictMonoOn t ht
      (hgr _ (end_mem_bandRect ht hs)).2 (hgr _ (end_mem_bandRect ht hs')).2 hlt'
    rcases (hsm r).1.eq_or_lt with h | h
    · rw [show u = 0 from h.symm]
      linarith
    · nlinarith [mul_lt_mul_of_pos_left h2 h,
        mul_le_mul_of_nonneg_left hlt'.le (sub_nonneg.2 (hsm r).2)]

/-- **The value of an arc does not depend on the parameters of its band.** -/
theorem arcBandValue_eq_of_reparam (hι : IsEmbedding ι) (hfin : (range ι)ᶜ.Finite)
    (hΓ : IsSpinGroup ι j N p Γ)
    (hj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hN : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
    (β β' : ℝ × ℝ → Sbar × ℝ) (Ψ : ℝ × ℝ → ℝ × ℝ)
    (hβ : IsLinkParam (range ι)ᶜ Fin.elim0 (fun _ : Fin 1 => β))
    (hβ' : IsLinkParam (range ι)ᶜ Fin.elim0 (fun _ : Fin 1 => β'))
    (hΨ : IsRectReparam Ψ) (he : ∀ q ∈ bandRect, β' (Ψ q) = β q) :
    arcBandValue E β = arcBandValue E β' := by
  rcases (hΨ.end_iff _ (core_mem_bandRect (left_mem_Icc.2 zero_le_one))).2 (Or.inl rfl) with h | h
  · exact arcBandValue_eq_of_keep hι hfin hΓ hj hN hτ hβ hβ' hΨ he h
  · rw [arcBandValue_eq_of_keep (E := E) hι hfin hΓ hj hN hτ hβ
      (hβ'.comp_endFlip fun _ => true) hΨ.endFlip_comp (fun q hq => by
        simp [Function.comp_apply, endFlip_endFlip, he q hq]) (by simp [endFlip, h])]
    exact arcBandValue_comp_endFlip hι hfin hΓ hj hN hτ hβ'

end RogerYang.Classical

end Skein
