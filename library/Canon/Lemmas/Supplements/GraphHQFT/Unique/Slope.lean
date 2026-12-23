/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.InsertedCoupon
import Canon.Lemmas.Supplements.GraphHQFT.Unique.FramedLine
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Piece
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Tilt

/-!
# The slope of a framing

An arc in a piece of a manifold and the same arc in the whole manifold are given by boxes, where
points of the arc may be moved along it.  The framings of both boxes then differ by a part along the
arc, which is given by a smooth slope.

## Main definitions

* `Supplements.GraphHQFT.IsSlope`: the slope of curves along the middle line of a box.

## Main results

* `Supplements.GraphHQFT.exists_slope`: the slope where two boxes overlap.
* `Supplements.GraphHQFT.exists_arcSlope`: the slope along an arc that is shortened.
-/

open Set Function Filter Topology Manifold RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheory.GraphHQFT (IsThick)
open FurtherTheory.GraphHQFT.RibbonGraph (level_injective)
open FurtherTheorems.GraphHQFT (IsPiece exists_isLocalDiffeomorphAt bijective_mfderiv_of_isPreserving)
open FurtherTheorems.GraphHQFT.Thickening (continuous_mid fst_eq_zero_and_snd_eq mid mid_mem_box speed
  speed_comp)
open FieldTheoryResults.SurgeryHQFT (box)

variable {V W : HQFT.Cobordism.{0} 2} {j : V.W → W.W}

/-- **The slope of a framing.**  The boxes `A` and `B` run along the same line.  In the coordinates
of `B` the framing of `A` has a smooth slope along this line, if both framings have the same
direction there or lie in the same strip. -/
theorem exists_slope {A B : ℝ × ℝ × ℝ → W.W} {V O : Set (ℝ × ℝ × ℝ)} (hV : IsOpen V)
    (hi : InjOn A V) (hA : ∀ p ∈ V, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ A p)
    (hO : IsOpen O) (hB : ∀ p ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ B p)
    {T : Set ℝ} (hT : IsOpen T) (h : ∀ t ∈ T, mid t ∈ O ∧ ∃ t', mid t' ∈ V ∧
      A (mid t') = B (mid t) ∧
        (SameRay ℝ (speed fun z => A (1 / 2, t', z)) (speed fun z => B (1 / 2, t, z)) ∨
          ∀ᶠ z in 𝓝 (0 : ℝ), ∃ u, (1 / 2, u, z) ∈ V ∧ A (1 / 2, u, z) = B (1 / 2, t, z))) :
    ∃ m : ℝ → ℝ, ContDiffOn ℝ ∞ m T ∧ ∀ t ∈ T, ∀ t', mid t' ∈ V → A (mid t') = B (mid t) →
      (SameRay ℝ (speed fun z => A (1 / 2, t', z)) (speed fun z => B (1 / 2, t, z)) → m t = 0) ∧
      ∀ c : ℝ → ℝ × ℝ × ℝ, c 0 = mid t → HasDerivAt c (0, m t, 1) 0 →
        SameRay ℝ (speed fun z => A (1 / 2, t', z)) (speed fun z => B (c z)) := by
  let κ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := invFunOn A V ∘ B
  have hN : IsOpen (O ∩ B ⁻¹' (A '' V)) := ContinuousOn.isOpen_inter_preimage
    (fun y hy => (hB y hy).contMDiffAt.continuousAt.continuousWithinAt) hO
      (isOpen_image_of_isLocalDiffeomorphAt hV hA)
  have hκ : ∀ p ∈ O ∩ B ⁻¹' (A '' V),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ κ p := by
    rintro p ⟨hp, q, hq, hqp⟩
    exact IsLocalDiffeomorphAt.comp (hf := hB p hp)
      (hg := hqp ▸ isLocalDiffeomorphAt_invFunOn hV hi hq (hA q hq))
  have hκq : ∀ q ∈ V, ∀ p, A q = B p → κ p = q := fun q hq p hqp =>
    (congrArg _ hqp.symm).trans (hi.leftInvOn_invFunOn hq)
  have hm : ∀ t ∈ T, mid t ∈ O ∩ B ⁻¹' (A '' V) := fun t ht => by
    obtain ⟨h₁, t', h₂, h₃, -⟩ := h t ht
    exact ⟨h₁, _, h₂, h₃⟩
  let D : ℝ → ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := fun t => fderiv ℝ κ (mid t)
  have hD : ∀ t ∈ T, HasFDerivAt κ (D t) (mid t) ∧ Injective (D t) := fun t ht => by
    have h₁ := hκ _ (hm t ht)
    have h₂ := (contMDiffAt_iff_contDiffAt.1 h₁.contMDiffAt).differentiableAt (by simp)
    refine ⟨h₂.hasFDerivAt, ?_⟩
    change Injective (fderiv ℝ κ (mid t))
    rw [← mfderiv_eq_fderiv]
    exact (h₁.mfderivToContinuousLinearEquiv (by simp)).injective
  -- the directions of curves
  have hray : ∀ t ∈ T, ∀ t', mid t' ∈ V → A (mid t') = B (mid t) → ∀ (c : ℝ → ℝ × ℝ × ℝ) v,
      c 0 = mid t → HasDerivAt c v 0 → (SameRay ℝ (speed fun z => A (1 / 2, t', z))
        (speed fun z => B (c z)) ↔ SameRay ℝ (0, 0, 1) (D t v)) := by
    intro t ht t' ht' hAB c v hc hv
    have hAm := (hA _ ht').contMDiffAt.mdifferentiableAt (by simp)
    have h₁ : (fun z => B (c z)) =ᶠ[𝓝 0] fun z => A (κ (c z)) :=
      (hv.continuousAt.eventually_mem (hc ▸ hN.mem_nhds (hm t ht))).mono fun z hz =>
        (invFunOn_eq hz.2).symm
    have h₂ : speed (fun z => B (c z)) = speed fun z => A (κ (c z)) :=
      DFunLike.congr_fun h₁.mfderiv_eq (1 : ℝ)
    have h₃ : HasDerivAt (fun z => κ (c z)) (D t v) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (hc ▸ (hD t ht).1) hv
    rw [h₂, speed_comp (c := fun z => κ (c z)) (by rw [hc, hκq _ ht' _ hAB]) hAm h₃,
      speed_comp (c := fun z => (1 / 2, t', z)) rfl hAm (hasDerivAt_framing _ _ _)]
    exact ((hA _ ht').mfderivToContinuousLinearEquiv (by simp)).injective.sameRay_map_iff
  have hup : ∀ t ∈ T, ∃ a, a ≠ 0 ∧ D t (0, 1, 0) = (0, a, 0) := fun t ht => by
    have h₁ : HasDerivAt (fun t => κ (mid t)) (D t (0, 1, 0)) t :=
      (hD t ht).1.comp_hasDerivAt t ((hasDerivAt_const t (1 / 2 : ℝ)).prodMk
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))))
    obtain ⟨h₂, h₃⟩ := fst_eq_zero_and_snd_eq (b := 0) h₁ <| by
      filter_upwards [hT.mem_nhds ht] with u hu
      obtain ⟨-, t', ht', hAB, -⟩ := h u hu
      rw [hκq _ ht' _ hAB, zero_mul]
      exact ⟨rfl, rfl⟩
    refine ⟨_, fun hc => ?_, Prod.ext h₂ (Prod.ext rfl h₃)⟩
    simpa using (hD t ht).2 ((Prod.ext h₂ (Prod.ext hc h₃) : D t (0, 1, 0) = 0).trans
      (map_zero (D t)).symm)
  have hfr₀ : ∀ t ∈ T, SameRay ℝ (0, 0, 1) (D t (0, 0, 1)) → ∃ c > 0, D t (0, 0, 1) = (0, 0, c) :=
    fun t ht hs => by
      obtain ⟨c, hc, hct⟩ := hs.exists_pos_left (by simp) fun h₀ => by
        simpa using (hD t ht).2 (h₀.trans (map_zero (D t)).symm)
      exact ⟨c, hc, by simp [← hct]⟩
  have hfr : ∀ t ∈ T, ∃ b, ∃ c > 0, D t (0, 0, 1) = (0, b, c) := fun t ht => by
    obtain ⟨-, t', ht', hAB, hs | hz⟩ := h t ht
    · exact ⟨0, hfr₀ t ht ((hray t ht t' ht' hAB _ _ rfl (hasDerivAt_framing _ _ _)).1 hs)⟩
    · have h₁ : HasDerivAt (fun z => κ (1 / 2, t, z)) (D t (0, 0, 1)) 0 :=
        HasFDerivAt.comp_hasDerivAt (0 : ℝ) (hD t ht).1 (hasDerivAt_framing _ _ _)
      obtain ⟨h₂, h₃⟩ := fst_eq_zero_and_snd_eq (b := 1) h₁ <| hz.mono fun z ⟨u, hu, hz⟩ => by
        rw [hκq _ hu _ hz, one_mul]
        exact ⟨rfl, rfl⟩
      exact ⟨_, 1, one_pos, Prod.ext h₂ (Prod.ext rfl h₃)⟩
  refine ⟨fun t => -(D t (0, 0, 1)).2.1 / (D t (0, 1, 0)).2.1, fun t ht => ?_,
    fun t ht t' ht' hAB => ⟨fun hs => ?_, fun c hc hct => (hray t ht t' ht' hAB c _ hc hct).2 ?_⟩⟩
  · have hDc (v : ℝ × ℝ × ℝ) : ContDiffAt ℝ ∞ (fun t => D t v) t := by
      refine ContDiffAt.clm_apply (ContDiffAt.comp t ((contMDiffAt_iff_contDiffAt.1
        (hκ _ (hm t ht)).contMDiffAt).fderiv_right (by simp)) ?_) contDiffAt_const
      unfold mid
      fun_prop
    obtain ⟨a, ha, hat⟩ := hup t ht
    exact ((hDc (0, 0, 1)).snd.fst.neg.div (hDc (0, 1, 0)).snd.fst (by rwa [hat])).contDiffWithinAt
  · obtain ⟨c, -, hc⟩ := hfr₀ t ht ((hray t ht t' ht' hAB _ _ rfl (hasDerivAt_framing _ _ _)).1 hs)
    simp [hc]
  · obtain ⟨a, ha, hat⟩ := hup t ht
    obtain ⟨b, l, hl, hbl⟩ := hfr t ht
    have h₁ : D t (0, -b / a, 1) = l • (0, 0, 1) := by
      rw [show ((0, -b / a, 1) : ℝ × ℝ × ℝ) = (-b / a) • (0, 1, 0) + (0, 0, 1) by simp, map_add,
        map_smul, hat, hbl]
      simp [ha]
    simp only [hat, hbl, h₁]
    exact SameRay.sameRay_pos_smul_right _ hl

/-- The middle line of the box `B` runs along the line that the curves `d t` cross, and `m` is the
slope of these curves in the coordinates of `B`. -/
def IsSlope (B : ℝ × ℝ × ℝ → W.W) (d : ℝ → ℝ → W.W) (m : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1, B (mid t) = d t' 0 ∧
    ∀ c : ℝ → ℝ × ℝ × ℝ, c 0 = mid t → HasDerivAt c (0, m t, 1) 0 →
      (m t = 0 → ∀ z, c z = (1 / 2, t, z)) → SameRay ℝ (speed fun z => B (c z)) (speed (d t'))

theorem half_le_abs {e e' : Bool} (h : e' ≠ e) {t : ℝ} (ht : |t - level e| < 1 / 2) :
    1 / 2 ≤ |t - level e'| := by
  have h₁ : |level e - level e'| = 1 := by
    cases e <;> cases e' <;> first | exact (h rfl).elim | norm_num [level]
  have h₂ := abs_sub_le (level e) t (level e')
  rw [h₁, abs_sub_comm (level e) t] at h₂
  linarith

/-- **The slope along a shortened arc.**  The arc `A` of a piece is the arc `B` of the manifold,
where points are moved along the halves next to its ends in `E`.  There `B` is shortened, and both
have the same framing beyond the end.  Then the framing of `A` has a smooth slope along `B`. -/
theorem exists_arcSlope (H : IsPiece j) {F' F E : Set Bool} {A : ℝ × ℝ × ℝ → V.W}
    {B : ℝ × ℝ × ℝ → W.W} (hA : IsThick V F' A) (hB : IsThick W F B) (hE : ∀ e ∈ E, e ∉ F)
    (hl : ∀ p ∈ box, ∃ t ∈ Icc (0 : ℝ) 1, B p = j (A (p.1, t, p.2.2)) ∧ (t = p.2.1 ∨
      ∃ e ∈ E, |p.2.1 - level e| < 1 / 2 ∧ |t - level e| < 1 / 2))
    (he : ∀ e ∈ E, ∀ᶠ t in 𝓝 (level e), t ∉ Ioo (0 : ℝ) 1 → ∃ t' ∈ Icc (0 : ℝ) 1,
      (∀ e' ∈ F', t' ≠ level e') ∧ j (A (mid t')) = B (mid t) ∧
        SameRay ℝ (speed fun z => j (A (1 / 2, t', z))) (speed fun z => B (1 / 2, t, z))) :
    ∃ m : ℝ → ℝ, ContDiff ℝ ∞ m ∧ (∀ t ∉ Ioo (0 : ℝ) 1, m t = 0) ∧
      (∀ t, (∀ e ∈ E, 1 / 2 ≤ |t - level e|) → m t = 0) ∧
      IsSlope B (fun t z => j (A (1 / 2, t, z))) m := by
  obtain ⟨V', hV', hbV, hi, hd⟩ := exists_isLocalDiffeomorphAt hA
  obtain ⟨O, hO, hbO, -, hOd⟩ := exists_isLocalDiffeomorphAt hB
  have hjd : ∀ p ∈ V', IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (j ∘ A) p := fun p hp =>
    IsLocalDiffeomorphAt.comp (hf := hd p hp) (hg := isLocalDiffeomorphAt_of_bijective_mfderiv
      (n := ∞) (by simp) (((hd p hp).isInteriorPoint_iff (by simp)).1
        BoundarylessManifold.isInteriorPoint) (.of_forall fun w => H.contMDiff w)
          (bijective_mfderiv_of_isPreserving H.isPreserving _))
  -- inside the box the arc of the piece is not at its ends
  have hint : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Ioo (-1 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      B (1 / 2, t, z) = j (A (1 / 2, t', z)) → (1 / 2, t', z) ∈ V' := by
    intro t ht z hz t' ht' h
    have hp : ((1 / 2, t, z) : ℝ × ℝ × ℝ) ∈ box :=
      ⟨by norm_num, Ioo_subset_Icc_self ht, Ioo_subset_Icc_self hz⟩
    have hq : ((1 / 2, t', z) : ℝ × ℝ × ℝ) ∈ box := ⟨by norm_num, ht', Ioo_subset_Icc_self hz⟩
    have ht₀ : ∀ e, t ≠ level e := fun e => by
      cases e
      exacts [ht.1.ne', ht.2.ne]
    refine hbV _ hq fun e he hte => ?_
    obtain ⟨U, -, hbU, -, -, hA⟩ := hA
    have h₁ := (hA _ ⟨hbU hq, fun _ => ht'.1, fun _ => ht'.2⟩).2.1.2 ⟨e, he, hte⟩
    rw [H.mem_boundary_iff, ← h] at h₁
    rcases h₁ with h₁ | h₁
    · obtain ⟨U, -, hbU, -, -, hB⟩ := hB
      obtain ⟨e, -, he⟩ := (hB _ ⟨hbU hp, fun _ => ht.1.le, fun _ => ht.2.le⟩).2.1.1 h₁
      exact ht₀ e he
    · refine h₁ (mem_interior_iff_mem_nhds.2 ?_)
      rw [← (hOd _ (hbO _ hp fun e _ => ht₀ e)).map_nhds_eq']
      have h₂ : box ∈ 𝓝 ((1 / 2, t, z) : ℝ × ℝ × ℝ) := prod_mem_nhds
        (Icc_mem_nhds (by norm_num) (by norm_num)) (prod_mem_nhds (Icc_mem_nhds ht.1 ht.2)
          (Icc_mem_nhds hz.1 hz.2))
      refine mem_map.2 (mem_of_superset h₂ fun q hq => ?_)
      obtain ⟨u, -, hu, -⟩ := hl q hq
      exact ⟨_, hu.symm⟩
  -- where the framings can be compared
  let P : ℝ → Prop := fun t => mid t ∈ O ∧ ∃ t' ∈ Icc (0 : ℝ) 1, mid t' ∈ V' ∧
    j (A (mid t')) = B (mid t) ∧
      (SameRay ℝ (speed fun z => j (A (1 / 2, t', z))) (speed fun z => B (1 / 2, t, z)) ∨
        ∀ᶠ z in 𝓝 (0 : ℝ), ∃ u, (1 / 2, u, z) ∈ V' ∧ j (A (1 / 2, u, z)) = B (1 / 2, t, z))
  have hP : ∀ t ∈ Ioo (0 : ℝ) 1, P t := fun t ht => by
    have hb := mid_mem_box (Ioo_subset_Icc_self ht)
    obtain ⟨t', ht', h, -⟩ := hl (mid t) hb
    refine ⟨hbO _ hb fun e _ => ?_, t', ht', hint t ht 0 (by norm_num) t' ht' h, h.symm, .inr ?_⟩
    · cases e
      exacts [ht.1.ne', ht.2.ne]
    · filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos] with z hz
      obtain ⟨u, hu, h, -⟩ := hl (1 / 2, t, z) ⟨hb.1, hb.2.1, Ioo_subset_Icc_self hz⟩
      exact ⟨u, hint t ht z hz u hu h, h.symm⟩
  let T : Set ℝ := {t | ∀ᶠ u in 𝓝 t, P u}
  obtain ⟨m₀, hm₀, hm⟩ := exists_slope hV' (H.isClosedEmbedding.injective.comp_injOn hi) hjd hO hOd
    (T := T) isOpen_setOfPred_eventually_nhds fun t ht => by
      obtain ⟨h₁, t', -, h₂⟩ := ht.self_of_nhds
      exact ⟨h₁, t', h₂⟩
  have hfar : ∀ t ∈ Icc (0 : ℝ) 1, (∀ e ∈ E, 1 / 2 ≤ |t - level e|) → ∀ z ∈ Icc (-1 : ℝ) 1,
      B (1 / 2, t, z) = j (A (1 / 2, t, z)) := fun t ht h z hz => by
    obtain ⟨_, -, h', rfl | ⟨e, he, ht', -⟩⟩ := hl (1 / 2, t, z) ⟨by norm_num, ht, hz⟩
    exacts [h', (ht'.not_ge (h e he)).elim]
  have hfar' : ∀ t ∈ Icc (0 : ℝ) 1, (∀ e ∈ E, 1 / 2 ≤ |t - level e|) →
      (speed fun z => j (A (1 / 2, t, z))) = speed fun z => B (1 / 2, t, z) := fun t ht h => by
    have h₁ : (fun z => j (A (1 / 2, t, z))) =ᶠ[𝓝 0] fun z => B (1 / 2, t, z) := by
      filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos] with z hz
        using (hfar t ht h z hz).symm
    exact DFunLike.congr_fun h₁.mfderiv_eq (1 : ℝ)
  let m : ℝ → ℝ := indicator (Ioo 0 1) m₀
  have hm₁ : ∀ t, (∀ e ∈ E, 1 / 2 ≤ |t - level e|) → m t = 0 := fun t h => by
    refine indicator_apply_eq_zero.2 fun ht => ?_
    have ht' := Ioo_subset_Icc_self ht
    have h₁ := hfar t ht' h 0 (by norm_num)
    exact (hm t (eventually_of_mem (isOpen_Ioo.mem_nhds ht) hP) t
      (hint t ht 0 (by norm_num) t ht' h₁) h₁.symm).1 (hfar' t ht' h ▸ .refl _)
  have hS : ∀ t ∈ Icc (0 : ℝ) 1, (t ∈ T ∧ m =ᶠ[𝓝 t] m₀) ∨
      ∀ᶠ u in 𝓝 t, ∀ e ∈ E, 1 / 2 ≤ |u - level e| := fun t ht => by
    by_cases ht₀ : t ∈ Ioo (0 : ℝ) 1
    · have h := isOpen_Ioo.mem_nhds ht₀
      exact .inl ⟨eventually_of_mem h hP, eventually_of_mem h fun u hu => indicator_of_mem hu _⟩
    obtain ⟨e, rfl⟩ : ∃ e, t = level e := by
      rcases ht.1.eq_or_lt with h | h
      · exact ⟨false, h.symm⟩
      · exact ⟨true, ht.2.antisymm (not_lt.1 fun h' => ht₀ ⟨h, h'⟩)⟩
    by_cases he' : e ∈ E
    · have h₁ : ∀ᶠ t in 𝓝 (level e), P t ∧ (t ∉ Ioo (0 : ℝ) 1 → ∃ t', mid t' ∈ V' ∧
          j (A (mid t')) = B (mid t) ∧
            SameRay ℝ (speed fun z => j (A (1 / 2, t', z))) (speed fun z => B (1 / 2, t, z))) := by
        filter_upwards [he e he', continuous_mid.continuousAt.eventually_mem (hO.mem_nhds (hbO _
          (mid_mem_box ht) fun e' h h' => hE e he' (level_injective h' ▸ h)))] with t h₁ h₂
        by_cases ht : t ∈ Ioo (0 : ℝ) 1
        · exact ⟨hP t ht, fun h => (h ht).elim⟩
        · obtain ⟨t', ht', h₃, h₄, h₅⟩ := h₁ ht
          have h₆ := hbV _ (mid_mem_box ht') h₃
          exact ⟨⟨h₂, t', ht', h₆, h₄, .inl h₅⟩, fun _ => ⟨t', h₆, h₄, h₅⟩⟩
      refine .inl ⟨h₁.mono fun _ h => h.1, h₁.eventually_nhds.mono fun u hu => ?_⟩
      by_cases hu' : u ∈ Ioo (0 : ℝ) 1
      · exact indicator_of_mem hu' _
      · obtain ⟨t', h₂, h₃, h₄⟩ := hu.self_of_nhds.2 hu'
        exact (indicator_of_notMem hu' _).trans
          ((hm u (hu.mono fun _ h => h.1) t' h₂ h₃).1 h₄).symm
    · refine .inr ?_
      filter_upwards [Metric.ball_mem_nhds (level e) (half_pos one_pos)] with u hu e' he''
      refine half_le_abs ?_ hu
      rintro rfl
      exact he' he''
  refine ⟨m, contDiff_iff_contDiffAt.2 fun t => ?_, fun t ht => indicator_of_notMem ht _, hm₁,
    fun t ht => ?_⟩
  · by_cases ht : t ∈ Icc (0 : ℝ) 1
    · rcases hS t ht with ⟨h₁, h₂⟩ | h
      · exact (hm₀.contDiffAt
          (isOpen_setOfPred_eventually_nhds.mem_nhds h₁)).congr_of_eventuallyEq h₂
      · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq (h.mono hm₁)
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with u hu
        using indicator_of_notMem (fun h => hu (Ioo_subset_Icc_self h)) _
  · rcases hS t ht with ⟨h₁, h₂⟩ | h
    · obtain ⟨-, t', ht', hV, h, -⟩ := h₁.self_of_nhds
      refine ⟨t', ht', h.symm, fun c hc hct _ => ((hm t h₁ t' hV h).2 c hc ?_).symm⟩
      rwa [← h₂.self_of_nhds]
    · have h := h.self_of_nhds
      refine ⟨t, ht, hfar t ht h 0 (by norm_num), fun c _ _ hc => ?_⟩
      simp only [hc (hm₁ t h), hfar' t ht h]
      exact .refl _

end Supplements.GraphHQFT

end
