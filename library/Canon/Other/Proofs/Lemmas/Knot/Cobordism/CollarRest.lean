import Canon.Other.Proofs.Lemmas.Knot.Cobordism.SeamIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.StackAssoc

/-!
# Isotopies of collared cobordisms can rest near the ends

An isotopy relative to the boundary between collared cobordisms can be made to rest near both
ends: stack a product on either side, run the isotopy in the middle and flatten it at the two
seams by a pinch of time.

## Main results

* `LinkCobordism.isIsotopicRelCollars_iff_isIsotopicRelBoundary`.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link}

/-- A family that starts at the identity and keeps the slab keeps the two sides of it. -/
theorem side_iff {F : ℝ → SpaceTime ≃ SpaceTime}
    (hF : ContDiff ℝ ∞ fun q : ℝ × SpaceTime => F q.1 q.2) (h0 : F 0 = Equiv.refl SpaceTime)
    (hslab : ∀ s p, (F s p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1) (s : ℝ) (p : SpaceTime) :
    ((F s p).2 < 0 ↔ p.2 < 0) ∧ ((F s p).2 ≤ 1 ↔ p.2 ≤ 1) := by
  have hcont : Continuous fun τ => (F τ p).2 :=
    continuous_snd.comp (hF.continuous.comp (continuous_id.prodMk continuous_const))
  have hstart : (F 0 p).2 = p.2 := by rw [h0]; rfl
  by_cases hp : p.2 ∈ Icc (0 : ℝ) 1
  · have h := (hslab s p).2 hp
    exact ⟨iff_of_false (not_lt.2 h.1) (not_lt.2 hp.1), iff_of_true h.2 hp.2⟩
  have hout : ∀ τ, (F τ p).2 ∉ Icc (0 : ℝ) 1 := fun τ => mt (hslab τ p).1 hp
  rcases lt_or_ge p.2 0 with hneg | hnn
  · have h : (F s p).2 < 0 := by
      by_contra hc
      obtain ⟨τ, hτ⟩ := intermediate_value_univ 0 s hcont
        (show (0 : ℝ) ∈ Icc (F 0 p).2 (F s p).2 from ⟨by rw [hstart]; exact hneg.le, not_lt.1 hc⟩)
      exact hout τ (show (fun τ => (F τ p).2) τ ∈ _ by rw [hτ]; exact ⟨le_rfl, zero_le_one⟩)
    exact ⟨iff_of_true h hneg, iff_of_true (h.le.trans zero_le_one) (hneg.le.trans zero_le_one)⟩
  · have hbig : 1 < p.2 := not_le.1 fun h => hp ⟨hnn, h⟩
    have h : 1 < (F s p).2 := by
      by_contra hc
      obtain ⟨τ, hτ⟩ := intermediate_value_univ s 0 hcont
        (show (1 : ℝ) ∈ Icc (F s p).2 (F 0 p).2 from ⟨not_lt.1 hc, by rw [hstart]; exact hbig.le⟩)
      exact hout τ (show (fun τ => (F τ p).2) τ ∈ _ by rw [hτ]; exact ⟨zero_le_one, le_rfl⟩)
    exact ⟨iff_of_false (by linarith) (by linarith), iff_of_false (not_le.2 h) (not_le.2 hbig)⟩

private theorem isSeamFamily_refl (c : ℝ) : IsSeamFamily c fun _ => Equiv.refl SpaceTime :=
  ⟨contDiff_snd, contDiff_snd, fun _ _ => rfl, fun _ _ => Iff.rfl⟩

/-- With a product stacked below, an isotopy relative to the boundary can rest near the lower
end. -/
private theorem exists_restBelow {S S' : LinkCobordism L₀ L₁} (hS : S.IsCollared)
    (hS' : S'.IsCollared) (h : S.IsIsotopicRelBoundary S') :
    ∃ (K : ℝ → SpaceTime ≃ SpaceTime) (b : ℝ), 0 < b ∧
      ContDiff ℝ ∞ (fun q : ℝ × SpaceTime => K q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × SpaceTime => (K q.1).symm q.2) ∧ K 0 = Equiv.refl SpaceTime ∧
      (∀ s x, K s (x, 0) = (x, 0) ∧ K s (x, 1) = (x, 1)) ∧
      (∀ s p, (K s p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1) ∧
      K 1 '' (stack (product L₀) S (isCollared_product L₀) hS).carrier =
        (stack (product L₀) S' (isCollared_product L₀) hS').carrier ∧
      (∀ p u v, (stack (product L₀) S (isCollared_product L₀) hS).IsPositiveFrame p u v →
        (stack (product L₀) S' (isCollared_product L₀) hS').IsPositiveFrame (K 1 p)
          (fderiv ℝ (K 1) p u) (fderiv ℝ (K 1) p v)) ∧
      ∀ s p, p.2 ≤ b → K s p = p := by
  obtain ⟨F, hF, hG, h0, hends, hslab, himg, hpos⟩ := h
  obtain ⟨a, ha, -, hlo, -⟩ := hS.exists_isProductAt
  obtain ⟨a', ha', -, hlo', -⟩ := hS'.exists_isProductAt
  have hP := isCollared_product L₀
  have hd : Differentiable ℝ (F 1) := (contDiff_apply_one hF).differentiable (by simp)
  set η := min (min a a' / 2) (1 / 4) with hη
  have hη0 : 0 < η := lt_min (half_pos (lt_min ha ha')) (by norm_num)
  have hη4 : η ≤ 1 / 4 := min_le_right _ _
  have hη2 : 2 * η ≤ min a a' := by linarith [min_le_left (min a a' / 2) (1 / 4)]
  have band : ∀ {R : LinkCobordism L₀ L₁} (hR : R.IsCollared),
      (∀ t ∈ Icc 0 (min a a'), R.IsProductAt L₀ t) → ∀ t ∈ Icc (1 / 2 - η) (1 / 2 + η),
      (stack (product L₀) R hP hR).IsProductAt L₀ t := fun {R} hR hl t ht => by
    rcases le_or_gt t (1 / 2) with h | h
    · exact (isProductAt_product L₀ ⟨by linarith [ht.1], by linarith⟩).stack_lower hP hR h
    · exact (hl _ ⟨by linarith, by linarith [ht.2]⟩).stack_upper hP hR h.le
  have hU := band hS fun t ht => hlo t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have hU' := band hS' fun t ht => hlo' t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  have hmid : (1 / 2 : ℝ) ∈ Icc (1 / 2 - η) (1 / 2 + η) := ⟨by linarith, by linarith⟩
  have hB : IsSeamFamily (1 / 2) (halved 1 F) := by
    refine ⟨contDiff_halved hF, contDiff_halved_symm hG, fun s x => ?_, fun s p => ?_⟩
    · show ((F s (x, 2 * (1 / 2) - 1)).1, ((F s (x, 2 * (1 / 2) - 1)).2 + 1) / 2) = _
      norm_num [(hends s x).1]
    · show ((F s (p.1, 2 * p.2 - 1)).2 + 1) / 2 < 1 / 2 ↔ p.2 < 1 / 2
      have hs := (side_iff hF h0 hslab s (p.1, 2 * p.2 - 1)).1
      constructor <;> intro h'
      · linarith [hs.1 (by linarith)]
      · linarith [hs.2 (show 2 * p.2 - 1 < 0 by linarith)]
  obtain ⟨K, hK, hK', hK0, hKends, hKslab, hKimg, hKpos, hKlow, -⟩ :=
    exists_joined_isotopy (T := stack (product L₀) S hP hS) (T' := stack (product L₀) S' hP hS')
      hη0 (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) (isSliceAt_stack hP hS)
      (isSliceAt_stack hP hS') (fun x t ht => (hU t ht).mem_iff x)
      (fun x t ht => (hU' t ht).mem_iff x) (isSeamFamily_refl _) hB rfl
      (by ext p <;> simp [halved, h0]) (fun _ _ => rfl)
      (fun s x => by
        show ((F s (x, 2 * 1 - 1)).1, ((F s (x, 2 * 1 - 1)).2 + 1) / 2) = _
        norm_num [(hends s x).2])
      (fun _ _ _ => Iff.rfl)
      (fun s p hp => by
        show ((F s (p.1, 2 * p.2 - 1)).2 + 1) / 2 ≤ 1 ↔ p.2 ≤ 1
        have hs := (side_iff hF h0 hslab s (p.1, 2 * p.2 - 1)).2
        constructor <;> intro h'
        · linarith [hs.1 (by linarith)]
        · linarith [hs.2 (show 2 * p.2 - 1 ≤ 1 by linarith)])
      (fun ⟨x, t⟩ ht => by
        rcases ht.lt_or_eq with h | rfl
        · show (x, t) ∈ _ ↔ _
          rw [mem_stack_lower hP hS' h, mem_stack_lower hP hS h]
        · exact ((hU' _ hmid).mem_iff x).trans ((hU _ hmid).mem_iff x).symm)
      (fun ⟨x, t⟩ ht => by
        rcases ht.lt_or_eq with h | rfl
        · have hgt : 1 / 2 < (halved 1 F 1 (x, t)).2 :=
            not_le.1 (mt (hB.le_iff 1 (x, t)).1 (not_le.2 h))
          show halved 1 F 1 (x, t) ∈ stackCarrier (product L₀) S' ↔
            (x, t) ∈ stackCarrier (product L₀) S
          rw [mem_stackCarrier, mem_stackCarrier, or_iff_right fun hl => not_le.2 hgt (time_lower hl).2,
            or_iff_right fun hl => not_le.2 h (time_lower hl).2, ← himg]
          rw [halved, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
          exact (F 1).injective.mem_set_image
        · rw [hB.eq_self]
          exact ((hU' _ hmid).mem_iff x).trans ((hU _ hmid).mem_iff x).symm)
      (fun ⟨x, t⟩ u v ht hp => by
        simp only [Equiv.coe_refl, id_eq, fderiv_id, ContinuousLinearMap.coe_id']
        rw [pos_stack_lower hP hS' ht]
        exact (pos_stack_lower hP hS ht).1 hp)
      (fun ⟨x, t⟩ u v ht hp => by
        have hq : rescale 1 (x, t) ∈ S.carrier := by
          have := (mem_stack_upper hP hS ht).1 (mem_carrier_of_isPositiveFrame _ hp)
          simpa [rescale_apply] using this
        have hq' : rescale 1 (halved 1 F 1 (x, t)) ∈ S'.carrier := by
          rw [← himg, halved, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
          exact mem_image_of_mem _ hq
        show stackPositive (product L₀) S' _ _ _
        rw [stackPositive_upper hP hS' hq', stretch_fderiv_halved hd, stretch_fderiv_halved hd]
        simpa [halved] using hpos _ _ _ ((stackPositive_upper hP hS hq u v).1 hp))
  exact ⟨K, 1 / 2 - η, by linarith, hK, hK', hK0, hKends, hKslab, hKimg, hKpos,
    fun s p hp => hKlow s p hp rfl⟩

/-- Between collared cobordisms an isotopy relative to the boundary gives one fixed near the
ends. -/
theorem IsIsotopicRelBoundary.isIsotopicRelCollars {S S' : LinkCobordism L₀ L₁}
    (h : S.IsIsotopicRelBoundary S') (hS : S.IsCollared) (hS' : S'.IsCollared) :
    S.IsIsotopicRelCollars S' := by
  obtain ⟨K, b, hb, hK, hK', hK0, hends, hslab, himg, hpos, hrest⟩ := exists_restBelow hS hS' h
  have hP := isCollared_product L₀
  have hQ := isCollared_product L₁
  have hU := isCollared_stack hP hS
  have hU' := isCollared_stack hP hS'
  refine ((isIsotopic_stack_product_left hS).symm.trans
    (isIsotopic_stack_product_right hU).symm).trans (IsIsotopicRelCollars.trans ?_
      ((isIsotopic_stack_product_right hU').trans (isIsotopic_stack_product_left hS')))
  obtain ⟨a, ha, -, -, hhi⟩ := hU.exists_isProductAt
  obtain ⟨a', ha', -, -, hhi'⟩ := hU'.exists_isProductAt
  have hd : Differentiable ℝ (K 1) := (contDiff_apply_one hK).differentiable (by simp)
  set U := stack (product L₀) S hP hS
  set U' := stack (product L₀) S' hP hS'
  set η := min (min a a' / 2) (1 / 4) with hη
  have hη0 : 0 < η := lt_min (half_pos (lt_min ha ha')) (by norm_num)
  have hη4 : η ≤ 1 / 4 := min_le_right _ _
  have hη2 : 2 * η ≤ min a a' := by linarith [min_le_left (min a a' / 2) (1 / 4)]
  have band : ∀ {R : LinkCobordism L₀ L₁} (hR : R.IsCollared),
      (∀ t ∈ Icc (1 - min a a') 1, R.IsProductAt L₁ t) → ∀ t ∈ Icc (1 / 2 - η) (1 / 2 + η),
      (stack R (product L₁) hR hQ).IsProductAt L₁ t := fun {R} hR hh t ht => by
    rcases le_or_gt t (1 / 2) with h | h
    · exact (hh _ ⟨by linarith [ht.1], by linarith⟩).stack_lower hR hQ h
    · exact (isProductAt_product L₁ ⟨by linarith, by linarith [ht.2]⟩).stack_upper hR hQ h.le
  have hV := band hU fun t ht => hhi t ⟨by linarith [ht.1, min_le_left a a'], ht.2⟩
  have hV' := band hU' fun t ht => hhi' t ⟨by linarith [ht.1, min_le_right a a'], ht.2⟩
  have hmid : (1 / 2 : ℝ) ∈ Icc (1 / 2 - η) (1 / 2 + η) := ⟨by linarith, by linarith⟩
  have hA : IsSeamFamily (1 / 2) (halved 0 K) := by
    refine ⟨contDiff_halved hK, contDiff_halved_symm hK', fun s x => ?_, fun s p => ?_⟩
    · show ((K s (x, 2 * (1 / 2) - 0)).1, ((K s (x, 2 * (1 / 2) - 0)).2 + 0) / 2) = _
      norm_num [(hends s x).2]
    · show ((K s (p.1, 2 * p.2 - 0)).2 + 0) / 2 < 1 / 2 ↔ p.2 < 1 / 2
      have hne : (K s (p.1, 2 * p.2 - 0)).2 = 1 ↔ 2 * p.2 - 0 = 1 := by
        constructor <;> intro h'
        · have e : K s (p.1, 2 * p.2 - 0) = K s ((K s (p.1, 2 * p.2 - 0)).1, 1) := by
            rw [(hends s _).2]; exact Prod.ext rfl h'
          exact congrArg Prod.snd ((K s).injective e)
        · rw [h', (hends s _).2]
      have hs := (side_iff hK hK0 hslab s (p.1, 2 * p.2 - 0)).2
      constructor <;> intro h'
      · rcases (hs.1 (by linarith)).lt_or_eq with h'' | h''
        · linarith
        · linarith [hne.2 h'']
      · rcases (hs.2 (show 2 * p.2 - 0 ≤ 1 by linarith)).lt_or_eq with h'' | h''
        · linarith
        · linarith [hne.1 h'']
  obtain ⟨J, hJ, hJ', hJ0, -, -, hJimg, hJpos, hJlow, hJhigh, -⟩ :=
    exists_joined_isotopy (T := stack U (product L₁) hU hQ) (T' := stack U' (product L₁) hU' hQ)
      hη0 (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) (isSliceAt_stack hU hQ)
      (isSliceAt_stack hU' hQ) (fun x t ht => (hV t ht).mem_iff x)
      (fun x t ht => (hV' t ht).mem_iff x) hA (isSeamFamily_refl _)
      (by ext p <;> simp [halved, hK0]) rfl
      (fun s x => by
        show ((K s (x, 2 * 0 - 0)).1, ((K s (x, 2 * 0 - 0)).2 + 0) / 2) = _
        norm_num [(hends s x).1])
      (fun _ _ => rfl)
      (fun s p hp => by
        show 0 ≤ ((K s (p.1, 2 * p.2 - 0)).2 + 0) / 2 ↔ 0 ≤ p.2
        have hs := (side_iff hK hK0 hslab s (p.1, 2 * p.2 - 0)).1
        constructor <;> intro h' <;> refine not_lt.1 fun h'' => ?_
        · linarith [hs.2 (show 2 * p.2 - 0 < 0 by linarith)]
        · linarith [hs.1 (by linarith)])
      (fun _ _ _ => Iff.rfl)
      (fun ⟨x, t⟩ ht => by
        rcases ht.lt_or_eq with h | rfl
        · have hlt : (halved 0 K 1 (x, t)).2 < 1 / 2 := (hA.lt_iff 1 (x, t)).2 h
          show halved 0 K 1 (x, t) ∈ stackCarrier U' (product L₁) ↔
            (x, t) ∈ stackCarrier U (product L₁)
          rw [mem_stackCarrier, mem_stackCarrier, or_iff_left fun hu => not_le.2 hlt (time_upper hu).1,
            or_iff_left fun hu => not_le.2 h (time_upper hu).1, ← himg]
          rw [halved, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
          exact (K 1).injective.mem_set_image
        · rw [hA.eq_self]
          exact ((hV' _ hmid).mem_iff x).trans ((hV _ hmid).mem_iff x).symm)
      (fun ⟨x, t⟩ ht => by
        rcases ht.lt_or_eq with h | rfl
        · show (x, t) ∈ _ ↔ _
          rw [mem_stack_upper hU' hQ h, mem_stack_upper hU hQ h]
        · exact ((hV' _ hmid).mem_iff x).trans ((hV _ hmid).mem_iff x).symm)
      (fun ⟨x, t⟩ u v ht hp => by
        have hq : rescale 0 (x, t) ∈ U.carrier := by
          have := (mem_stack_lower hU hQ ht).1 (mem_carrier_of_isPositiveFrame _ hp)
          simpa [rescale_apply] using this
        have hq' : rescale 0 (halved 0 K 1 (x, t)) ∈ U'.carrier := by
          rw [← himg, halved, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
          exact mem_image_of_mem _ hq
        show stackPositive U' (product L₁) _ _ _
        rw [stackPositive_lower hU' hQ hq', stretch_fderiv_halved hd, stretch_fderiv_halved hd]
        simpa [halved] using hpos _ _ _ ((stackPositive_lower hU hQ hq u v).1 hp))
      (fun ⟨x, t⟩ u v ht hp => by
        simp only [Equiv.coe_refl, id_eq, fderiv_id, ContinuousLinearMap.coe_id']
        rw [pos_stack_upper hU' hQ ht]
        exact (pos_stack_upper hU hQ ht).1 hp)
  refine ⟨J, hJ, hJ', hJ0, ⟨min (b / 2) (1 / 2 - η), lt_min (half_pos hb) (by linarith),
    fun s p hp => ?_⟩, hJimg, hJpos⟩
  have h1 := min_le_left (b / 2) (1 / 2 - η)
  have h2 := min_le_right (b / 2) (1 / 2 - η)
  rw [mem_Icc, not_and_or, not_le, not_le] at hp
  rcases hp with hp | hp
  · refine hJlow s p (by linarith) ?_
    rw [halved, Equiv.trans_apply, Equiv.trans_apply,
      hrest s _ (show 2 * p.2 - 0 ≤ b by linarith), Equiv.symm_apply_apply]
  · exact hJhigh s p (by linarith) rfl

/-- Between collared cobordisms isotopy fixed near the ends is isotopy relative to the
boundary. -/
theorem isIsotopicRelCollars_iff_isIsotopicRelBoundary {S S' : LinkCobordism L₀ L₁}
    (hS : S.IsCollared) (hS' : S'.IsCollared) :
    S.IsIsotopicRelCollars S' ↔ S.IsIsotopicRelBoundary S' :=
  ⟨fun h => h.isIsotopicRelBoundary, fun h => h.isIsotopicRelCollars hS hS'⟩

end Canon.LinkCobordism

end
