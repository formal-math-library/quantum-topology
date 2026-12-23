import Canon.Other.Proofs.Lemmas.Knot.BridgeSum.Position
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumExists

/-!
# The upper bound for the bridge number of a sum

Two minimal knots in cap normal form are cut and joined along the plane `x = 0`: the round caps
cancel one maximum and one minimum.
-/

noncomputable section

open scoped ContDiff Topology
open Set Real Function Filter

namespace Canon.Knot

/-- Two knots have a connected sum with one maximum fewer than their two bridge numbers
together. -/
theorem exists_isConnectedSum_bridgeNumber_add_one_le (K₁ K₂ : Knot) :
    ∃ K : Knot, IsConnectedSum K₁ K₂ K ∧
      K.bridgeNumber + 1 ≤ K₁.bridgeNumber + K₂.bridgeNumber := by
  obtain ⟨A, hA₁, hA, hAM, hAP⟩ := K₁.exists_isCapped_peaks_le_bridgeNumber
  obtain ⟨C, hC₁, hC, hCM, hCP⟩ := K₂.exists_isCapped_peaks_le_bridgeNumber
  obtain ⟨L, ⟨M₁, M₂, M, h₁, h₂, h₃, h₄⟩, hLc⟩ := exists_isConnectedSum_of_isCapped hA hC
  refine ⟨L, ⟨M₁, M₂, M, hA₁.trans h₁, hC₁.trans h₂, h₃, h₄⟩, ?_⟩
  set a : ℝ → ℝ := fun t => A.curve t 0
  set c : ℝ → ℝ := fun t => C.curve t 0
  set B : ℝ → ℝ := (fun t => -c t) ∘ (CircleReparam.shift (1 / 2)).toOrderIso
  set l : ℝ → ℝ := fun t => L.curve t 0
  have hca : Periodic a 1 := A.periodic_curve.comp fun p => p 0
  have hcn : Periodic (fun t => -c t) 1 := C.periodic_curve.comp fun p => -p 0
  have hB : ∀ t, B t = -c (t + 1 / 2) := fun t => rfl
  have hBper : Periodic B 1 := fun t => by
    rw [hB, hB, show t + 1 + 1 / 2 = t + 1 / 2 + 1 by ring]
    exact hcn _
  have hBM : HasSimpleCriticalPoints B := hCM.neg.comp (C.contDiff_curve_apply 0).neg
    (CircleReparam.shift (1 / 2)).smooth (CircleReparam.shift (1 / 2)).deriv_pos
  have hl : ∀ t : ℝ, l t = if 1 / 4 ≤ ‖(t : UnitAddCircle)‖ then a t else B t := fun t => by
    simp only [l, a, hB, c, hLc]
    split_ifs <;> simp
  have hn : Continuous fun t : ℝ => ‖(t : UnitAddCircle)‖ :=
    continuous_norm.comp (AddCircle.continuous_mk' _)
  have hcap : ∀ (J : Knot), J.IsCapped → ∀ t : ℝ, ‖(t : UnitAddCircle)‖ ≤ 1 / 3 →
      J.curve t 0 = unknot.curve t 0 := fun J hJ t ht => by rw [(hJ.apply t).1 ht]
  have hmid : ∀ t : ℝ, 1 / 6 ≤ ‖(t : UnitAddCircle)‖ → ‖(t : UnitAddCircle)‖ ≤ 1 / 3 →
      a t = B t := fun t h6 h3 => by
    rw [hB]
    simp only [a, c]
    rw [hcap A hA t h3, hcap C hC (t + 1 / 2) (by rw [norm_coe_add_half]; linarith),
      unknot_curve, unknot_curve, show 2 * π * (t + 1 / 2) = 2 * π * t + π by ring]
    simp
  have hevA : ∀ t : ℝ, 1 / 6 < ‖(t : UnitAddCircle)‖ → l =ᶠ[𝓝 t] a := fun t ht => by
    filter_upwards [hn.continuousAt.eventually_const_lt ht] with s hs
    rw [hl]
    split_ifs with h
    · rfl
    · exact (hmid s hs.le (by linarith)).symm
  have hevB : ∀ t : ℝ, ‖(t : UnitAddCircle)‖ < 1 / 4 → l =ᶠ[𝓝 t] B := fun t ht => by
    filter_upwards [hn.continuousAt.eventually_lt_const ht] with s hs
    rw [hl, if_neg hs.not_ge]
  have hor : ∀ t : ℝ, l =ᶠ[𝓝 t] a ∨ l =ᶠ[𝓝 t] B := fun t => by
    rcases lt_or_ge (1 / 6 : ℝ) ‖(t : UnitAddCircle)‖ with h | h
    · exact .inl (hevA t h)
    · exact .inr (hevB t (by linarith))
  have hlM : HasSimpleCriticalPoints l := fun t ht => by
    rcases hor t with h | h <;> rw [h.deriv.deriv_eq] <;> rw [h.deriv_eq] at ht
    exacts [hAM t ht, hBM t ht]
  have htop : ((0 : ℝ) : UnitAddCircle) ∈ peaks a := by
    rw [coe_mem_peaks hca]
    have : ∀ᶠ t : ℝ in 𝓝 0, ‖(t : UnitAddCircle)‖ ≤ 1 / 3 := by
      filter_upwards [hn.continuousAt.eventually_lt_const
        (show ‖((0 : ℝ) : UnitAddCircle)‖ < 1 / 3 by simp)] with t ht using ht.le
    filter_upwards [this] with t ht
    simp only [a]
    rw [hcap A hA t ht, hcap A hA 0 (by simp), unknot_curve, unknot_curve]
    simpa using cos_le_one (2 * π * t)
  have hsub : peaks l ⊆ (peaks a \ {((0 : ℝ) : UnitAddCircle)}) ∪ peaks B := by
    rintro - ⟨t, ht, rfl⟩
    rcases le_or_gt (1 / 4 : ℝ) ‖(t : UnitAddCircle)‖ with h | h
    · refine .inl ⟨⟨t, (hevA t (by linarith)).isLocalMax_iff.1 ht, rfl⟩, fun e => ?_⟩
      have e' : (t : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := e
      rw [e'] at h
      norm_num at h
    · exact .inr ⟨t, (hevB t h).isLocalMax_iff.1 ht, rfl⟩
  have hfa := hAM.finite_peaks (A.contDiff_curve_apply 0) hca
  have hfB := hBM.finite_peaks
    ((C.contDiff_curve_apply 0).neg.comp (CircleReparam.shift (1 / 2)).smooth) hBper
  have hBcard : (peaks B).ncard = (peaks c).ncard :=
    (ncard_peaks_comp hcn _ (CircleReparam.shift (1 / 2)).map_add_one).trans
      (hCM.ncard_peaks_neg (C.contDiff_curve_apply 0) (C.periodic_curve.comp fun p => p 0))
  set R := L.move (rollY (-(π / 2)))
  have hR : ∀ t, R.curve t 2 = l t := fun t => by
    simp [R, move_curve_apply, rollY_apply, l]
  have hle : L.bridgeNumber ≤ (peaks l).ncard := by
    refine Nat.sInf_le ⟨R, Knot.isIsotopic_move _ _, (isMorse_iff R).2 ?_, ?_⟩
    · rw [funext hR]; exact hlM
    · rw [numMaxima_eq_ncard_peaks, funext hR]
  have h1 := (ncard_le_ncard hsub (hfa.sdiff.union hfB)).trans (ncard_union_le _ _)
  have h2 := ncard_sdiff_singleton_add_one htop hfa
  omega

end Canon.Knot

end
