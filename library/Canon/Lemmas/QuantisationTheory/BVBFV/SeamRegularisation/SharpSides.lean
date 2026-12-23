/-
Sharp orders from two sides of a face.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SharpStrata

/-!
# Sharp orders of sides

A side with a tangential limit has sharp orders once the limit is removed, so two sides with one
limit make a form with sharp orders.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.HasSideLimit.hasOrder_sharp`
* `QuantisationTheory.BVBFV.SeamRegularisation.HasSideLimit.isSharp_joinSides`
-/

open Set Filter Function Module
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X} {p : ℕ} {δ : ℝ}
  {κ : Type*} {b : Basis κ ℝ X}
  {G Gp Gm : X × (Unit → ℝ) → (X × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ}
  {L : X → X [⋀^Fin p]→L[ℝ] ℝ}

/-- **A side less its limit has sharp orders.** -/
theorem HasSideLimit.hasOrder_sharp (h : HasSideLimit b U δ G L) (hU : IsOpen U) (hδ : δ < 1)
    (hL : ContDiffOn ℝ ∞ L U) (w : Fin p → κ ⊕ Unit) (r : ℕ) :
    HasOrder U r (sharpOrder δ w) fun z => (G z -
      (L z.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ X (Unit → ℝ)))
        fun s => heightVector b (w s) := by
  classical
  by_cases hw : ∃ s s', s ≠ s' ∧ w s = w s'
  · obtain ⟨s, s', hne, he⟩ := hw
    exact HasOrder.congr hU hasOrder_const_zero fun z _ =>
      ((G z - (L z.1).compContinuousLinearMap
        (ContinuousLinearMap.fst ℝ X (Unit → ℝ))).map_eq_zero_of_eq _
          (congrArg (heightVector b) he) hne).symm
  by_cases hr : ∃ s, (w s).isRight
  · obtain ⟨s, hs⟩ := hr
    obtain ⟨⟨⟩, ha⟩ := Sum.isRight_iff.1 hs
    have hk : sharpOrder δ w = fun _ => δ := funext fun i => by
      rw [sharpOrder, normalCount, Finset.sum_apply, Finset.sum_eq_single s (fun t _ ht => ?_)
        (by simp)]
      · simp [normalOrder, ha, Subsingleton.elim i ()]
      · rcases hwt : w t with a | a
        · simp [normalOrder]
        · exact absurd (hwt.trans ha.symm) fun he => hw ⟨t, s, ht, he⟩
    rw [hk]
    refine (h.order w r).congr hU fun z _ => ?_
    show _ = _
    rw [ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      (L z.1).map_coord_zero s (by simp [heightVector, ha]), sub_zero]
  · choose w' hw' using fun s => Sum.isLeft_iff.1 (show (w s).isLeft by
      simpa using not_exists.1 hr s)
    have hk : sharpOrder δ w = fun _ => δ - 1 := funext fun i => by
      rw [sharpOrder, normalCount, Finset.sum_apply, Finset.sum_eq_zero fun t _ => ?_, zero_add]
      simp [normalOrder, hw']
    have hvec : (fun s => heightVector b (w s)) = fun s => ((b (w' s) : X), (0 : Unit → ℝ)) :=
      funext fun s => by simp [heightVector, hw']
    rw [hk, hvec]
    have hO : IsOpen (U ×ˢ univ.pi fun _ : Unit => Ioi (0 : ℝ)) :=
      hU.prod (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi)
    have hLv : ContDiffOn ℝ ∞ (fun u => L u fun s => b (w' s)) U :=
      (ContinuousAlternatingMap.apply ℝ X ℝ fun s => b (w' s)).contDiff.comp_contDiffOn hL
    have hGv : ContDiffOn ℝ ∞ (fun z => G z fun s => ((b (w' s) : X), (0 : Unit → ℝ)))
        (U ×ˢ univ.pi fun _ => Ioi 0) :=
      (ContinuousAlternatingMap.apply ℝ (X × (Unit → ℝ)) ℝ
        fun s => ((b (w' s) : X), (0 : Unit → ℝ))).contDiff.comp_contDiffOn h.smooth
    have hval : ∀ z : X × (Unit → ℝ), (G z - (L z.1).compContinuousLinearMap
        (ContinuousLinearMap.fst ℝ X (Unit → ℝ))) (fun s => ((b (w' s) : X), (0 : Unit → ℝ))) =
        (G z fun s => ((b (w' s) : X), (0 : Unit → ℝ))) - L z.1 fun s => b (w' s) := fun z => by
      simp [comp_def]
    simp only [hval]
    refine hasOrder_sub_one_of_tendsto hU hδ
      (hGv.sub (hLv.comp contDiff_fst.contDiffOn fun z hz => hz.1))
      ((h.order_heightDeriv w' r).congr hU fun z hz => ?_)
      fun u hu => tendsto_sub_nhds_zero_iff.2 (h.tendsto w' u hu)
    have hLd : HasFDerivAt (fun z : X × (Unit → ℝ) => L z.1 fun s => b (w' s))
        ((fderiv ℝ (fun u => L u fun s => b (w' s)) z.1).comp
          (ContinuousLinearMap.fst ℝ X (Unit → ℝ))) z :=
      ((hLv.contDiffAt (hU.mem_nhds hz.1)).differentiableAt (by simp)).hasFDerivAt.comp z
        hasFDerivAt_fst
    simp only [heightDeriv]
    rw [fderiv_fun_sub ((hGv.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
      hLd.differentiableAt, hLd.fderiv]
    simp

/-- **Two sides with one limit have sharp orders.** -/
theorem HasSideLimit.isSharp_joinSides (hU : IsOpen U) (hδ : δ < 1) (hL : ContDiffOn ℝ ∞ L U)
    (hp : HasSideLimit b U δ Gp L) (hm : HasSideLimit b U δ Gm L) :
    IsSharp b U δ (joinSides Gp Gm L) := by
  classical
  have hall : ∀ S : Finset Unit, S = ∅ ∨ S = {()} := fun S => by
    by_cases h : () ∈ S
    · exact Or.inr (Finset.ext fun i => by simp [h])
    · exact Or.inl (Finset.ext fun i => by simp [h])
  have hoff := contDiffOn_joinSides (L := L) hU hp.smooth hm.smooth
  have hface : ∀ (c : (∅ : Finset Unit) → Bool) z,
      linearPullback (signedHeights ∅ c) (joinSides Gp Gm L) z =
        (L z.1).compContinuousLinearMap
          (ContinuousLinearMap.fst ℝ X ((∅ : Finset Unit) → ℝ)) := fun c z =>
    ContinuousAlternatingMap.ext fun v => by
      simp [linearPullback, signedHeights_apply, joinSides, comp_def]
  have hfs : ∀ c : (∅ : Finset Unit) → Bool, ContDiffOn ℝ ∞
      (linearPullback (signedHeights ∅ c) (joinSides Gp Gm L)) (U ×ˢ univ) := fun c =>
    (((ContinuousAlternatingMap.compContinuousLinearMapCLM
      (ContinuousLinearMap.fst ℝ X ((∅ : Finset Unit) → ℝ)) : (X [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ]
        (X × ((∅ : Finset Unit) → ℝ)) [⋀^Fin p]→L[ℝ] ℝ).contDiff.comp_contDiffOn hL).comp
        contDiff_fst.contDiffOn fun z hz => hz.1).congr fun z _ => hface c z
  refine ⟨hU, fun S c => ?_, fun S c w r => ?_⟩ <;> rcases hall S with rfl | rfl
  · exact (hfs c).mono (prod_mono subset_rfl (subset_univ _))
  · refine contDiffOn_linearPullback _ hoff fun z hz => ⟨hz.1, ?_⟩
    show (signedHeights {()} c z).2 () ≠ 0
    rw [signedHeights_apply]
    by_cases hc : c ⟨(), Finset.mem_singleton_self _⟩ <;>
      simp [hc, (show 0 < z.2 ⟨(), Finset.mem_singleton_self _⟩ from hz.2 _ (mem_univ _)).ne']
  · rw [show sharpOrder δ w = (0 : (∅ : Finset Unit) → ℝ) from Subsingleton.elim _ _]
    refine hasOrder_of_isEmpty hU (((ContinuousAlternatingMap.apply ℝ
      (X × ((∅ : Finset Unit) → ℝ)) ℝ fun s => heightVector b (w s)).contDiff.comp_contDiffOn
        (hfs c)).congr fun z _ => ?_)
    simp [strataPart, stratumSum, linearPullback, keepHeights_apply, signedHeights_apply, comp_def]
  · set σ : ({()} : Finset Unit) ≃ Unit := Equiv.ofUnique _ _
    obtain ⟨G, hG, hGm⟩ : ∃ G, HasSideLimit b U δ G L ∧
        ∀ z ∈ U ×ˢ univ.pi fun _ : Unit => Ioi (0 : ℝ),
          sidePart (if c default then (1 : ℝ) else -1) (joinSides Gp Gm L) z =
            G z - (L z.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ X (Unit → ℝ)) := by
      cases c default
      · exact ⟨Gm, hm, fun z hz => by
          simpa using (sidePart_joinSides (L := L) (hz.2 () (mem_univ _))).2⟩
      · exact ⟨Gp, hp, fun z hz => by
          simpa using (sidePart_joinSides (L := L) (hz.2 () (mem_univ _))).1⟩
    have hk : sharpOrder δ w = sharpOrder δ (Sum.map id σ ∘ w) ∘ σ := funext fun i => by
      simp only [sharpOrder, normalCount, Finset.sum_apply, comp_apply]
      refine congrArg (· + (δ - 1)) (Finset.sum_congr rfl fun s _ => ?_)
      rcases w s with a | a
      · simp [normalOrder]
      · simp [normalOrder, Subsingleton.elim i a]
    rw [hk]
    refine ((hG.hasOrder_sharp hU hδ hL (Sum.map id σ ∘ w) r).reindex σ).congr hU fun z hz => ?_
    rw [strataPart_singleton]
    simp only [singletonHeight, linearPullback,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_apply]
    have hz' : ((ContinuousLinearEquiv.refl ℝ X).prodCongr
        (LinearEquiv.funCongrLeft ℝ ℝ σ.symm).toContinuousLinearEquiv z) ∈
          U ×ˢ univ.pi fun _ : Unit => Ioi (0 : ℝ) := ⟨hz.1, fun i _ => hz.2 _ (mem_univ _)⟩
    refine Eq.trans ?_ (congrArg (fun F : (X × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ => F _)
      (hGm _ hz')).symm
    refine congrArg _ (funext fun s => ?_)
    rcases hs : w s with a | a
    · exact Prod.ext (by simp [heightVector, hs]) (funext fun i => by
        simp [heightVector, hs, LinearEquiv.funCongrLeft])
    · exact Prod.ext (by simp [heightVector, hs]) (funext fun i => by
        simp [heightVector, hs, LinearEquiv.funCongrLeft, Subsingleton.elim a default,
          Subsingleton.elim i ()])

end QuantisationTheory.BVBFV.SeamRegularisation
