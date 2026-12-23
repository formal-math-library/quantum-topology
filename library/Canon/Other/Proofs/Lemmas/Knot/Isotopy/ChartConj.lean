import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Isotopies conjugated by a chart

An isotopy that is the identity off a compact subset of an open set acts on space through a chart
defined on the open set, fixing what is off the image of the compact set.

## Main statements

* `Canon.exists_chartConj`: the conjugated isotopy.
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- An isotopy that is the identity off a compact subset `S` of the domain `W` of a chart acts on
space by the chart, fixing what lies off the image of `S`. -/
theorem exists_chartConj {Φ : E → E} {W S : Set E} (hW : IsOpen W)
    (hΦ : ContDiffOn ℝ ∞ Φ W) (hinj : InjOn Φ W) (hd : ∀ p ∈ W, Injective (fderiv ℝ Φ p))
    (ψ : AmbientIsotopy) (hS : IsCompact S) (hSW : S ⊆ W)
    (hψ : ∀ t p, p ∉ S → ψ.toFun t p = p) :
    ∃ Ψ : AmbientIsotopy, (∀ t, ∀ p ∈ W, Ψ.toFun t (Φ p) = Φ (ψ.toFun t p)) ∧
      ∀ t y, y ∉ Φ '' S → Ψ.toFun t y = y := by
  classical
  have hcl : IsClosed (Φ '' S) := (hS.image_of_continuousOn (hΦ.continuousOn.mono hSW)).isClosed
  have hinv : ∀ t p, p ∉ S → ψ.invFun t p = p := fun t p hp => by
    conv_lhs => rw [← hψ t p hp]
    exact ψ.left_inv t p
  have hmem : ∀ t, ∀ p ∈ W, ψ.toFun t p ∈ W ∧ ψ.invFun t p ∈ W := fun t p hp => by
    by_cases hS' : p ∈ S
    · constructor
      · refine hSW (by_contra fun h => h ?_)
        rw [show ψ.toFun t p = p from ψ.injective_at t (hψ t _ h)]
        exact hS'
      · refine hSW (by_contra fun h => h ?_)
        have := hψ t _ h
        rw [ψ.right_inv] at this
        rw [← this]
        exact hS'
    · rw [hψ t p hS', hinv t p hS']
      exact ⟨hp, hp⟩
  -- the inverse of the chart
  set inv : E → E := invFunOn Φ W with hinv_def
  have hinv' : ∀ p ∈ W, inv (Φ p) = p := fun p hp => hinj.leftInvOn_invFunOn hp
  have hloc : ∀ p ∈ W, ContDiffAt ℝ ∞ inv (Φ p) ∧ ∀ᶠ z in 𝓝 (Φ p), z ∈ Φ '' W := fun p hp => by
    have hf : ContDiffAt ℝ ∞ Φ p := hΦ.contDiffAt (hW.mem_nhds hp)
    set e : E ≃L[ℝ] E := ((fderiv ℝ Φ p).toLinearMap.linearEquivOfInjective (hd p hp)
      rfl).toContinuousLinearEquiv
    have he : HasFDerivAt Φ (e : E →L[ℝ] E) p :=
      (hf.differentiableAt (by simp)).hasFDerivAt.congr_fderiv (by ext v; rfl)
    set h := hf.toOpenPartialHomeomorph Φ he (by simp)
    have hps : p ∈ h.source := hf.mem_toOpenPartialHomeomorph_source he (by simp)
    have hsymm : h.symm (Φ p) = p := h.left_inv hps
    have hev : ∀ᶠ z in 𝓝 (Φ p), h.symm z ∈ W ∧ Φ (h.symm z) = z := by
      have ht : Φ p ∈ h.target := h.map_source hps
      filter_upwards [(h.continuousAt_symm ht).preimage_mem_nhds (hsymm.symm ▸ hW.mem_nhds hp),
        h.open_target.mem_nhds ht] with z hz hzt
      exact ⟨hz, h.right_inv hzt⟩
    refine ⟨(hf.to_localInverse he (by simp)).congr_of_eventuallyEq ?_,
      hev.mono fun z hz => ⟨_, hz.1, hz.2⟩⟩
    filter_upwards [hev] with z hz
    show invFunOn Φ W z = h.symm z
    conv_lhs => rw [← hz.2]
    exact hinv' _ hz.1
  let lift : (ℝ → E → E) → ℝ → E → E := fun f t y =>
    if y ∈ Φ '' W then Φ (f t (inv y)) else y
  have hlift : ∀ f : ℝ → E → E, ContDiff ℝ ∞ (uncurry f) → (∀ t p, p ∉ S → f t p = p) →
      (∀ t, ∀ p ∈ W, f t p ∈ W) →
      ContDiff ℝ ∞ (uncurry (lift f)) ∧ (∀ t, ∀ p ∈ W, lift f t (Φ p) = Φ (f t p)) ∧
        ∀ t y, y ∉ Φ '' S → lift f t y = y := by
    intro f hf hfS hfW
    have hval : ∀ t, ∀ p ∈ W, lift f t (Φ p) = Φ (f t p) := fun t p hp => by
      simp only [lift, mem_image_of_mem Φ hp, if_true, hinv' p hp]
    have hoff : ∀ t y, y ∉ Φ '' S → lift f t y = y := fun t y hy => by
      by_cases hyW : y ∈ Φ '' W
      · obtain ⟨p, hp, rfl⟩ := hyW
        rw [hval t p hp, hfS t p fun h => hy (mem_image_of_mem Φ h)]
      · simp only [lift, hyW, if_false]
    refine ⟨contDiff_iff_contDiffAt.2 fun ⟨t, y⟩ => ?_, hval, hoff⟩
    by_cases h : y ∈ Φ '' S
    · obtain ⟨p, hpS, rfl⟩ := h
      obtain ⟨hsm, hev⟩ := hloc p (hSW hpS)
      have hev' : uncurry (lift f) =ᶠ[𝓝 (t, Φ p)] fun q => Φ (f q.1 (inv q.2)) := by
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hev] with q hq
        simp only [uncurry, lift, show q.2 ∈ Φ '' W from hq, if_true]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev'
      refine ContDiffAt.comp (g := Φ) (f := fun q : ℝ × E => f q.1 (inv q.2)) (t, Φ p) ?_
        (hf.contDiffAt.comp (f := fun q : ℝ × E => (q.1, inv q.2)) (t, Φ p)
          (contDiffAt_fst.prodMk (ContDiffAt.comp (g := inv) (f := fun q : ℝ × E => q.2)
            (t, Φ p) hsm contDiffAt_snd)))
      show ContDiffAt ℝ ∞ Φ (f t (inv (Φ p)))
      rw [hinv' p (hSW hpS)]
      exact hΦ.contDiffAt (hW.mem_nhds (hfW t p (hSW hpS)))
    · have hev : uncurry (lift f) =ᶠ[𝓝 (t, y)] Prod.snd := by
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
          (hcl.isOpen_compl.mem_nhds h)] with q hq
        exact hoff q.1 q.2 hq
      exact contDiffAt_snd.congr_of_eventuallyEq hev
  obtain ⟨hF, hFv, hFo⟩ := hlift ψ.toFun ψ.smooth hψ fun t p hp => (hmem t p hp).1
  obtain ⟨hG, hGv, hGo⟩ := hlift ψ.invFun ψ.smooth_inv hinv fun t p hp => (hmem t p hp).2
  refine ⟨⟨lift ψ.toFun, lift ψ.invFun, hF, hG, fun t y => ?_, fun t y => ?_, fun y => ?_⟩,
    hFv, hFo⟩
  all_goals by_cases h : y ∈ Φ '' W
  · obtain ⟨p, hp, rfl⟩ := h
    rw [hFv t p hp, hGv t _ (hmem t p hp).1, ψ.left_inv]
  · simp only [lift, h, if_false]
  · obtain ⟨p, hp, rfl⟩ := h
    rw [hGv t p hp, hFv t _ (hmem t p hp).2, ψ.right_inv]
  · simp only [lift, h, if_false]
  · obtain ⟨p, hp, rfl⟩ := h
    rw [hFv 0 p hp, ψ.map_zero]
  · simp only [lift, h, if_false]

end Canon

end
