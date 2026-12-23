import Canon.Other.Proofs.Knot.Cobordism.Supported
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.CollarIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.Outside

/-!
# Isotopy over a disc is an equivalence

Isotopy over a disc is reflexive, symmetric and transitive, and both it and being supported over a
disc pass to bigger concentric discs.

## Main results

* `LinkCobordism.IsSupportedOver.mono`;
* `LinkCobordism.IsIsotopicOver.refl`, `IsIsotopicOver.symm`, `IsIsotopicOver.trans`,
  `IsIsotopicOver.mono`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {S S' S'' : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r R : ℝ}

/-- A cobordism supported over a disc is supported over each bigger concentric one. -/
theorem IsSupportedOver.mono (h : S.IsSupportedOver c r) (hr : r ≤ R) :
    S.IsSupportedOver c R :=
  let ⟨r', hr', h'⟩ := h
  ⟨r', ⟨hr'.1, hr'.2.trans_le hr⟩, h'⟩

namespace IsIsotopicOver

/-- A cobordism is isotopic to itself over every disc. -/
theorem refl (S : LinkCobordism L₀ L₁) (hr : 0 < r) : S.IsIsotopicOver S c r :=
  ⟨r / 2, ⟨half_pos hr, half_lt_self hr⟩, fun _ => Equiv.refl SpaceTime, contDiff_snd,
    contDiff_snd, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => Iff.rfl, fun _ _ _ => rfl, by simp,
    fun p u v h => by simpa using h⟩

/-- Isotopy over a disc is symmetric. -/
theorem symm (h : S.IsIsotopicOver S' c r) : S'.IsIsotopicOver S c r := by
  obtain ⟨r', hr', F, hF, hG, h0, hends, hslab, hfix, himg, hpos⟩ := h
  have d := (contDiff_apply_one hF).differentiable (by simp)
  have d' := (contDiff_symm_apply_one hG).differentiable (by simp)
  refine ⟨r', hr', fun s => (F s).symm, hG, by simpa using hF, by simp [h0],
    fun s x => ⟨(F s).symm_apply_eq.2 (hends s x).1.symm, (F s).symm_apply_eq.2 (hends s x).2.symm⟩,
    fun s p => by rw [← hslab s ((F s).symm p), Equiv.apply_symm_apply],
    fun s p hp => (F s).symm_apply_eq.2 (hfix s p hp).symm,
    by rw [← himg]; simp [← Set.image_comp], fun p u v hp => ?_⟩
  exact isPositiveFrame_symm d d' himg hpos hp

/-- Isotopy over a disc is transitive. -/
theorem trans (h : S.IsIsotopicOver S' c r) (h' : S'.IsIsotopicOver S'' c r) :
    S.IsIsotopicOver S'' c r := by
  obtain ⟨a, ha, F, hF, hG, h0, hends, hslab, hfix, himg, hpos⟩ := h
  obtain ⟨a', ha', F', hF', hG', h0', hends', hslab', hfix', himg', hpos'⟩ := h'
  refine ⟨max a a', ⟨lt_max_of_lt_left ha.1, max_lt ha.2 ha'.2⟩, fun s => (F s).trans (F' s),
    hF'.comp (contDiff_fst.prodMk hF), hG.comp (contDiff_fst.prodMk hG'), by simp [h0, h0'],
    fun s x => ?_, fun s p => (hslab' s _).trans (hslab s p), fun s p hp => ?_, ?_,
    fun p u v hfr => ?_⟩
  · simp [(hends s x).1, (hends s x).2, (hends' s x).1, (hends' s x).2]
  · have h₁ : shadowPoint p ∉ openRoundDisc c a := fun hm =>
      hp (openRoundDisc_mono c ha.1.le (le_max_left a a') hm)
    have h₂ : shadowPoint p ∉ openRoundDisc c a' := fun hm =>
      hp (openRoundDisc_mono c ha'.1.le (le_max_right a a') hm)
    rw [Equiv.trans_apply, hfix s p h₁, hfix' s p h₂]
  · rw [Equiv.coe_trans, Set.image_comp, himg, himg']
  · rw [Equiv.coe_trans, fderiv_comp p ((contDiff_apply_one hF').differentiable (by simp) _)
      ((contDiff_apply_one hF).differentiable (by simp) _)]
    exact hpos' _ _ _ (hpos p u v hfr)

/-- An isotopy over a disc is one over each bigger concentric disc. -/
theorem mono (h : S.IsIsotopicOver S' c r) (hr : r ≤ R) : S.IsIsotopicOver S' c R :=
  let ⟨r', hr', h'⟩ := h
  ⟨r', ⟨hr'.1, hr'.2.trans_le hr⟩, h'⟩

end IsIsotopicOver

end Canon.LinkCobordism

end
