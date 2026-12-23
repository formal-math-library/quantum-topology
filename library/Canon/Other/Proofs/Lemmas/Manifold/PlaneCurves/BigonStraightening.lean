import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HalfPlaneSystem

/-!
# Straightening an arc of the half plane

An arc of the closed half plane that returns to the axis is carried onto the semicircle on its ends
by a diffeomorphism of the plane that fixes the axis and keeps the closed half plane. Connected
subsets of the half plane that avoid the arc stay inside the semicircle or outside it.

## Main results

* `Canon.PlaneCurves.IsHalfPlaneArc.exists_straightening`
* `Canon.PlaneCurves.norm_lt_iff_of_isPreconnected`
-/

noncomputable section

open Complex Set
open scoped ContDiff

namespace Canon.PlaneCurves

/-- An arc of the half plane is carried onto the semicircle on its ends by a diffeomorphism of
the plane that fixes the axis and keeps the closed half plane. -/
theorem IsHalfPlaneArc.exists_straightening {u : ℝ → ℂ} (hu : IsHalfPlaneArc u) :
    ∃ F G : ℂ → ℂ, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧ Function.LeftInverse G F ∧
      Function.RightInverse G F ∧ (∀ z : ℂ, z.im = 0 → F z = z) ∧
      (∀ z : ℂ, 0 ≤ (F z).im ↔ 0 ≤ z.im) ∧
      F '' (u '' Icc 0 1) =
        semicircle (((u 0).re + (u 1).re) / 2) (|(u 0).re - (u 1).re| / 2) := by
  have hs : IsArcSystem fun _ : Unit => u :=
    ⟨fun _ => hu, fun a b hab => absurd (Subsingleton.elim a b) hab⟩
  obtain ⟨H, hH, hfeet⟩ := hs.exists_shift_feet
  obtain ⟨H', hHc, hl, hr⟩ := hH.exists_inverse
  have h0 : H (u 0) = u 0 := hH.eq_self _ hu.im_zero
  have h1 : H (u 1) = u 1 := hH.eq_self _ hu.im_one
  obtain ⟨T, K, hK, hKH, hfix, himg⟩ := (hH.system hs).exists_motion_semicircle_image ()
    fun t₀ ht₀ => by simpa [h0, h1] using hfeet () t₀ ht₀
  simp only [Function.comp_apply, h0, h1] at himg
  have hlow : ∀ z : ℂ, z.im ≤ 0 → T.toFun 1 z = z := fun z hz =>
    hfix 1 z fun h => absurd (hKH h) (not_lt.2 hz)
  refine ⟨T.toFun 1 ∘ H, H' ∘ T.invFun 1,
    (T.contMDiff_toFun_apply 1).contDiff.comp hH.contDiff,
    hHc.comp (T.contMDiff_invFun_apply 1).contDiff,
    Function.LeftInverse.comp (T.left_inv 1) hl, Function.RightInverse.comp (T.right_inv 1) hr,
    fun z hz => ?_, fun z => ?_, ?_⟩
  · rw [Function.comp_apply, hH.eq_self z hz, hlow z hz.le]
  · rw [Function.comp_apply, ← hH.im_eq z]
    rcases lt_or_ge 0 (H z).im with h | h
    · exact iff_of_true (im_toFun_pos hKH hfix 1 h).le h.le
    · rw [hlow _ h]
  · rw [← himg, image_comp, image_image H u]

/-- A connected subset of the closed half plane that avoids a semicircle is inside it or outside
it. -/
theorem norm_lt_iff_of_isPreconnected {S : Set ℂ} (hS : IsPreconnected S)
    (hup : ∀ z ∈ S, 0 ≤ z.im) {m c : ℝ} (hdis : Disjoint S (semicircle m c)) {z w : ℂ}
    (hz : z ∈ S) (hw : w ∈ S) : ‖z - m‖ < c ↔ ‖w - m‖ < c := by
  have key : ∀ {a b : ℂ}, a ∈ S → b ∈ S → ‖a - m‖ < c → ‖b - m‖ < c := fun {a b} ha hb h => by
    by_contra hn
    obtain ⟨x, hx, hxc⟩ := hS.intermediate_value ha hb
      ((continuous_id.sub continuous_const).norm).continuousOn ⟨h.le, not_lt.1 hn⟩
    exact disjoint_left.1 hdis hx ⟨hup x hx, hxc⟩
  exact ⟨key hz hw, key hw hz⟩

end Canon.PlaneCurves

end
