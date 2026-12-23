/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Reparam

/-!
# Diffeomorphisms of the rectangle

A bijection of the rectangle `[0, 1] × [-1, 1]` (`Skein.bandRect`) which is smooth on the closed
rectangle, with injective derivative, has an inverse which is smooth on the closed rectangle
(`Skein.exists_contDiffOn_rect_inverse`): this is the change of parameters
`Skein.exists_contDiffOn_rect_transition` from the identity.  Conversely a map of the rectangle
with a smooth left inverse has injective derivative
(`Skein.injective_fderivWithin_of_leftInverse`).
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- **The inverse of a diffeomorphism of the rectangle.**  A bijection of the rectangle
`[0, 1] × [-1, 1]` which is smooth on the closed rectangle, with injective derivative, has an
inverse which is smooth on the closed rectangle. -/
theorem exists_contDiffOn_rect_inverse {G : ℝ × ℝ → ℝ × ℝ} (hG : ContDiffOn ℝ ∞ G bandRect)
    (hbij : BijOn G bandRect bandRect)
    (hder : ∀ p ∈ bandRect, Injective (fderivWithin ℝ G bandRect p)) :
    ∃ G' : ℝ × ℝ → ℝ × ℝ, ContDiffOn ℝ ∞ G' bandRect ∧ MapsTo G' bandRect bandRect ∧
      (∀ p ∈ bandRect, G' (G p) = p) ∧ ∀ p ∈ bandRect, G (G' p) = p := by
  have hid : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (id : ℝ × ℝ → ℝ × ℝ) bandRect :=
    contMDiffOn_id
  obtain ⟨ψ, hψ, hψm, hψe⟩ := exists_contDiffOn_rect_transition (I := 𝓘(ℝ, ℝ × ℝ)) hid
    hG.contMDiffOn hbij.injOn
    (fun q hq => by rw [mfderivWithin_eq_fderivWithin]; exact hder q hq)
    (by rw [image_id]; exact hbij.surjOn)
  exact ⟨ψ, hψ, hψm,
    fun p hp => hbij.injOn (hψm (hbij.mapsTo hp)) hp (hψe _ (hbij.mapsTo hp)), hψe⟩

/-- A map of the rectangle to itself which is smooth on the closed rectangle and has a left
inverse which is smooth on the closed rectangle has injective derivative. -/
theorem injective_fderivWithin_of_leftInverse {G G' : ℝ × ℝ → ℝ × ℝ}
    (hG : ContDiffOn ℝ ∞ G bandRect) (hG' : ContDiffOn ℝ ∞ G' bandRect)
    (hm : MapsTo G bandRect bandRect) (hinv : ∀ p ∈ bandRect, G' (G p) = p) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) : Injective (fderivWithin ℝ G bandRect p) := by
  have hu := uniqueDiffOn_bandRect p hp
  have h1 : DifferentiableWithinAt ℝ G bandRect p := (hG p hp).differentiableWithinAt (by simp)
  have h2 : DifferentiableWithinAt ℝ G' bandRect (G p) :=
    (hG' _ (hm hp)).differentiableWithinAt (by simp)
  have hcomp := fderivWithin_comp p h2 h1 hm hu
  have hid : fderivWithin ℝ (G' ∘ G) bandRect p = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    have hc : EqOn (G' ∘ G) (fun q => q) bandRect := fun q hq => hinv q hq
    rw [fderivWithin_congr hc (hinv p hp)]
    exact fderivWithin_fun_id hu
  rw [hid] at hcomp
  intro v w hvw
  have h3 := congrArg (fderivWithin ℝ G' bandRect (G p)) hvw
  have h4 : ∀ u, fderivWithin ℝ G' bandRect (G p) (fderivWithin ℝ G bandRect p u) = u :=
    fun u => by
      have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L u) hcomp
      simpa using this.symm
  rwa [h4, h4] at h3

end Skein
