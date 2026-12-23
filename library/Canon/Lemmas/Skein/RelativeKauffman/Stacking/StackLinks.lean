/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.StackFamily
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.ConedClass

/-!
# Stacks of straight relative links

Consequences of the theorem on the stack of two families of straight relative links of the
cylinder (`Skein.RelKauffmanCylinder.exists_isRelFamily_stack`) for single links and for the
classes of links.

## Main results

* `Skein.RelKauffmanCylinder.exists_isRelLinkParam_stack`: the stack of two straight relative
  links with its parametrisation, which contains the copies of the closed bands of the two links
  and, as windows, the copies of their rectangles.
* `Skein.RelKauffmanCylinder.isStraightLink_stackSet`: the stack of two straight relative links
  is a straight relative link.
* `Skein.RelKauffmanCylinder.relBandIsotopic_stackSet_left`,
  `Skein.RelKauffmanCylinder.relBandIsotopic_stackSet_right`: a family of straight relative
  links, stacked on or under a fixed straight relative link, gives an isotopy of the stacks.
-/

open scoped Manifold ContDiff Topology

open Set Function

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

variable {k n₁ m₁ n₂ m₂ : ℕ} {ξ : Fin k → ℝ → E3}

/-- **The stack of two straight relative links**, with its parametrisation: the closed bands
contain the copies of the closed bands of the two links, and the copies of their rectangles are,
away from their ends, windows of the bands and rectangles of the stack. -/
theorem exists_isRelLinkParam_stack (hξ : IsStackPts ξ) {d : ℝ} (hd : 0 < d)
    {b₁ : Fin n₁ → ℝ × ℝ → E3} {a₁ : Fin m₁ → ℝ × ℝ → E3}
    {b₂ : Fin n₂ → ℝ × ℝ → E3} {a₂ : Fin m₂ → ℝ × ℝ → E3}
    (h₁ : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b₁ a₁) (hs₁ : IsStraight d a₁)
    (h₂ : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b₂ a₂) (hs₂ : IsStraight d a₂) :
    ∃ (N M : ℕ) (b : Fin N → ℝ × ℝ → E3) (a : Fin M → ℝ × ℝ → E3) (d' : ℝ),
      0 < d' ∧ IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a ∧ IsStraight d' a ∧
      bandSet b ∪ arcSet a = stackSet (bandSet b₁ ∪ arcSet a₁) (bandSet b₂ ∪ arcSet a₂) ∧
      (∀ i, ∃ i', ∀ q, b i' q = stackUp (b₁ i q)) ∧
      (∀ i, ∃ i', ∀ q, b i' q = stackDown (b₂ i q)) ∧
      (∀ j, EndGluing.IsWindow b a d fun q => stackUp (a₁ j q)) ∧
      ∀ j, EndGluing.IsWindow b a d fun q => stackDown (a₂ j q) := by
  obtain ⟨N, M, b, a, d', hd', hfam, hstr, hset, hb₁, hb₂, hw₁, hw₂⟩ :=
    exists_isRelFamily_stack hξ hd (isRelFamily_const h₁) (fun _ _ => hs₁) (isRelFamily_const h₂)
      fun _ _ => hs₂
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  exact ⟨N, M, b 0, a 0, d', hd', hfam.2.2 0 h0, hstr 0 h0, hset 0 (by simp), hb₁, hb₂, hw₁, hw₂⟩

/-- **The stack of two straight relative links is a straight relative link.** -/
theorem isStraightLink_stackSet (hξ : IsStackPts ξ) {d₁ d₂ : ℝ} {L₁ L₂ : Set E3}
    (h₁ : IsStraightLink ξ d₁ L₁) (h₂ : IsStraightLink ξ d₂ L₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    ∃ d, 0 < d ∧ IsStraightLink ξ d (stackSet L₁ L₂) := by
  obtain ⟨n₁, m₁, b₁, a₁, hp₁, hs₁, rfl⟩ := h₁
  obtain ⟨n₂, m₂, b₂, a₂, hp₂, hs₂, rfl⟩ := h₂
  obtain ⟨N, M, b, a, d', hd', hp, hs, hset, -⟩ :=
    exists_isRelLinkParam_stack hξ (lt_min hd₁ hd₂) hp₁ (hs₁.mono (min_le_left _ _)) hp₂
      (hs₂.mono (min_le_right _ _))
  exact ⟨d', hd', N, M, b, a, hp, hs, hset.symm⟩

/-- **A family of straight relative links stacked on a fixed straight relative link** gives an
isotopy of the stacks. -/
theorem relBandIsotopic_stackSet_left (hξ : IsStackPts ξ) {d d' : ℝ} {L₁ L₁' K : Set E3}
    (hd : 0 < d) (hd' : 0 < d') (h : StraightStep ξ d L₁ L₁') (hK : IsStraightLink ξ d' K) :
    Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ (stackSet L₁ K) (stackSet L₁' K) := by
  obtain ⟨n₁, m₁, b₁, a₁, hfam₁, hs₁, rfl, rfl⟩ := h
  obtain ⟨n₂, m₂, b₂, a₂, hp₂, hs₂, rfl⟩ := hK
  obtain ⟨N, M, b, a, d₀, -, hfam, -, hset, -⟩ :=
    exists_isRelFamily_stack hξ (lt_min hd hd') hfam₁
      (fun u hu => (hs₁ u hu).mono (min_le_left _ _)) (isRelFamily_const hp₂)
      fun _ _ => hs₂.mono (min_le_right _ _)
  have h := relIsotopic_of_isRelFamily hfam
  rwa [hset 0 (by simp), hset 1 (by simp)] at h

/-- **A family of straight relative links stacked under a fixed straight relative link** gives
an isotopy of the stacks. -/
theorem relBandIsotopic_stackSet_right (hξ : IsStackPts ξ) {d d' : ℝ} {L₂ L₂' K : Set E3}
    (hd : 0 < d) (hd' : 0 < d') (h : StraightStep ξ d L₂ L₂') (hK : IsStraightLink ξ d' K) :
    Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ (stackSet K L₂) (stackSet K L₂') := by
  obtain ⟨n₂, m₂, b₂, a₂, hfam₂, hs₂, rfl, rfl⟩ := h
  obtain ⟨n₁, m₁, b₁, a₁, hp₁, hs₁, rfl⟩ := hK
  obtain ⟨N, M, b, a, d₀, -, hfam, -, hset, -⟩ :=
    exists_isRelFamily_stack hξ (lt_min hd hd') (isRelFamily_const hp₁)
      (fun _ _ => hs₁.mono (min_le_right _ _)) hfam₂
      fun u hu => (hs₂ u hu).mono (min_le_left _ _)
  have h := relIsotopic_of_isRelFamily hfam
  rwa [hset 0 (by simp), hset 1 (by simp)] at h

end RelKauffmanCylinder

end Skein
