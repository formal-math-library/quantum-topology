/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.SupportedFamily

/-!
# Supported families in other linear coordinates

## Main results

* `Manifold.IsSupportedFamily.comp_equiv`.
-/

open Set Function
open scoped ContDiff

/-- A supported family in other linear coordinates. -/
theorem Manifold.IsSupportedFamily.comp_equiv {V V' : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {O : Set V'} {Θ : ℝ → V' → V'}
    (h : Manifold.IsSupportedFamily O Θ) (e : V ≃L[ℝ] V') :
    Manifold.IsSupportedFamily (e ⁻¹' O) fun t x => e.symm (Θ t (e x)) := by
  obtain ⟨h1, h2, ⟨Θ', h3, h4⟩, K, hK, hKO, hid⟩ := h
  have hs : ∀ {G : ℝ → V' → V'}, ContDiff ℝ ∞ (uncurry G) →
      ContDiff ℝ ∞ (uncurry fun t x => e.symm (G t (e x))) := fun hG =>
    e.symm.contDiff.comp (hG.comp (contDiff_fst.prodMk (e.contDiff.comp contDiff_snd)))
  refine ⟨hs h1, fun x => by simp [h2], ⟨fun t x => e.symm (Θ' t (e x)), hs h3, fun t x => ?_⟩,
    e.symm '' K, hK.image e.symm.continuous, ?_, fun t x hx => ?_⟩
  · simp [(h4 t (e x)).1, (h4 t (e x)).2]
  · rintro _ ⟨y, hy, rfl⟩
    simpa using hKO hy
  · have : e x ∉ K := fun hxK => hx ⟨e x, hxK, e.symm_apply_apply x⟩
    simp [hid t _ this]
