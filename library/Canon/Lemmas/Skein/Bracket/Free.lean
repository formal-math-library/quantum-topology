/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Bracket.Functional
import Canon.Lemmas.Skein.Bracket.Span
import Canon.Lemmas.Skein.Bracket.Projections

/-!
# The Kauffman bracket skein modules of `ℝ³` and of the 3-sphere

The Kauffman bracket skein module of `ℝ³` is free of rank one on the class of the empty link: the
class of a framed link is its Kauffman bracket times the class of the empty link, and the
Kauffman bracket is a linear equivalence onto the ring of scalars.  By the inverse stereographic
projection the same holds for the 3-sphere with either orientation.

## Main results

* `Skein.SkeinModule.mk_eq_bracket_smul`: `[L] = ⟨L⟩ • [∅]` in the skein module of `ℝ³`.
* `Skein.SkeinModule.bracketEquiv`: the skein module of `ℝ³` is the ring of scalars.
* `Skein.SkeinModule.exists_linearEquiv_sphere`: the skein module of the 3-sphere is the ring of
  scalars.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

open KauffmanSphere

variable {R : Type*} [CommRing R]

namespace SkeinModule

/-- **The class of a framed link of `ℝ³` is its Kauffman bracket times the class of the empty
link.** -/
theorem mk_eq_bracket_smul (A : Rˣ)
    (L : FramedLink 𝓘(ℝ, E3) E3) :
    mk (Manifold.Orientation.euclidean 3) R A L =
      (L.bracket A : R) • mk (Manifold.Orientation.euclidean 3) R A ∅ := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (mk_mem_span_empty A L)
  have h := congrArg (bracket A) hr
  rw [map_smul, bracket_mk, bracket_mk, FramedLink.bracket_empty, smul_eq_mul, mul_one] at h
  rw [← hr, h]

/-- **The Kauffman bracket skein module of `ℝ³` is free of rank one on the empty link**: the
Kauffman bracket is a linear equivalence onto the ring of scalars. -/
def bracketEquiv (A : Rˣ) :
    SkeinModule (Manifold.Orientation.euclidean 3) R A ≃ₗ[R] R :=
  LinearEquiv.ofLinearMap (bracket A)
    (LinearMap.toSpanSingleton R _ (mk (Manifold.Orientation.euclidean 3) R A ∅))
    (LinearMap.ext_ring (by
      rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul, bracket_mk,
        FramedLink.bracket_empty]
      rfl))
    (hom_ext _ _ _ fun L => by
      rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, bracket_mk,
        ← mk_eq_bracket_smul A L]
      rfl)

/-- The linear equivalence of the Kauffman bracket skein module of `ℝ³` with the ring of scalars
sends the class of a framed link to its Kauffman bracket. -/
@[simp]
theorem bracketEquiv_mk (A : Rˣ)
    (L : FramedLink 𝓘(ℝ, E3) E3) :
    bracketEquiv A (mk (Manifold.Orientation.euclidean 3) R A L) = L.bracket A :=
  bracket_mk A L

/-- **The Kauffman bracket skein module of the 3-sphere is free of rank one on the empty
link.**  For every orientation of the 3-sphere there is a linear equivalence of its Kauffman
bracket skein module with the ring of scalars which sends the class of the empty link to `1`
and, for the inverse stereographic projection `j` oriented accordingly, the class of the image
`j(K)` of a framed link `K` of `ℝ³` to the Kauffman bracket of `K`. -/
theorem exists_linearEquiv_sphere
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (A : Rˣ) :
    ∃ (e : SkeinModule o R A ≃ₗ[R] R) (ε : ℝ), ε * ε = 1 ∧ e (mk o R A ∅) = 1 ∧
      ∀ K : FramedLink 𝓘(ℝ, E3) E3, e (mk o R A (K.map (signedStereoInv ε))) = K.bracket A := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨ε, hε, hεo⟩ := exists_sign_preserves o
  let m := LinearEquiv.ofBijective
    (map (Manifold.Orientation.euclidean 3) o R A (signedStereoInv ε))
    (bijective_map_signedStereoInv R A hε hεo)
  have hm : ∀ K : FramedLink 𝓘(ℝ, E3) E3,
      m.symm (mk o R A (K.map (signedStereoInv ε))) =
        mk (Manifold.Orientation.euclidean 3) R A K := fun K => by
    rw [LinearEquiv.symm_apply_eq]
    exact (map_mk (contMDiff_signedStereoInv ε) (signedStereoInv_injective hε) hεo K).symm
  refine ⟨m.symm.trans (bracketEquiv A), ε, hε, ?_, fun K => ?_⟩
  · have h := hm ∅
    rw [FramedLink.map_empty] at h
    rw [LinearEquiv.trans_apply, h, bracketEquiv_mk, FramedLink.bracket_empty]
  · rw [LinearEquiv.trans_apply, hm K, bracketEquiv_mk]

end SkeinModule

end Skein
