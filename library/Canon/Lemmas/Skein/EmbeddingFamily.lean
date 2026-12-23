/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerEmbedding

/-!
# A smooth family of embeddings moves a tangle by an isotopy

Let `Ψ t : S → S` be embeddings of the marked surface `(S, P)` into itself which depend smoothly
on the real parameter `t`, for `t ∈ [0, 1]`, with `Ψ 0` the identity.  Then every stated tangle
of `(S, P)` is isotopic to its image under `Ψ 1`: the images of a parametrisation of the tangle
under the maps `(x, h) ↦ (Ψ t x, h)` form a smooth family of tangles.

## Main statements

* `Skein.StatedTangle.isotopicB_mapEmbedding_of_family`: a stated tangle is isotopic to its image
  under the end of a smooth family of embeddings of marked surfaces which starts at the identity.
-/

open scoped Manifold ContDiff
open Set

namespace Skein.StatedTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {P : Set S} {L : Type*}

/-- **A smooth family of embeddings moves a tangle by an isotopy.**  If the maps `Ψ t` depend
smoothly on `t`, are embeddings of the marked surface `(S, P)` into itself for `t ∈ [0, 1]`, and
`Ψ 0` is the identity, then every stated tangle is isotopic to its image under `Ψ 1`. -/
theorem isotopicB_mapEmbedding_of_family {Ψ : ℝ → S → S}
    (hΨ : ContMDiff (𝓘(ℝ).prod I) I ∞ (fun z : ℝ × S => Ψ z.1 z.2))
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1, IsMarkedEmbedding o o P P (Ψ t)) (h0 : ∀ x, Ψ 0 x = x)
    (T : StatedTangle I P L) :
    T.IsotopicB (T.mapEmbedding (hemb 1 (right_mem_Icc.2 zero_le_one))) := by
  obtain ⟨n, m, c, a, σ, hc, hB, he⟩ := T.2
  have hT : T.1 = (bandSystemSet c a, bandEnds a σ) := Prod.ext hB he
  have hfst : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.fst : ℝ × ℝ × ℝ → ℝ) :=
    contDiff_fst.contMDiff
  have hsnd : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (Prod.snd : ℝ × ℝ × ℝ → ℝ × ℝ) :=
    contDiff_snd.contMDiff
  have hG : ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ))) (I.prod 𝓘(ℝ)) ∞
      (fun z : ℝ × S × ℝ => (Ψ z.1 z.2.1, z.2.2)) :=
    (hΨ.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  have hid : ∀ f : ℝ × ℝ → S × ℝ, Prod.map (Ψ 0) (id : ℝ → ℝ) ∘ f = f := fun f =>
    funext fun p => Prod.ext (h0 _) rfl
  refine ⟨n, m, fun u i => Prod.map (Ψ u) (id : ℝ → ℝ) ∘ c i,
    fun u k => Prod.map (Ψ u) (id : ℝ → ℝ) ∘ a k, σ, ⟨fun i => ?_, fun k => ?_⟩,
    fun u hu => (hemb u hu).isTangleParam hc, ?_, mapEmbedding_eq_of_eq _ hT⟩
  · exact hG.comp (hfst.prodMk ((hc.1.1.1 i).comp hsnd))
  · exact hG.comp_contMDiffOn (hfst.contMDiffOn.prodMk
      ((hc.1.2.1 k).comp hsnd.contMDiffOn fun p hp => hp.2))
  · simpa only [hid] using hT

end Skein.StatedTangle
