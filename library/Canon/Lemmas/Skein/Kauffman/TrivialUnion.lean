/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BallSign
import Canon.Lemmas.Skein.TrivialUnionLinking

/-!
# A trivial component does not change the framing

A framed link `L'` of `ℝ³` is the union of a framed link `L` and a trivial framed knot
(`Skein.IsTrivialUnion`) when it is `L` together with the image of the standard flat annulus
under a chart of a ball missing `L`.  The total framing of a framed link of `ℝ³`
(`Skein.FramedLink.framing`) is the sum of the linking numbers of the two edges of its bands, and
the two edges of the image of the flat annulus are not linked
(`Skein.gaussLinking_comp_tiltedBand_edges`).

## Main results

* `Skein.framingIntegral_trivialUnion`: the framing integral of a family of bands sweeping out
  the union of a family `b` and the image of the standard flat annulus is that of `b`.
* `Skein.IsTrivialUnion.framing_eq`: adding a trivial framed knot does not change the total
  framing.
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace Skein

open GaussLinking

/-- **Adding a trivial framed knot keeps the framing integral.**  Let `b` be a family of bands in
Euclidean 3-space and `φ` a smooth map with injective differentials which is injective on the
standard ball, whose image of the standard ball misses the bands.  If a family of bands `b'`
sweeps out the union of the bands of `b` and the image of the standard flat annulus, then the
framing integrals of `b'` and `b` are equal: the two edges of the flat annulus are not linked. -/
theorem framingIntegral_trivialUnion {n n' : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {b' : Fin n' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (hb' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b')
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hφ : ContDiff ℝ ∞ φ)
    (hd : ∀ x, Function.Injective (fderiv ℝ φ x)) (hinj : InjOn φ standardBall)
    (hdisj : Disjoint (φ '' standardBall) (bandSet b))
    (h : bandSet b' = bandSet b ∪ φ '' standardAnnulus) :
    framingIntegral b' = framingIntegral b := by
  set a : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun _ p => φ (tiltedBand 0 p) with ha
  have hsub : bandSet (fun _ : Fin 1 => tiltedBand 0) ⊆ standardBall := by
    rintro x ⟨-, s, t, ht, rfl⟩
    exact tiltedBand_mem_standardBall 0 ht
  have hasub : bandSet a = φ '' standardAnnulus := by
    rw [ha, bandSet_comp φ fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero]
  have hab : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) a :=
    (isBandFamily_tiltedBand 0).comp_of_injOn hφ.contMDiff (hinj.mono hsub)
      (fun x _ => by rw [mfderiv_eq_fderiv]; exact hd x)
      fun x _ => BoundarylessManifold.isInteriorPoint
  have hann : standardAnnulus ⊆ standardBall := by
    rw [← bandSet_tiltedBand_zero]
    exact hsub
  have hc : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (Fin.append b a) :=
    hb.append hab (by
      rw [hasub]
      exact (hdisj.mono_left (image_mono hann)).symm)
  have hset : bandSet b' = bandSet (Fin.append b a) := by
    rw [h, bandSet_append, hasub]
  rw [hc.framingIntegral_eq_of_bandSet_eq hb' hset]
  unfold framingIntegral
  rw [Fin.sum_univ_castSucc]
  simp only [edgeCurve_append_castSucc, edgeCurve_append_last]
  rw [gaussLinking_comp_tiltedBand_edges hφ hinj, add_zero]

/-- Adding a trivial framed knot to a framed link of Euclidean 3-space does not change its total
framing. -/
theorem FramedLink.framing_trivialUnion
    {L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hφ : ContDiff ℝ ∞ φ)
    (hd : ∀ x, Function.Injective (fderiv ℝ φ x)) (hinj : InjOn φ standardBall)
    (hdisj : Disjoint (φ '' standardBall) (L : Set (EuclideanSpace ℝ (Fin 3))))
    (h : (L' : Set (EuclideanSpace ℝ (Fin 3))) = (L : Set _) ∪ φ '' standardAnnulus) :
    L'.framing = L.framing := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  obtain ⟨n', b', hb', hL'⟩ := L'.exists_bands
  have hL0 : (L : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b := hL
  have hL0' : (L' : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b' := hL'
  have key := framingIntegral_trivialUnion hb hb' hφ hd hinj (hL0 ▸ hdisj)
    (by rw [← hL0', h, hL0])
  exact L'.framing_eq_of_framingIntegral_eq hb' hL0' (key.trans (L.framingIntegral_eq hb hL0))

/-- **A trivial component does not change the framing.**  Adding a trivial framed knot to a
framed link of Euclidean 3-space does not change its total framing. -/
theorem IsTrivialUnion.framing_eq
    {o : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    {L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (h : IsTrivialUnion o L L') : L'.framing = L.framing := by
  obtain ⟨φ, hφ, hdisj, hL'⟩ := h
  exact FramedLink.framing_trivialUnion hφ.contDiff (fun x => hφ.injective_fderiv x) hφ.2.2
    hdisj hL'

end Skein
