/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.TrivialUnion
import Canon.Lemmas.Skein.TorusTwistLinking
import Canon.Lemmas.Skein.TrivialKnot

/-!
# Framed links that are the image of the flat annulus under a coordinate ball

A trivial framed knot of an oriented manifold is the image of the standard flat annulus
`Skein.standardAnnulus` under an oriented coordinate ball.  This file collects what is known of a
framed link `T` with `(T : Set M) = φ '' standardAnnulus`, stated on the annulus itself, so that
it can be used wherever the trivial framed knot is spelled out.

## Main results

* `Skein.isTrivialUnion_empty_of_coe_eq_image`: such a link is the union of the empty link and a
  trivial framed knot.
* `Skein.SkeinModule.mk_eq_of_coe_eq_image`: its class in the Kauffman bracket skein module is
  `-(A² + A⁻²) [∅]`.
* `Skein.FramedLink.numComponentsB_eq_one_of_coe_eq_image`: it has one component.
* `Skein.FramedLink.framing_eq_zero_of_coe_eq_image`: in `ℝ³` its total framing is `0`.
* `Skein.FramedLink.framing_eq_one_of_coe_eq_bandSet_torusBand`: the band over the diagonal of
  the torus of revolution, an unknotted band with one full twist, has total framing `1`, and so
* `Skein.bandSet_torusBand_ne_image_standardAnnulus`: it is not the image of the flat annulus
  under an oriented coordinate ball of `ℝ³`.
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace Skein

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A framed link whose underlying set is the image of the standard flat annulus under an
oriented coordinate ball is the union of the empty link and a trivial framed knot. -/
theorem isTrivialUnion_empty_of_coe_eq_image [T2Space M] {o : Manifold.Orientation I M}
    {T : FramedLink I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ)
    (h : (T : Set M) = φ '' standardAnnulus) : IsTrivialUnion o ∅ T :=
  ⟨φ, hφ, by simp, by rw [h, FramedLink.coe_empty, empty_union]⟩

/-- **The value of the trivial framed knot.**  A framed link whose underlying set is the image
of the standard flat annulus under an oriented coordinate ball has the class `-(A² + A⁻²) [∅]`
in the Kauffman bracket skein module. -/
theorem SkeinModule.mk_eq_of_coe_eq_image [T2Space M] (o : Manifold.Orientation I M) (R : Type*)
    [CommRing R]
    (A : Rˣ) {T : FramedLink I M} {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ)
    (h : (T : Set M) = φ '' standardAnnulus) :
    SkeinModule.mk o R A T =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • SkeinModule.mk o R A ∅) :=
  SkeinModule.mk_trivialUnion o R A (isTrivialUnion_empty_of_coe_eq_image hφ h)

/-- A framed link whose underlying set is the image of the standard flat annulus under an
oriented coordinate ball has one component. -/
theorem FramedLink.numComponentsB_eq_one_of_coe_eq_image [T2Space M]
    {o : Manifold.Orientation I M} {T : FramedLink I M} {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsOrientedBall o φ) (h : (T : Set M) = φ '' standardAnnulus) :
    T.numComponentsB = 1 :=
  FramedLink.numComponents_eq (SkeinModule.isBandFamily_comp_tiltedBand hφ 0) <| by
    rw [h, bandSet_comp φ fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero]

end Manifold

section Euclidean

variable {T : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
  {o : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
  {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **The trivial framed knot has framing `0`.**  A framed link of `ℝ³` whose underlying set is
the image of the standard flat annulus under an oriented coordinate ball has total framing `0`:
the two edges of the flat annulus are not linked. -/
theorem FramedLink.framing_eq_zero_of_coe_eq_image (hφ : IsOrientedBall o φ)
    (h : (T : Set (EuclideanSpace ℝ (Fin 3))) = φ '' standardAnnulus) : T.framing = 0 := by
  rw [(isTrivialUnion_empty_of_coe_eq_image hφ h).framing_eq]
  have h0 : ((∅ : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :
      Set (EuclideanSpace ℝ (Fin 3))) = bandSet (fun i : Fin 0 => i.elim0) := by
    ext x
    simp only [FramedLink.coe_empty, mem_empty_iff_false, bandSet, mem_ofPred_eq, false_iff]
    rintro ⟨i, -⟩
    exact i.elim0
  exact FramedLink.framing_eq_of_framingIntegral_eq _
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    h0 (z := 0) (by simp [framingIntegral])

/-- **A band with one full twist has framing `1`.**  A framed link of `ℝ³` swept out by the band
over the diagonal of the torus of revolution (`Skein.torusBand 1 1`), an unknotted band whose
cross-section makes one full right-handed turn about the core, has total framing `1`. -/
theorem FramedLink.framing_eq_one_of_coe_eq_bandSet_torusBand
    (h : (T : Set (EuclideanSpace ℝ (Fin 3))) = bandSet fun _ : Fin 1 => torusBand 1 1) :
    T.framing = 1 :=
  T.framing_eq_of_framingIntegral_eq (isBandFamily_torusBand isCoprime_one_right) h
    framingIntegral_torusBand_diagonal

/-- **A band with one full twist is not a trivial framed knot.**  The band over the diagonal of
the torus of revolution is not the image of the standard flat annulus under any oriented
coordinate ball of `ℝ³`: its total framing is `1`, that of such an image is `0`. -/
theorem bandSet_torusBand_ne_image_standardAnnulus (hφ : IsOrientedBall o φ) :
    (bandSet fun _ : Fin 1 => torusBand 1 1) ≠ φ '' standardAnnulus := by
  intro h
  let K : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    ⟨bandSet fun _ : Fin 1 => torusBand 1 1, 1, _, isBandFamily_torusBand isCoprime_one_right, rfl⟩
  have h1 : K.framing = 1 := FramedLink.framing_eq_one_of_coe_eq_bandSet_torusBand rfl
  have h0 : K.framing = 0 := FramedLink.framing_eq_zero_of_coe_eq_image hφ h
  omega

end Euclidean

end Skein
