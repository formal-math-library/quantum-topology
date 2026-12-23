/-
The kink with the other strand on top, and the Kauffman quadruple of the two kinks.
-/
import Canon.Lemmas.Skein.Kink.Triple
import Canon.Lemmas.Skein.Curl.Mirror
import Canon.Lemmas.Skein.OrientedBall
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Lemmas.Skein.CrossingChange
import Canon.Skein.Kauffman

/-!
# The kink with the other strand on top

The reflection of `ℝ³` in the plane `z = 0` commutes with the exponential polar covering, so the
mirror image of the kink is again the image of a band under the covering: the kink with the
other strand on top, `Skein.Kink.kinkMirror`.  In the cube of the crossing it is the crossing
with the other strand on top, and outside the cube it agrees with the kink, which is flat there.
The two kinks and the two smoothings of the kink form a Kauffman quadruple.  The Kauffman
brackets of the two kinks are `A³ (A² + A⁻²)` and `A⁻³ (A² + A⁻²)`, so the two kinks are not
isotopic.

## Main definitions and results

* `Skein.Kink.kinkBands`, `Skein.Kink.kinkMirrorBands`: the bands of the two kinks.
* `Skein.Kink.kinkMirror`: the kink with the other strand on top.
* `Skein.Kink.isKauffmanQuadruple_kink`: the Kauffman quadruple of the two kinks.
* `Skein.Kink.isSkeinTriple_kinkMirror`: the skein triple of the kink with the other strand on
  top.
* `Skein.Kink.bracket_kink`, `Skein.Kink.bracket_kinkMirror`: the two Kauffman brackets.
* `Skein.Kink.not_isotopicB_kink_kinkMirror`, `Skein.Kink.mk_kink_ne_mk_kinkMirror`: the two
  kinks are not isotopic.
* `Skein.Kink.exists_bands_of_sdiff_cover_eq`: a set that agrees with the kink outside the cube
  of its crossing gives the two kinks, with their bands, when a crossing is put into the cube.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.Kink

open Skein.Curl (reflect reflect_reflect reflect_injective reflect_image
  reflect_image_standardBall reflect_image_crossingTangle reflect_overStrip reflect_underStrip)

open KauffmanSphere (E3)

/-! ### The reflection -/

/-- The reflection in the plane `z = 0` commutes with the exponential polar covering. -/
theorem cover_reflect (p : E3) : cover (reflect p) = reflect (cover p) := by
  ext k
  fin_cases k <;> simp [cover, reflect]

/-- The reflection fixes the points of the plane `z = 0`. -/
theorem reflect_eq_self {p : E3} (h : p 2 = 0) : reflect p = p := by
  ext k
  fin_cases k <;> simp [reflect, h]

/-- The reflection is smooth. -/
theorem contDiff_reflect : ContDiff ℝ ∞ reflect := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · simpa [reflect] using (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  · simpa [reflect] using (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  · simpa [reflect] using ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff (n := ∞)).neg

/-- The differential of the reflection is injective at every point. -/
theorem injective_fderiv_reflect (x : E3) : Function.Injective (fderiv ℝ reflect x) := by
  have hd : ∀ y, DifferentiableAt ℝ reflect y := fun y =>
    contDiff_reflect.differentiable (by simp) y
  have hcomp : fderiv ℝ (reflect ∘ reflect) x =
      (fderiv ℝ reflect (reflect x)).comp (fderiv ℝ reflect x) :=
    fderiv_comp x (hd _) (hd x)
  have hid : reflect ∘ reflect = id := funext reflect_reflect
  rw [hid, fderiv_id] at hcomp
  intro v w hvw
  have := congrArg (fderiv ℝ reflect (reflect x)) hvw
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← hcomp] at this
  exact this

/-- The image under the reflection of the image of a set under the covering is the image under
the covering of the reflected set. -/
theorem reflect_image_cover (S : Set E3) : reflect '' (cover '' S) = cover '' (reflect '' S) := by
  rw [image_image, image_image]
  exact image_congr fun p _ => (cover_reflect p).symm

/-- The image of the standard cube under the covering is symmetric under the reflection. -/
theorem reflect_image_cover_standardBall :
    reflect '' (cover '' standardBall) = cover '' standardBall := by
  rw [reflect_image_cover, reflect_image_standardBall]

/-! ### The bands of the two kinks -/

/-- The band of the kink. -/
def kinkBands : Fin 1 → ℝ × ℝ → E3 := fun _ p => cover (kinkBand p)

/-- The band of the kink is a family of bands. -/
theorem isBandFamily_kinkBands : IsBandFamily 𝓘(ℝ, E3) kinkBands :=
  isLatticeCover_cover.isBandFamily isBandFamilyMod_kinkBand

/-- The band of the kink sweeps out the kink. -/
theorem coe_kink_eq_bandSet : (kink : Set E3) = bandSet kinkBands :=
  (bandSet_comp cover _).symm

/-- The upper band of the standard crossing is, through the covering, a lengthwise piece of the
band of the kink. -/
theorem isCrossStrip_kinkBands_over : IsCrossStrip kinkBands cover overStrip :=
  ⟨0, 0, 1 / 384, 1, by norm_num, by norm_num,
    fun t ht s hs => congrArg cover (kinkBand_over ht hs)⟩

/-- The lower band of the standard crossing is, through the covering, a lengthwise piece of the
band of the kink. -/
theorem isCrossStrip_kinkBands_under : IsCrossStrip kinkBands cover underStrip := by
  refine ⟨0, 1 / 2, 1 / 384, -1, by norm_num, by norm_num, fun t ht s hs => ?_⟩
  show cover (kinkBand (1 / 2 + 1 / 384 * t, -1 * s)) = cover (underStrip (t, s))
  rw [kinkBand_under ht hs, cover_eq_iff, add_sub_cancel_left]
  exact AddSubgroup.mem_zmultiples period

/-- The band of the kink with the other strand on top: the mirror image of the band of the
kink. -/
def kinkMirrorBands : Fin 1 → ℝ × ℝ → E3 := fun i p => reflect (kinkBands i p)

/-- The mirror image of the band of the kink is a family of bands. -/
theorem isBandFamily_kinkMirrorBands : IsBandFamily 𝓘(ℝ, E3) kinkMirrorBands :=
  isBandFamily_kinkBands.comp_of_injOn contDiff_reflect.contMDiff reflect_injective.injOn
    (fun x _ => by
      rw [mfderiv_eq_fderiv]
      exact injective_fderiv_reflect x)
    (fun _ _ => BoundarylessManifold.isInteriorPoint)

/-- The kink with the other strand on top: the mirror image of the kink in the plane `z = 0`. -/
def kinkMirror : FramedLink 𝓘(ℝ, E3) E3 where
  carrier := reflect '' (kink : Set E3)
  exists_bands := ⟨1, kinkMirrorBands, isBandFamily_kinkMirrorBands, by
    rw [coe_kink_eq_bandSet]
    exact (bandSet_comp reflect kinkBands).symm⟩

/-- The carrier of the kink with the other strand on top is the mirror image of the kink. -/
theorem coe_kinkMirror : (kinkMirror : Set E3) = reflect '' (kink : Set E3) :=
  rfl

/-- The band of the kink with the other strand on top sweeps it out. -/
theorem coe_kinkMirror_eq_bandSet : (kinkMirror : Set E3) = bandSet kinkMirrorBands := by
  rw [coe_kinkMirror, coe_kink_eq_bandSet]
  exact (bandSet_comp reflect kinkBands).symm

/-- The upper band of the crossing with the other strand on top is, through the covering, a
lengthwise piece of the band of the kink with the other strand on top. -/
theorem isCrossStrip_kinkMirrorBands_over :
    IsCrossStrip kinkMirrorBands cover oppositeOverStrip := by
  obtain ⟨i, t₀, c, e, hc, he, h⟩ := isCrossStrip_kinkBands_under
  refine ⟨i, t₀, c, e, hc, he, fun t ht s hs => ?_⟩
  show reflect (kinkBands i (t₀ + c * t, e * s)) = _
  rw [h t ht s hs, ← cover_reflect, reflect_underStrip]

/-- The lower band of the crossing with the other strand on top is, through the covering, a
lengthwise piece of the band of the kink with the other strand on top. -/
theorem isCrossStrip_kinkMirrorBands_under :
    IsCrossStrip kinkMirrorBands cover oppositeUnderStrip := by
  obtain ⟨i, t₀, c, e, hc, he, h⟩ := isCrossStrip_kinkBands_over
  refine ⟨i, t₀, c, e, hc, he, fun t ht s hs => ?_⟩
  show reflect (kinkBands i (t₀ + c * t, e * s)) = _
  rw [h t ht s hs, ← cover_reflect, reflect_overStrip]

/-! ### The two kinks in the cube of the crossing and outside it -/

/-- In the cube of the crossing the kink is the standard crossing. -/
theorem kink_inter_cover :
    (kink : Set E3) ∩ cover '' standardBall = cover '' (crossingTangle ∩ standardBall) := by
  rw [coe_kink, isLatticeCover_cover.image_inter_image, saturation_strand,
    coverCrossing_inter_standardBall]

/-- In the cube of the crossing the `0`-smoothing of the kink is the standard `0`-smoothing. -/
theorem kinkZero_inter_cover :
    (kinkZero : Set E3) ∩ cover '' standardBall = cover '' (zeroSmoothing ∩ standardBall) := by
  rw [coe_kinkZero, isLatticeCover_cover.image_inter_image, saturation_coverZero,
    coverZero_inter_standardBall]

/-- In the cube of the crossing the `∞`-smoothing of the kink is the standard `∞`-smoothing. -/
theorem kinkInfty_inter_cover :
    (kinkInfty : Set E3) ∩ cover '' standardBall = cover '' (inftySmoothing ∩ standardBall) := by
  rw [coe_kinkInfty, isLatticeCover_cover.image_inter_image, saturation_ringSet,
    coverInfty_inter_standardBall]

/-- Outside the cube of the crossing the kink agrees with its `0`-smoothing. -/
theorem kink_diff_cover_eq_kinkZero :
    (kink : Set E3) \ cover '' standardBall = (kinkZero : Set E3) \ cover '' standardBall := by
  rw [coe_kink, coe_kinkZero]
  apply isLatticeCover_cover.image_diff_image_eq
  rw [saturation_strand, saturation_coverZero]
  ext p
  simp only [mem_sdiff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(mem_coverZero_iff_of_notMem h2).2 ((mem_coverCrossing_iff_of_notMem h2).1 h1), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(mem_coverCrossing_iff_of_notMem h2).2 ((mem_coverZero_iff_of_notMem h2).1 h1), h2⟩

/-- Outside the cube of the crossing the kink agrees with its `∞`-smoothing. -/
theorem kink_diff_cover_eq_kinkInfty :
    (kink : Set E3) \ cover '' standardBall = (kinkInfty : Set E3) \ cover '' standardBall := by
  rw [coe_kink, coe_kinkInfty]
  apply isLatticeCover_cover.image_diff_image_eq
  rw [saturation_strand, saturation_ringSet]
  ext p
  simp only [mem_sdiff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(mem_coverInfty_iff_of_notMem h2).2 ((mem_coverCrossing_iff_of_notMem h2).1 h1), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(mem_coverCrossing_iff_of_notMem h2).2 ((mem_coverInfty_iff_of_notMem h2).1 h1), h2⟩

/-- In the cube of the crossing the kink with the other strand on top is the crossing with the
other strand on top. -/
theorem kinkMirror_inter_cover :
    (kinkMirror : Set E3) ∩ cover '' standardBall =
      cover '' (oppositeCrossingTangle ∩ standardBall) := by
  rw [coe_kinkMirror, ← reflect_image_cover_standardBall, ← image_inter reflect_injective,
    kink_inter_cover, reflect_image_cover, image_inter reflect_injective,
    reflect_image_crossingTangle, reflect_image_standardBall]

/-- Outside the cube of the crossing the kink lies in the plane `z = 0`, so it agrees there with
the kink with the other strand on top. -/
theorem kink_diff_cover_eq_kinkMirror :
    (kink : Set E3) \ cover '' standardBall = (kinkMirror : Set E3) \ cover '' standardBall := by
  have hflat : ∀ q ∈ (kink : Set E3) \ cover '' standardBall, reflect q = q := by
    intro q hq
    rw [kink_diff_cover_eq_kinkZero, coe_kinkZero] at hq
    obtain ⟨⟨p, hp, rfl⟩, -⟩ := hq
    exact reflect_eq_self (by rw [cover_apply_two]; exact hp.1)
  have him : reflect '' ((kink : Set E3) \ cover '' standardBall) =
      (kinkMirror : Set E3) \ cover '' standardBall := by
    rw [image_sdiff reflect_injective, reflect_image_cover_standardBall, coe_kinkMirror]
  rw [← him]
  ext q
  constructor
  · exact fun hq => ⟨q, hq, hflat q hq⟩
  · rintro ⟨p, hp, rfl⟩
    rw [hflat p hp]
    exact hp

/-- **The Kauffman quadruple of the two kinks.**  The kink, the kink with the other strand on
top, and the two smoothings of the kink form a Kauffman quadruple of `ℝ³`, the crossing being
seen in the chart given by the exponential polar covering. -/
theorem isKauffmanQuadruple_kink :
    IsKauffmanQuadruple (Manifold.Orientation.euclidean 3) kink kinkMirror kinkZero kinkInfty :=
  ⟨cover, isOrientedBall_cover,
    ⟨1, kinkBands, isBandFamily_kinkBands, coe_kink_eq_bandSet, isCrossStrip_kinkBands_over,
      isCrossStrip_kinkBands_under⟩,
    ⟨1, kinkMirrorBands, isBandFamily_kinkMirrorBands, coe_kinkMirror_eq_bandSet,
      isCrossStrip_kinkMirrorBands_over, isCrossStrip_kinkMirrorBands_under⟩,
    kink_inter_cover, kinkMirror_inter_cover, kinkZero_inter_cover, kinkInfty_inter_cover,
    kink_diff_cover_eq_kinkMirror, kink_diff_cover_eq_kinkZero, kink_diff_cover_eq_kinkInfty⟩

/-! ### The skein triple of the kink with the other strand on top -/

/-- The crossing with the other strand on top is the standard crossing turned by a quarter turn
about the vertical axis. -/
theorem oppositeCrossingTangle_eq_image_quarterTurn :
    oppositeCrossingTangle = quarterTurn '' crossingTangle := by
  rw [image_quarterTurn]
  ext p
  simp only [oppositeCrossingTangle, crossingTangle, mem_union, mem_ofPred_eq]
  simp [hill_neg, abs_neg, or_comm]

/-- The upper strip of the standard crossing turned by a quarter turn is the upper strip of the
crossing with the other strand on top, with the opposite transverse direction. -/
theorem quarterTurn_overStrip (t s : ℝ) :
    quarterTurn (overStrip (t, s)) = oppositeOverStrip (t, -s) := by
  rw [quarterTurn_apply]
  ext k
  fin_cases k <;> simp [oppositeOverStrip, overStrip]
  ring

/-- The lower strip of the standard crossing turned by a quarter turn is the lower strip of the
crossing with the other strand on top, run through backwards. -/
theorem quarterTurn_underStrip (t s : ℝ) :
    quarterTurn (underStrip (t, s)) = oppositeUnderStrip (-t, s) := by
  rw [quarterTurn_apply]
  ext k
  fin_cases k <;> simp [oppositeUnderStrip, underStrip, hill_neg]

/-- Seen after a quarter turn, the kink with the other strand on top is the crossing whose
smoothings are the `∞`-smoothing and the `0`-smoothing of the kink, in this order. -/
theorem isSkeinTriple_kinkMirror :
    IsSkeinTriple (Manifold.Orientation.euclidean 3) kinkMirror kinkInfty kinkZero := by
  have hball := image_comp_quarterTurn_standardBall cover
  refine ⟨cover ∘ quarterTurn, isOrientedBall_cover.comp_quarterTurn,
    ⟨1, kinkMirrorBands, isBandFamily_kinkMirrorBands, coe_kinkMirror_eq_bandSet,
      isCrossStrip_kinkMirrorBands_over.of_eq_flip fun t s => ?_,
      isCrossStrip_kinkMirrorBands_under.of_eq_reverse fun t s => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, quarterTurn_overStrip]
  · rw [Function.comp_apply, quarterTurn_underStrip]
  · rw [hball, kinkMirror_inter_cover, image_comp_quarterTurn,
      ← oppositeCrossingTangle_eq_image_quarterTurn]
  · rw [hball, kinkInfty_inter_cover, image_comp_quarterTurn,
      ← inftySmoothing_eq_image_quarterTurn]
  · rw [hball, kinkZero_inter_cover, image_comp_quarterTurn,
      ← zeroSmoothing_eq_image_quarterTurn]
  · rw [hball]
    exact kink_diff_cover_eq_kinkMirror.symm.trans kink_diff_cover_eq_kinkInfty
  · rw [hball]
    exact kink_diff_cover_eq_kinkMirror.symm.trans kink_diff_cover_eq_kinkZero

/-! ### The Kauffman brackets of the two kinks -/

section Bracket

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The Kauffman bracket of the kink is `A³ (A² + A⁻²)`. -/
theorem bracket_kink :
    (kink.bracket A : R) =
      (A : R) ^ 3 * ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) := by
  have h := congrArg (SkeinModule.bracket A) (mk_kink R A)
  rwa [SkeinModule.bracket_mk, map_smul, SkeinModule.bracket_mk, FramedLink.bracket_empty,
    smul_eq_mul, mul_one] at h

/-- The Kauffman bracket of the `0`-smoothing of the kink is `(A² + A⁻²)²`. -/
theorem bracket_kinkZero :
    (kinkZero.bracket A : R) =
      ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) *
        ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) := by
  have h := congrArg (SkeinModule.bracket A) (mk_kinkZero R A)
  rwa [SkeinModule.bracket_mk, map_smul, map_smul, SkeinModule.bracket_mk,
    FramedLink.bracket_empty, smul_eq_mul, smul_eq_mul, mul_one] at h

/-- The Kauffman bracket of the `∞`-smoothing of the kink is `-(A² + A⁻²)`. -/
theorem bracket_kinkInfty :
    (kinkInfty.bracket A : R) =
      -((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) := by
  have h := congrArg (SkeinModule.bracket A) (mk_kinkInfty R A)
  rwa [SkeinModule.bracket_mk, map_neg, map_smul, SkeinModule.bracket_mk,
    FramedLink.bracket_empty, smul_eq_mul, mul_one] at h

/-- The Kauffman bracket of the kink with the other strand on top is `A⁻³ (A² + A⁻²)`. -/
theorem bracket_kinkMirror :
    (kinkMirror.bracket A : R) =
      ((A⁻¹ : Rˣ) : R) ^ 3 * ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) := by
  have h : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  rw [isSkeinTriple_kinkMirror.bracket_eq A, bracket_kinkInfty, bracket_kinkZero]
  linear_combination
    (((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) * (A : R)) * h

end Bracket

/-- **The two kinks are not isotopic.**  At `A = 2` the Kauffman bracket of the kink is `34` and
that of the kink with the other strand on top is `17/32`. -/
theorem not_isotopicB_kink_kinkMirror : ¬ kink.IsotopicB kinkMirror := by
  intro h
  have hb := h.bracket_eq (R := ℚ) (Units.mk0 2 two_ne_zero)
  rw [bracket_kink, bracket_kinkMirror] at hb
  norm_num at hb

/-- The isotopy classes of the two kinks are different. -/
theorem mk_kink_ne_mk_kinkMirror :
    (⟦kink⟧ : LinkClass 𝓘(ℝ, E3) E3) ≠ ⟦kinkMirror⟧ := fun h =>
  not_isotopicB_kink_kinkMirror (Quotient.exact h)

/-! ### Sets that agree with the kink outside the cube of its crossing -/

/-- The exponential polar covering is smooth, its differential is bijective at every point, and
it is injective on the standard cube. -/
theorem contMDiff_cover_bijective_mfderiv_injOn :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ cover ∧
      (∀ p, Function.Bijective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) cover p)) ∧
      InjOn cover standardBall :=
  ⟨isOrientedBall_cover.1, isOrientedBall_cover.bijective_mfderiv, isOrientedBall_cover.2.2⟩

/-- If a set agrees with the kink outside the cube of its crossing, emptying the cube and
putting the standard crossing into it gives the kink, and putting the crossing with the other
strand on top into it gives the kink with the other strand on top. -/
theorem sdiff_iUnion_union_iUnion_of_sdiff_cover_eq {S : Set E3}
    (hS : S \ cover '' standardBall = (kink : Set E3) \ cover '' standardBall)
    (ε : Fin 1 → Bool) :
    (S \ ⋃ _ : Fin 1, cover '' standardBall) ∪
        ⋃ j : Fin 1, cover '' ((if ε j then crossingTangle else oppositeCrossingTangle) ∩
          standardBall) = if ε 0 then (kink : Set E3) else kinkMirror :=
  sdiff_iUnion_union_iUnion_crossingChange hS kink_inter_cover kinkMirror_inter_cover
    kink_diff_cover_eq_kinkMirror ε

/-- If a set agrees with the kink outside the cube of its crossing, each of the two sets obtained
from it by emptying the cube and putting one of the two crossings into it is swept out by a
family of bands of which the two bands of the crossing are lengthwise pieces. -/
theorem exists_bands_of_sdiff_cover_eq {S : Set E3}
    (hS : S \ cover '' standardBall = (kink : Set E3) \ cover '' standardBall)
    (ε : Fin 1 → Bool) :
    ∃ (m : ℕ) (b : Fin m → ℝ × ℝ → E3), IsBandFamily 𝓘(ℝ, E3) b ∧
      (S \ ⋃ _ : Fin 1, cover '' standardBall) ∪
        ⋃ j : Fin 1, cover '' ((if ε j then crossingTangle else oppositeCrossingTangle) ∩
          standardBall) = bandSet b ∧
      ∀ j : Fin 1, IsCrossStrip b cover (if ε j then overStrip else oppositeOverStrip) ∧
        IsCrossStrip b cover (if ε j then underStrip else oppositeUnderStrip) :=
  exists_bands_crossingChange
    ⟨1, kinkBands, isBandFamily_kinkBands, coe_kink_eq_bandSet, isCrossStrip_kinkBands_over,
      isCrossStrip_kinkBands_under⟩
    ⟨1, kinkMirrorBands, isBandFamily_kinkMirrorBands, coe_kinkMirror_eq_bandSet,
      isCrossStrip_kinkMirrorBands_over, isCrossStrip_kinkMirrorBands_under⟩
    hS kink_inter_cover kinkMirror_inter_cover kink_diff_cover_eq_kinkMirror ε

/-- The centre of the cube of the crossing does not lie on the kink. -/
theorem cover_zero_notMem_kink : cover 0 ∉ (kink : Set E3) := by
  intro h
  have h' : cover 0 ∈ (kink : Set E3) ∩ cover '' standardBall :=
    ⟨h, mem_image_of_mem _ zero_mem_standardBall⟩
  rw [kink_inter_cover] at h'
  obtain ⟨q, ⟨hq, hqB⟩, hqe⟩ := h'
  have hq0 : q = 0 := isOrientedBall_cover.2.2 hqB zero_mem_standardBall hqe
  exact zero_notMem_crossingTangle (hq0 ▸ hq)

end Skein.Kink
