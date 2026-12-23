import Canon.Lemmas.Skein.GridCrossing
import Canon.Lemmas.Skein.TorusFrameCover
import Canon.Lemmas.Skein.TorusSlopeBand
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.Cable
import Canon.Skein.CurveClass
import Canon.Lemmas.Skein.CurveClassInterior

/-!
# The product of two curves of the torus crossing once

Two slope curves `(p, q)` and `(r, s)` of the torus with `p s - q r = 1` cross in one point.  In
the skein algebra of the torus the product of their classes, the first curve above the second, is
resolved by one skein relation into the classes of the curves of slopes `(p + r, q + s)` and
`(p - r, q - s)`, with coefficients `A` and `A⁻¹`.  This is the one-crossing case of the
product-to-sum formula of Frohman and Gelca.

## Main results

* `Skein.exists_isSkeinTriple_torusCurve`: the vertical bands over the curves are isotopic to the
  links of a skein triple.
* `Skein.mk_torusCurve_union_of_det_eq_one`: the relation for framed links with the given
  underlying sets, at any heights.
* `Skein.curveClass_torusCurve_mul_of_det_eq_one`: the relation for the classes of the curves in
  the skein algebra.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- The height change `up` maps a segment of heights onto a segment of positive heights. -/
theorem Height.image_up_Icc (a b : ℝ) :
    Height.up '' Icc a b = Icc (Real.exp a) (Real.exp b) := by
  ext y
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    exact ⟨Real.exp_le_exp.2 h1, Real.exp_le_exp.2 h2⟩
  · rintro ⟨h1, h2⟩
    have hy : 0 < y := lt_of_lt_of_le (Real.exp_pos a) h1
    exact ⟨Real.log y, ⟨(Real.le_log_iff_exp_le hy).2 h1, (Real.log_le_iff_le_exp hy).2 h2⟩,
      Real.exp_log hy⟩

/-- The height change `down` maps a segment of heights onto a segment of negative heights. -/
theorem Height.image_down_Icc (a b : ℝ) :
    Height.down '' Icc a b = Icc (-Real.exp (-a)) (-Real.exp (-b)) := by
  ext y
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    exact ⟨neg_le_neg (Real.exp_le_exp.2 (neg_le_neg h1)),
      neg_le_neg (Real.exp_le_exp.2 (neg_le_neg h2))⟩
  · rintro ⟨h1, h2⟩
    have hy : 0 < -y := by linarith [Real.exp_pos (-b)]
    refine ⟨-Real.log (-y), ⟨?_, ?_⟩, ?_⟩
    · rw [le_neg, Real.log_le_iff_le_exp hy]
      linarith
    · rw [neg_le, Real.le_log_iff_exp_le hy]
      linarith
    · show -Real.exp (- -Real.log (-y)) = y
      rw [neg_neg, Real.exp_log hy, neg_neg]

/-- The product of a coprime slope curve of the torus with a segment of heights is the
underlying set of a framed link of the thickened torus. -/
theorem coe_ofSet_torusCurve_prod_Icc {p q : ℤ} (h : IsCoprime p q) {a b : ℝ} (hab : a < b) :
    ((FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (torusCurve p q ×ˢ Icc a b) :
      FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)) :
        Set ((Circle × Circle) × ℝ)) = torusCurve p q ×ˢ Icc a b :=
  FramedLink.coe_ofSet (exists_isBandFamily_torusCurve_prod_Icc h hab)

/-- **The skein triple of two slope curves of the torus crossing once.**  Let `p s - q r = 1`.
Let `L` be a framed link of the thickened torus made of the vertical band over the curve of slope
`(p, q)` between the heights `a` and `b` and the vertical band over the curve of slope `(r, s)`
between the lower heights `c` and `d`, and let `L₊` and `L₋` be the vertical bands over the curves
of slopes `(p + r, q + s)` and `(p - r, q - s)`, at any heights.  Then `L`, `L₊`, `L₋` are isotopic
to the three framed links of a skein triple. -/
theorem exists_isSkeinTriple_torusCurve {p q r s : ℤ} (h : p * s - q * r = 1)
    {a b c d a₀ b₀ a₁ b₁ : ℝ} (hab : a < b) (hcd : c < d) (hda : d < a) (h₀ : a₀ < b₀)
    (h₁ : a₁ < b₁)
    {L L0 Li : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (hL : (L : Set ((Circle × Circle) × ℝ)) =
      torusCurve p q ×ˢ Icc a b ∪ torusCurve r s ×ˢ Icc c d)
    (hL0 : (L0 : Set ((Circle × Circle) × ℝ)) = torusCurve (p + r) (q + s) ×ˢ Icc a₀ b₀)
    (hLi : (Li : Set ((Circle × Circle) × ℝ)) = torusCurve (p - r) (q - s) ×ˢ Icc a₁ b₁) :
    ∃ Kp K0 Ki : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
      IsSkeinTriple (thickenedOrientation Surface.torusOrientation) Kp K0 Ki ∧
        L.IsotopicB Kp ∧ L0.IsotopicB K0 ∧ Li.IsotopicB Ki := by
  refine (isLatticeCover_frameCover_int h).exists_isSkeinTriple_isotopicB
    (preserves_frameCover_int h) hab hcd hda h₀ h₁ ?_ ?_ ?_
  · rw [hL, image_union, frameCover_image_fst_axis, frameCover_image_snd_axis]
  · rw [hL0, frameCover_image_diagonal]
  · rw [hLi, frameCover_image_antidiagonal]

/-- **The skein relation of two slope curves of the torus crossing once**: for the framed links of
`Skein.exists_isSkeinTriple_torusCurve`, `[L] = A [L₊] + A⁻¹ [L₋]` in the skein module. -/
theorem mk_torusCurve_union_of_det_eq_one (R : Type*) [CommRing R] (A : Rˣ) {p q r s : ℤ}
    (h : p * s - q * r = 1) {a b c d a₀ b₀ a₁ b₁ : ℝ} (hab : a < b) (hcd : c < d) (hda : d < a)
    (h₀ : a₀ < b₀) (h₁ : a₁ < b₁)
    {L L0 Li : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (hL : (L : Set ((Circle × Circle) × ℝ)) =
      torusCurve p q ×ˢ Icc a b ∪ torusCurve r s ×ˢ Icc c d)
    (hL0 : (L0 : Set ((Circle × Circle) × ℝ)) = torusCurve (p + r) (q + s) ×ˢ Icc a₀ b₀)
    (hLi : (Li : Set ((Circle × Circle) × ℝ)) = torusCurve (p - r) (q - s) ×ˢ Icc a₁ b₁) :
    SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L =
      (A : R) • SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L0 +
        ((A⁻¹ : Rˣ) : R) •
          SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A Li := by
  refine (isLatticeCover_frameCover_int h).mk_crossBands (preserves_frameCover_int h) R A
    hab hcd hda h₀ h₁ ?_ ?_ ?_
  · rw [hL, image_union, frameCover_image_fst_axis, frameCover_image_snd_axis]
  · rw [hL0, frameCover_image_diagonal]
  · rw [hLi, frameCover_image_antidiagonal]

/-- **The product of two slope curves of the torus crossing once.**  For `p s - q r = 1`, in the
skein algebra of the torus the product of the classes of the curves of slopes `(p, q)` and
`(r, s)` is `A` times the class of the curve of slope `(p + r, q + s)` plus `A⁻¹` times the class
of the curve of slope `(p - r, q - s)`. -/
theorem curveClass_torusCurve_mul_of_det_eq_one (R : Type*) [CommRing R] (A : Rˣ) {p q r s : ℤ}
    (h : p * s - q * r = 1) :
    curveClass Surface.torusOrientation R A (torusCurve p q) *
        curveClass Surface.torusOrientation R A (torusCurve r s) =
      (A : R) • curveClass Surface.torusOrientation R A (torusCurve (p + r) (q + s)) +
        ((A⁻¹ : Rˣ) : R) •
          curveClass Surface.torusOrientation R A (torusCurve (p - r) (q - s)) := by
  have h1 : IsCoprime p q := ⟨s, -r, by linarith⟩
  have h2 : IsCoprime r s := ⟨-q, p, by linarith⟩
  have h3 : IsCoprime (p + r) (q + s) := ⟨s, -r, by linarith⟩
  have h4 : IsCoprime (p - r) (q - s) := ⟨s, -r, by linarith⟩
  have hI : (-1 : ℝ) < 1 := by norm_num
  simp only [curveClass_of_boundaryless]
  rw [SkeinAlgebra.mk_mul_mk]
  refine mk_torusCurve_union_of_det_eq_one R A h (a := Real.exp (-1)) (b := Real.exp 1)
    (c := -Real.exp (- -1)) (d := -Real.exp (-1)) (Real.exp_lt_exp.2 hI)
    (neg_lt_neg (Real.exp_lt_exp.2 (by norm_num))) ?_ hI hI ?_
    (coe_ofSet_torusCurve_prod_Icc h3 hI) (coe_ofSet_torusCurve_prod_Icc h4 hI)
  · linarith [Real.exp_pos (-1 : ℝ)]
  · rw [FramedLink.coe_stack, coe_ofSet_torusCurve_prod_Icc h1 hI,
      coe_ofSet_torusCurve_prod_Icc h2 hI, prodMap_image_prod, prodMap_image_prod, image_id,
      image_id, Height.image_up_Icc, Height.image_down_Icc]

end Skein
