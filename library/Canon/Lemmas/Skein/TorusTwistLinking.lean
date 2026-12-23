/-
The total self-linking numbers of the images in `ℝ³` of the vertical bands over a longitude, over
a meridian and over the diagonal of the torus.
-/
import Canon.Lemmas.Skein.Framing
import Canon.Lemmas.Skein.TorusSlopeBand
import Canon.Lemmas.Skein.ThickTorusEmbedding
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Analysis.GaussLinking.TorusCurves

/-!
# Vertical bands over torus curves, seen in `ℝ³`

The embedding `Skein.TorusChart.thickTorusEmbedding` of the thickened torus into `ℝ³` carries the
vertical band of heights `[-1, 1]` over the slope-`(p, q)` curve of the torus to a band of `ℝ³`
(`Skein.torusBand p q`), whose two edges lie on tori of revolution of tube radii `2 ± π / 4`.

* Over the longitude, of slope `(0, 1)`, the band is a flat annulus: a framed link of `ℝ³` with
  this underlying set has one component and total self-linking number `0`
  (`Skein.selfLinking_of_coe_eq_longitude`).
* Over the meridian, of slope `(1, 0)`, the band is a flat annulus as well, in the plane `y = 0`:
  one component and total self-linking number `0` (`Skein.selfLinking_of_coe_eq_meridian`).
* Over the diagonal, of slope `(1, 1)`, the image of the longitude under the Dehn twist
  `(z, w) ↦ (z * w, w)`, the two edges wind once around each other: a framed link of `ℝ³` with
  this underlying set has one component and total self-linking number `1`
  (`Skein.selfLinking_of_coe_eq_diagonal`).

So the Dehn twist changes the total self-linking number of the longitude band by one.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

open Knot (coords3 coords3_apply)

open GaussLinking TorusChart

/-- The image in `ℝ³` of the vertical band of heights `[-1, 1]` over the slope-`(p, q)` curve of
the torus. -/
def torusBand (p q : ℤ) (x : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  thickTorusEmbedding (Torus.slopeParam p q x.1, x.2)

/-- For coprime `p` and `q`, the image in `ℝ³` of the vertical band over the slope-`(p, q)` curve
of the torus is a family of bands (with one band). -/
theorem isBandFamily_torusBand {p q : ℤ} (h : IsCoprime p q) :
    IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun _ : Fin 1 => torusBand p q) := by
  have hne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    rw [hcon.1, hcon.2] at h
    exact not_isCoprime_zero_zero h
  have hb : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => verticalBand (Torus.slopeParam p q) (fun _ => 0) 1 :=
    isBandFamily_verticalBand_const (I := (𝓡 1).prod (𝓡 1))
      (γ := fun _ : Fin 1 => Torus.slopeParam p q) (m := fun _ => 0) (r := fun _ => 1)
      (fun _ => one_pos) (fun _ => Torus.contMDiff_slopeParam p q)
      (fun _ => Torus.periodic_slopeParam p q)
      (fun _ t => Torus.mfderiv_slopeParam_ne_zero hne t)
      (fun _ t t' e => (Torus.slopeParam_eq_iff h).1 e)
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
      (fun _ t => BoundarylessManifold.isInteriorPoint)
  have hc := hb.comp_of_preserves contMDiff_thickTorusEmbedding injective_thickTorusEmbedding
    preserves_thickTorusEmbedding
  have e : (fun (_ : Fin 1) (x : ℝ × ℝ) =>
      thickTorusEmbedding (verticalBand (Torus.slopeParam p q) (fun _ => 0) 1 x)) =
      fun _ : Fin 1 => torusBand p q := by
    funext _ x
    simp [torusBand]
  rw [e] at hc
  exact hc

/-- The band `Skein.torusBand p q` sweeps out the image of the product of the slope-`(p, q)`
curve of the torus with the segment `[-1, 1]` of heights. -/
theorem bandSet_torusBand (p q : ℤ) :
    bandSet (fun _ : Fin 1 => torusBand p q) =
      thickTorusEmbedding '' (torusCurve p q ×ˢ Icc (-1 : ℝ) 1) := by
  have e : (fun _ : Fin 1 => torusBand p q) = fun (_ : Fin 1) (x : ℝ × ℝ) =>
      thickTorusEmbedding (verticalBand (Torus.slopeParam p q) (fun _ => 0) 1 x) := by
    funext _ x
    simp [torusBand]
  rw [e, bandSet_comp, bandSet_verticalBand_const_const (fun _ : Fin 1 => Torus.slopeParam p q) 0
    one_pos, iUnion_const, range_slopeParam_eq_torusCurve]
  norm_num

/-- The closed curves `s ↦ torusBand p q (s, t)`, in coordinates: curves on the torus of
revolution of tube radius `radius t`. -/
theorem edgeCurve_torusBand (p q : ℤ) (t s : ℝ) :
    edgeCurve (fun _ : Fin 1 => torusBand p q) 0 t s =
      torusPoint (radius t) (p * (2 * Real.pi * s)) (q * (2 * Real.pi * s)) := by
  have h1 : 2 * Real.pi * p * s = p * (2 * Real.pi * s) := by ring
  have h2 : 2 * Real.pi * q * s = q * (2 * Real.pi * s) := by ring
  simp only [edgeCurve, torusBand, Torus.slopeParam, thickTorusEmbedding_exp, coords3_apply,
    torusPoint, h1, h2]
  rfl

/-- The tube radii of the two edges of the bands: `0 < radius (-1) < radius 1 < 4`. -/
theorem radius_neg_one_lt_radius_one : radius (-1) < radius 1 := by
  unfold radius
  have := Real.arctan_strictMono (show (-1 : ℝ) < 1 by norm_num)
  linarith

/-- The framing integral of the band over the longitude of the torus vanishes. -/
theorem framingIntegral_torusBand_longitude :
    framingIntegral (fun _ : Fin 1 => torusBand 0 1) = 4 * Real.pi * ((0 : ℤ) : ℝ) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have e : ∀ t, edgeCurve (fun _ : Fin 1 => torusBand 0 1) 0 t =
      fun s => torusPoint (radius t) 0 (2 * Real.pi * s) := fun t => by
    funext s
    rw [edgeCurve_torusBand]
    simp
  have h := gaussLinking_comp_mul_left hpi (2 * Real.pi) (fun u => torusPoint (radius 1) 0 u)
    (fun u => torusPoint (radius (-1)) 0 u)
  rw [div_self hpi, gaussLinking_torusPoint_longitude] at h
  simp [framingIntegral, e, h]

/-- The framing integral of the band over the meridian of the torus vanishes. -/
theorem framingIntegral_torusBand_meridian :
    framingIntegral (fun _ : Fin 1 => torusBand 1 0) = 4 * Real.pi * ((0 : ℤ) : ℝ) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have e : ∀ t, edgeCurve (fun _ : Fin 1 => torusBand 1 0) 0 t =
      fun s => torusPoint (radius t) (2 * Real.pi * s) 0 := fun t => by
    funext s
    rw [edgeCurve_torusBand]
    simp
  have h := gaussLinking_comp_mul_left hpi (2 * Real.pi) (fun s => torusPoint (radius 1) s 0)
    (fun s => torusPoint (radius (-1)) s 0)
  rw [div_self hpi, gaussLinking_torusPoint_meridian] at h
  simp [framingIntegral, e, h]

/-- The framing integral of the band over the diagonal of the torus is `4π`. -/
theorem framingIntegral_torusBand_diagonal :
    framingIntegral (fun _ : Fin 1 => torusBand 1 1) = 4 * Real.pi * ((1 : ℤ) : ℝ) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have e : ∀ t, edgeCurve (fun _ : Fin 1 => torusBand 1 1) 0 t =
      fun s => torusPoint (radius t) (2 * Real.pi * s) (2 * Real.pi * s) := fun t => by
    funext s
    rw [edgeCurve_torusBand]
    simp
  have h := gaussLinking_comp_mul_left hpi (2 * Real.pi) (fun u => torusPoint (radius 1) u u)
    (fun u => torusPoint (radius (-1)) u u)
  rw [div_self hpi, gaussLinking_torusPoint_diagonal (radius_pos (-1)).le
    radius_neg_one_lt_radius_one (radius_lt_four 1)] at h
  simp [framingIntegral, e, h]

variable {N : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}

/-- A framed link of `ℝ³` whose underlying set is the image of the vertical band over the
slope-`(p, q)` curve of the torus, `p` and `q` coprime, has one component. -/
theorem numComponents_of_coe_eq_torusCurve {p q : ℤ} (h : IsCoprime p q)
    (hN : (N : Set (EuclideanSpace ℝ (Fin 3))) =
      thickTorusEmbedding '' (torusCurve p q ×ˢ Icc (-1 : ℝ) 1)) : N.numComponentsB = 1 :=
  FramedLink.numComponents_eq (isBandFamily_torusBand h) (hN.trans (bandSet_torusBand p q).symm)

/-- **The longitude band has total self-linking number `0`.**  A framed link of `ℝ³` whose
underlying set is the image of the vertical band over the longitude of the torus has total
self-linking number `0` modulo `4`. -/
theorem selfLinking_of_coe_eq_longitude
    (hN : (N : Set (EuclideanSpace ℝ (Fin 3))) =
      thickTorusEmbedding '' (torusCurve 0 1 ×ˢ Icc (-1 : ℝ) 1)) : N.selfLinking = 0 := by
  have hb := isBandFamily_torusBand (p := 0) (q := 1) isCoprime_one_right
  have hN' := hN.trans (bandSet_torusBand 0 1).symm
  rw [N.selfLinking_eq_framing hb hN',
    N.framing_eq_of_framingIntegral_eq hb hN' framingIntegral_torusBand_longitude]
  rfl

/-- **The meridian band has total self-linking number `0`.**  A framed link of `ℝ³` whose
underlying set is the image of the vertical band over the meridian of the torus has total
self-linking number `0` modulo `4`. -/
theorem selfLinking_of_coe_eq_meridian
    (hN : (N : Set (EuclideanSpace ℝ (Fin 3))) =
      thickTorusEmbedding '' (torusCurve 1 0 ×ˢ Icc (-1 : ℝ) 1)) : N.selfLinking = 0 := by
  have hb := isBandFamily_torusBand (p := 1) (q := 0) isCoprime_one_left
  have hN' := hN.trans (bandSet_torusBand 1 0).symm
  rw [N.selfLinking_eq_framing hb hN',
    N.framing_eq_of_framingIntegral_eq hb hN' framingIntegral_torusBand_meridian]
  rfl

/-- **The twisted longitude band has total self-linking number `1`.**  A framed link of `ℝ³`
whose underlying set is the image of the vertical band over the diagonal of the torus has total
self-linking number `1` modulo `4`. -/
theorem selfLinking_of_coe_eq_diagonal
    (hN : (N : Set (EuclideanSpace ℝ (Fin 3))) =
      thickTorusEmbedding '' (torusCurve 1 1 ×ˢ Icc (-1 : ℝ) 1)) : N.selfLinking = 1 := by
  have hb := isBandFamily_torusBand (p := 1) (q := 1) isCoprime_one_right
  have hN' := hN.trans (bandSet_torusBand 1 1).symm
  rw [N.selfLinking_eq_framing hb hN',
    N.framing_eq_of_framingIntegral_eq hb hN' framingIntegral_torusBand_diagonal]
  rfl

end Skein
