/-
The squeeze of the thickened strip onto its middle third and the chart of the box.
-/
import Canon.Lemmas.Skein.BigonRules.Transversal
import Canon.Lemmas.Skein.BigonCollarCoords
import Canon.Lemmas.Skein.BigonBoxCoord

/-!
# The squeeze of the thickened strip onto its middle third

The collar of a germ of a tangle of the strip at the time `1` is, away from the ends of the
arcs, the germ followed by the squeeze `Skein.Bigon.collarPt` of the thickened strip onto its
middle third.  There the map `Skein.Bigon.boxMap` to the box is the diffeomorphism
`Skein.Bigon.boxStd`, so it is injective, and the chart `Skein.Bigon.boxChart φ` of the box is
smooth.

## Main results

* `Skein.Bigon.coords_collarPt`: the squeeze in coordinates.
* `Skein.Bigon.collarClosed_one`, `Skein.Bigon.collarArc_one_of_mem`: the collar at the time
  `1` of a closed component, and of an arc at the parameters of `[1/4, 3/4]`, is the squeeze of
  the component.
* `Skein.Bigon.eq_collarPt_of_boxMap_eq`: a point with the same image in the box as a point of
  the middle third is that point.
* `Skein.Bigon.contDiff_boxChart`: the chart of the box of a smooth chart is smooth.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace Bigon

/-- The squeeze onto the middle third in coordinates. -/
theorem coords_collarPt (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    coords (collarPt q) = squeezeMap 1 (coords q) := by
  have hx : (q.1.1 : ℝ) ∈ Icc (0 : ℝ) 1 := q.1.1.2
  have hmem : squeeze 1 (q.1.1 : ℝ) ∈ Icc (0 : ℝ) 1 :=
    squeeze_mem zero_le_one ⟨by linarith [hx.1], by linarith [hx.2]⟩
  simp only [coords, collarPt, squeezeMap]
  rw [projIcc_of_mem zero_le_one hmem]

/-- The squeeze onto the middle third is injective. -/
theorem collarPt_injective : Function.Injective collarPt := fun p q h =>
  coords_injective (squeezeMap_injective zero_le_one
    (by rw [← coords_collarPt, ← coords_collarPt, h]))

/-- The first coordinate of a point of the middle third. -/
theorem coords_collarPt_fst (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    (coords (collarPt q)).1 = ((coords q).1 + 1) / 3 := by
  rw [coords_collarPt]
  simp only [squeezeMap, squeeze]
  norm_num

/-- The first coordinate of a point of the middle third lies in `[1/3, 2/3]`. -/
theorem coords_collarPt_fst_mem (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    (coords (collarPt q)).1 ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
  have hx := coords_fst_mem q
  rw [coords_collarPt_fst]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The collar at the time `1` of a closed component is the squeeze of the component onto the
middle third. -/
theorem collarClosed_one (c : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (p : ℝ × ℝ) :
    collarClosed 1 c p = collarPt (c p) := by
  apply coords_injective
  rw [coords_collarClosed, coords_collarPt]
  norm_num [Real.smoothTransition.one]

/-- The collar at the time `1` of an arc is, at the parameters of `[1/4, 3/4]`, the squeeze of
the arc, with its parameter changed, onto the middle third. -/
theorem collarArc_one_of_mem (δ : ℝ) (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) {t : ℝ}
    (ht : t ∈ Icc (1 / 4 : ℝ) (3 / 4)) (s : ℝ) :
    collarArc δ 1 a (t, s) = collarPt (a (collarParam δ 1 t, s)) := by
  apply coords_injective
  rw [coords_collarArc δ 1 a ⟨by linarith [ht.1], by linarith [ht.2]⟩ s, coords_collarPt]
  have h1 : collarShift t = 0 := collarShift_of_ge ht.1
  have h2 : collarShift (1 - t) = 0 := collarShift_of_ge (by linarith [ht.2])
  have h3 : Real.smoothTransition (2 * 1 - 1) = 1 := by norm_num [Real.smoothTransition.one]
  rw [h3]
  simp [collarPre, collarSlide, h1, h2]

/-- The cut-off of the map to the box vanishes on the middle third. -/
theorem boxCut_collarPt (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    boxCut ((collarPt q).1.1 : ℝ) = 0 := by
  have h : ((collarPt q).1.1 : ℝ) ∈ Icc (1 / 3 : ℝ) (2 / 3) := coords_collarPt_fst_mem q
  exact boxCut_of_mem ⟨by linarith [h.1], by linarith [h.2]⟩

/-- On the middle third the map to the box is the diffeomorphism `boxStd`. -/
theorem boxStd_collarPt (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    boxStd (collarPt q) = boxMap (collarPt q) := by
  simp [boxMap, boxStd, boxCut_collarPt]

/-- A point of the thickened strip with the same image in the box as a point of the middle
third is that point. -/
theorem eq_collarPt_of_boxMap_eq {p q : (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (h : boxMap p = boxMap (collarPt q)) : p = collarPt q := by
  rw [boxMap_eq_boxPoint, boxMap_eq_boxPoint] at h
  obtain ⟨h1, -, h3⟩ := boxPoint_eq_imp h
  refine thickCoord_injective (h3 ?_)
  have h4 : boxCut (thickCoord p).1 = 0 := by
    rw [h1]; exact boxCut_collarPt q
  rw [h4]
  exact zero_ne_one

/-- The chart of the box in coordinates. -/
theorem boxChart_eq (φ : EuclideanSpace ℝ (Fin 3) → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (p : ℝ × ℝ × ℝ) :
    boxChart φ p = boxStdPoint (squeezeMap 1 (coords (φ !₂[p.1, p.2.1, p.2.2]))) := by
  rw [boxChart, ← boxStd_collarPt, ← coords_collarPt]
  rfl

/-- The chart of the box given by a smooth chart of the thickened strip is smooth. -/
theorem contDiff_boxChart {φ : EuclideanSpace ℝ (Fin 3) → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ φ) :
    ContDiff ℝ ∞ (boxChart φ) := by
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => coords (φ p) :=
    contDiffOn_univ.1 (contDiffOn_coords_comp hφ.contMDiffOn)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
      (!₂[p.1, p.2.1, p.2.2] : EuclideanSpace ℝ (Fin 3)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_fst.comp contDiff_snd
    · exact contDiff_snd.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => coords (φ !₂[p.1, p.2.1, p.2.2]) := h1.comp h2
  have h4 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => boxStdPoint (squeezeMap 1 q) :=
    (contDiff_boxSigmoid.comp (contDiff_fst.comp contDiff_snd)).prodMk
      ((contDiff_boxTanh.comp (contDiff_snd.comp contDiff_snd)).neg.prodMk
        ((contDiff_fst.add contDiff_const).div_const _))
  have h5 : boxChart φ = fun p : ℝ × ℝ × ℝ =>
      boxStdPoint (squeezeMap 1 (coords (φ !₂[p.1, p.2.1, p.2.2]))) := funext (boxChart_eq φ)
  rw [h5]
  exact h4.comp h3

end Bigon

end Skein
