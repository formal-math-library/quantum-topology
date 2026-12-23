/-
Charts of a layer over a disc of a surface, in a cylinder and in a collar.
-/
import Canon.Lemmas.Bordism.CylinderReparam
import Canon.Lemmas.CGP.CylinderChartOrientation
import Canon.Lemmas.FusionFieldTheory.Closed.SeamOrientation
import Canon.Lemmas.Supplements.CollarDrawings.Layer
import Canon.Lemmas.RibbonGraph.HeightMaps

/-!
# Charts over a disc

An oriented disc in a closed surface, with the coordinates of the plane, gives charts of the layer
between two heights in the cylinder over the surface and in the collar of a bordism that ends on the
surface.

## Main definitions

* `Supplements.PlaneDisc F`: an oriented disc in the surface `F`.
* `Supplements.PlaneDisc.cylinderChart`, `Supplements.PlaneDisc.collarChart`: the charts.

## Main results

* `Supplements.PlaneDisc.isLayerChart_cylinderChart`,
  `Supplements.PlaneDisc.isLayerChart_collarChart`.
-/

open BordismB Function Manifold RibbonGraphB Set
open CGP (cylinderPoint planeEuclid)
open scoped ContDiff Manifold Topology

noncomputable section

namespace Supplements

/-- A change of heights with positive derivative preserves the orientation of space. -/
theorem preservesAt_heightMap {h : ℝ → ℝ} {p : ℝ × ℝ × ℝ} (hd : DifferentiableAt ℝ h p.2.2)
    (hpos : 0 < deriv h p.2.2) :
    (Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (heightMap h) p :=
  preservesAt_space_of_det3_pos (by
    rw [fderiv_heightMap hd, fderiv_heightMap hd, fderiv_heightMap hd]
    simpa [det3, heightLin] using hpos)

/-- An oriented disc in a closed surface, parametrised by the plane. -/
structure PlaneDisc (F : ClosedOrientedManifold 2) where
  /-- The parametrisation. -/
  toFun : EuclideanSpace ℝ (Fin 2) → F.carrier
  injective : Injective toFun
  contMDiff : ContMDiff (𝓡 2) (𝓡 2) ∞ toFun
  preserves : (Orientation.euclidean 2).Preserves F.orientation toFun

namespace PlaneDisc

variable {M F : ClosedOrientedManifold 2} (d : PlaneDisc F)

/-- The point of the disc with given coordinates. -/
def coord (q : ℝ × ℝ) : F.carrier := d.toFun (planeEuclid q)

theorem injective_coord : Injective d.coord := d.injective.comp planeEuclid.injective

theorem contMDiff_coord : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ d.coord :=
  d.contMDiff.comp planeEuclid.contDiff.contMDiff

/-- The chart of the cylinder over the surface, with the heights changed by `α`. -/
def cylinderChart (α : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : (BordismB.cylinder F).carrier :=
  cylinderPoint F (α p.2.2) (d.coord (p.1, p.2.1))

/-- The chart of the collar of a bordism that ends on the surface, with the depths given by `h`. -/
def collarChart (W : BordismB M F) (h : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : W.carrier :=
  W.outCollar (halfLineMk (h p.2.2), d.coord (p.1, p.2.1))

theorem contMDiffAt_cylinderPoint {p : ℝ × ℝ × ℝ} (hp : p.2.2 ∈ Ioo (0 : ℝ) 1) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (fun p : ℝ × ℝ × ℝ => cylinderPoint F p.2.2 (d.coord (p.1, p.2.1))) p := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun p : ℝ × ℝ × ℝ => (p.2.2, d.coord (p.1, p.2.1))) p :=
    contDiff_snd.snd.contMDiff.contMDiffAt.prodMk (d.contMDiff_coord.contMDiffAt.comp p
      (contDiff_fst.prodMk contDiff_snd.fst).contMDiff.contMDiffAt)
  exact ((CGP.contMDiffOn_cylinderPoint F).contMDiffAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)).comp p h1

theorem isLayerChart_cylinderChart {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (hpos : ∀ t, 0 < deriv α t)
    (hmaps : MapsTo α (Ioo 0 1) (Ioo 0 1)) : IsLayerChart (BordismB.cylinder F)
      (d.cylinderChart α) where
  contMDiffOn p hp := ((d.contMDiffAt_cylinderPoint (p := heightMap α p) (hmaps hp)).comp p
    (contDiff_heightMap hα).contMDiff.contMDiffAt).contMDiffWithinAt
  injOn p hp q hq e := by
    obtain ⟨e₁, e₂⟩ := CGP.cylinderPoint_inj F (Ioo_subset_Icc_self (hmaps hp))
      (Ioo_subset_Icc_self (hmaps hq)) e
    obtain ⟨e₃, e₄⟩ := Prod.mk.inj (d.injective_coord e₂)
    exact Prod.ext e₃ (Prod.ext e₄ ((strictMono_of_deriv_pos hpos).injective e₁))
  preservesAt p hp := by
    have h := CGP.preservesAt_cylinderPoint_comp F d.contMDiff d.preserves one_pos 0
      (p := heightMap α p) (hmaps hp)
    have hd : DifferentiableAt ℝ α p.2.2 := hα.contDiffAt.differentiableAt (by simp)
    simp only [one_smul, sub_zero] at h
    refine h.comp (preservesAt_heightMap hd (hpos _)) ?_
      (hasFDerivAt_heightMap hd).differentiableAt.mdifferentiableAt
    exact (d.contMDiffAt_cylinderPoint (hmaps hp)).mdifferentiableAt (by simp)

/-- A decreasing function with positive values gives depths in the half line that decrease. -/
theorem _root_.Supplements.preservesAt_neg_halfLineMk {h : ℝ → ℝ} {t : ℝ}
    (hd : DifferentiableAt ℝ h t) (hneg : deriv h t < 0) (hpos : 0 < h t) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (fun s => halfLineMk (h s)) t ∧
      lineOrientation.PreservesAt (-halfLine) (fun s => halfLineMk (h s)) t := by
  have h1 := (hasMFDerivAt_halfLineMk hpos).mdifferentiableAt
  refine ⟨h1.comp t hd.mdifferentiableAt, ?_⟩
  exact Orientation.PreservesAt.comp (g := halfLineMk)
    (Orientation.preservesAt_neg_neg_iff.2 (FusionFieldTheory.preservesAt_halfLineMk hpos))
    (Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg hd.hasDerivAt hneg _) h1
    hd.mdifferentiableAt

theorem isLayerChart_collarChart (W : BordismB M F) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hneg : ∀ t, deriv h t < 0) (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < h t) :
    IsLayerChart W (d.collarChart W h) where
  contMDiffOn p hp := by
    have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 1) ∞
        (fun p : ℝ × ℝ × ℝ => halfLineMk (h p.2.2)) layer p :=
      contMDiffWithinAt_iff_halfLineCoord_comp.2
        (((hh.comp contDiff_snd.snd).contMDiff p).contMDiffWithinAt.congr
          (fun q hq => halfLineCoord_mk_of_nonneg (hpos _ hq).le)
          (halfLineCoord_mk_of_nonneg (hpos _ hp).le))
    exact (W.isLocalDiffeomorph_outCollar.contMDiff _).comp_contMDiffWithinAt p (h1.prodMk
      (d.contMDiff_coord.comp (contDiff_fst.prodMk contDiff_snd.fst).contMDiff p).contMDiffWithinAt)
  injOn p hp q hq e := by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj (W.injective_outCollar e)
    obtain ⟨e₃, e₄⟩ := Prod.mk.inj (d.injective_coord e₂)
    have e₅ := congrArg halfLineCoord e₁
    rw [halfLineCoord_mk_of_nonneg (hpos _ hp).le, halfLineCoord_mk_of_nonneg (hpos _ hq).le] at e₅
    exact Prod.ext e₃ (Prod.ext e₄ ((strictAnti_of_deriv_neg hneg).injective e₅))
  preservesAt p hp := by
    have hd : DifferentiableAt ℝ h p.2.2 := hh.contDiffAt.differentiableAt (by simp)
    obtain ⟨h1, h2⟩ := preservesAt_neg_halfLineMk hd (hneg _) (hpos _ hp)
    have h3 := CGP.preservesAt_spaceToLinePlane one_pos 0 p
    have h4 := (CGP.hasMFDerivAt_spaceToLinePlane 1 0 p).mdifferentiableAt
    simp only [one_smul, sub_zero] at h3 h4
    have hdisc : MDifferentiableAt (𝓡 2) (𝓡 2) d.toFun (planeEuclid (p.1, p.2.1)) :=
      d.contMDiff.mdifferentiableAt (by simp)
    have h5 := Orientation.PreservesAt.prodMap (p := (p.2.2, planeEuclid (p.1, p.2.1))) h2
      (d.preserves _) h1 hdisc
    rw [Orientation.neg_prod] at h5
    have h6 := Orientation.preservesAt_neg_neg_iff.2
      (W.reverses_outCollar (halfLineMk (h p.2.2), d.coord (p.1, p.2.1)))
    rw [Orientation.neg_neg] at h6
    let G : ℝ × ℝ × ℝ → ℝ × EuclideanSpace ℝ (Fin 2) := fun p => (p.2.2, planeEuclid (p.1, p.2.1))
    have h7 := MDifferentiableAt.comp (f := G) p (h1.prodMap hdisc) h4
    exact Orientation.PreservesAt.comp h6 (Orientation.PreservesAt.comp (f := G) h5 h3
      (h1.prodMap hdisc) h4) ((W.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp)) h7

end PlaneDisc

end Supplements

end
