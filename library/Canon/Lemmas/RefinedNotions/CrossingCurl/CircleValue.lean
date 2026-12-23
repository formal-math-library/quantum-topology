/-
The value of a small circle beside a tangle in a thickened surface.
-/
import Canon.Lemmas.RefinedNotions.CrossingCurl.CurlValues
import Canon.Lemmas.RefinedNotions.CrossingCurl.LoopCircle

/-!
# The value of a small circle beside a tangle

In the skein of the crossing and curl relations a null-homotopic circle beside a tangle with a
point counts `(v⁻¹ - v) / z`. The two curls on a strand of the tangle differ by the crossing
relation from the strand with a small circle, and the circle may be moved anywhere.

## Main results

* `RefinedNotions.CrossingCurl.smul_mk_circle`: **the value of a small circle**, over every connected
  surface, over every ring and beside every tangle with a point.
-/

noncomputable section

namespace RefinedNotions.CrossingCurl

open BareCurves Function Homfly Set Skein.Curl
open Skein (standardBall)
open scoped Topology

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R) {F Qin Qout : Set ℂ} {L : FramedCurves}
  {J ψ φ : R3 → R3}

/-- A tangle with a framed point has a point over the interior of the surface. -/
theorem exists_mem_thickening (hL : IsSurfaceTangle F Qin Qout L) (h : L.points ≠ ∅) :
    ∃ p ∈ curveSet L, p ∈ thickening F := by
  obtain ⟨q, hq | hq⟩ := nonempty_iff_ne_empty.2 h <;> obtain ⟨i, -⟩ := mem_iUnion.1 hq
  · exact ⟨_, arc_mem_curveSet L i ⟨by norm_num, by norm_num⟩,
      hL.2.2.2.2.2.1 i (1 / 2) ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨_, circle_mem_curveSet L i 0, hL.2.2.2.2.2.2.1 i 0⟩

/-- The thickening of a connected surface is connected. -/
theorem isPreconnected_thickening (hF : IsPreconnected (interior F)) :
    IsPreconnected (thickening F) := by
  have h : thickening F = (fun q : ℂ × ℝ => (!₂[q.1.re, q.1.im, q.2] : R3)) ''
      (interior F ×ˢ univ) := by
    ext p
    constructor
    · exact fun hp => ⟨(shadow p, p 2), ⟨hp, mem_univ _⟩, by ext k; fin_cases k <;> simp [shadow]⟩
    · rintro ⟨q, hq, rfl⟩
      simpa [thickening, shadow] using hq.1
  rw [h]
  exact (hF.prod isPreconnected_univ).image _ (by fun_prop)

/-- A strip in a cube does not move a closed curve outside the cube. -/
theorem layStrip_addCurve {S : ℝ × ℝ → R3} (hJ : SkeinStructure.BandBridge.IsCubeChart J ψ)
    (hS : ∀ t s, 2 ≤ |t| → S (t, s) = !₂[t, s / 4, 0]) (L : FramedCurves) {c ν : ℝ → R3}
    (hc : ∀ t, c t ∉ ψ '' standardBall) :
    layStrip J ψ S (addCurve L c ν) = addCurve (layStrip J ψ S L) c ν := by
  have h := fun t => pushPoints_cubeMove_of_notMem hJ (g := stripMap S) (stripMap_of_le hS)
    (q := (c t, 0, ν t)) (hc t)
  refine congrArg (fun C => (⟨L.1, L.2.1 + 1, (layStrip J ψ S L).2.2.1, C⟩ : FramedCurves))
    (funext (Fin.cases (Prod.ext (funext fun t => congrArg Prod.fst (h t))
      (funext fun t => congrArg (fun q => q.2.2) (h t))) fun j => rfl))

/-- **The value of a small circle**: in the skein of the crossing and curl relations a
null-homotopic circle beside a tangle with a point counts `(v⁻¹ - v) / z`. -/
theorem smul_mk_circle (hF : IsPreconnected (interior F))
    (hQ : Disjoint (Qin ∪ Qout) (interior F)) {T T' : {L // IsSurfaceTangle F Qin Qout L}}
    (hφ : IsChartIn (thickening F) φ) (h0 : ShowsPicture φ ∅ T)
    (h1 : ShowsPicture φ trivialCircle T') (h : AgreeOff φ T T') (hT : T.1.points ≠ ∅) :
    z • CrossingCurlSkein.mk x v z T' = ((↑v⁻¹ : R) - v) • CrossingCurlSkein.mk x v z T := by
  obtain ⟨_, ⟨q, hq, rfl⟩, hqF⟩ := exists_mem_thickening T.2 hT
  have hempty : ∀ {M : FramedCurves}, ShowsPicture φ ∅ M → ∀ q ∈ M.points,
      q.1 ∉ φ '' standardBall := fun {M} hM q hq hb => by
    have h2 : q ∈ M.points ∩ Prod.fst ⁻¹' (φ '' standardBall) := ⟨hq, hb⟩
    rw [show M.points ∩ _ = _ from hM] at h2
    simp at h2
  obtain ⟨K, hK⟩ := SkeinStructure.BandBridge.exists_isCubeChart hφ.1
  obtain ⟨ψ, hψ, -, hs⟩ := exists_axisChart T.2 hQ (mem_image_of_mem _ hq) hqF
    (hK.isClosed_cube.isOpen_compl.mem_nhds (hempty h0 q hq))
  obtain ⟨J, hJ⟩ := SkeinStructure.BandBridge.exists_isCubeChart hψ.1
  have hd : Disjoint (φ '' standardBall) (ψ '' standardBall) :=
    disjoint_left.2 fun p hp hp' => (hψ.2 hp').2 hp
  have hA : IsAxisCube F Qin Qout T J ψ := ⟨T.2, hQ, ⟨hψ.1, hψ.2.trans inter_subset_left⟩, hJ, hs⟩
  have hb := isStripOn_bump_squareLoop_last.mono (zero_le_one (α := ℝ))
  have hM := hA.isSurfaceTangle_layStrip hb
  -- the circle beside the bump
  have hM0 : ShowsPicture φ ∅ (layStrip J ψ bump T) := by
    rw [ShowsPicture, empty_inter, image_empty, ← disjoint_iff_inter_eq_empty, disjoint_left]
    exact fun q hq hqφ => hempty h0 q ((hA.agreeOff_layStrip hb).symm.subset
      ⟨hq, disjoint_left.1 hd hqφ⟩).1 hqφ
  have hφM := isBallBeside_of_showsPicture hφ hM0
  have hne : (curveSet (layStrip J ψ bump T)).Nonempty :=
    ⟨_, mem_image_of_mem _ (pushPoints_mem_points (hA.showsPicture_layStrip hb)
      ⟨0, by norm_num, 1, 1, 0, one_pos, one_pos, rfl⟩ (hb.mem 0 (by norm_num) 0 (by simp)))⟩
  have e1 := mk_addRing_eq hM (hne.mono subset_union_left)
    (isPreconnected_sdiff_curveSet hM hQ (isPreconnected_thickening hF)) hφM (det_fderiv_pos hφ 0)
    hA.isBallBeside_loopBall (hA.det_fderiv_comp_loopBall_pos 0) (hφM.isSurfaceTangle hM)
    (hA.isBallBeside_loopBall.isSurfaceTangle hM)
  -- the circle beside the strand
  have hφT := isBallBeside_of_showsPicture hφ h0
  have hc : ∀ t, (φ ∘ ring) t ∉ ψ '' standardBall := fun t => disjoint_left.1 hd
    (mem_image_of_mem _ (closedBall_subset_standardBall (ring_mem t)))
  have hA' : IsAxisCube F Qin Qout (addRing T φ) J ψ := by
    refine ⟨hφT.isSurfaceTangle T.2, hQ, hA.isChartIn, hJ, ?_⟩
    rw [ShowsPicture, addRing, points_addCurve, union_inter_distrib_right, hs]
    refine union_eq_left.2 ?_
    rintro _ ⟨⟨t, -, a, e, b, -, -, rfl⟩, hq⟩
    exact absurd hq (hc t)
  have e2 := hA'.mk_layStrip_eq (stripIsotopic_bump Fin.elim0) (hA'.isSurfaceTangle_layStrip hb)
    (by rw [layStrip_flat]; exact hA'.isSurfaceTangle)
  simp only [layStrip_flat] at e2
  have e3 : layStrip J ψ bump (addRing T φ) = addRing (layStrip J ψ bump T) φ :=
    layStrip_addCurve hJ hb.flat T hc
  simp only [e3] at e2
  have e4 := (mk_eq_mk_addRing hφ h0 h1 h).trans (e2.symm.trans (e1.trans
    ((hA.mk_layLoop_last (hA.isSurfaceTangle_layLoop hb) _).symm.trans
      (hA.mk_layLoop_first (hA.isSurfaceTangle_layLoop
        (isStripOn_bump_squareLoop_first.mono zero_le_one)) _).symm)))
  rw [CrossingCurlSkein.mk, e4]
  exact hA.smul_mk_layLoop x v z

end RefinedNotions.CrossingCurl
