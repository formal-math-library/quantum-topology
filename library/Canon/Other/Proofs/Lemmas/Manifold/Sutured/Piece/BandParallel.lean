import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Small
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.BandAngle
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# The rim in a band about a filled suture

Where a sheet climbs in a band about a filled suture as a function of the suture function, its
rim there consists of levels, each an annulus away from the suture: so it is parallel to it.

## Main results

* `Canon.Sutured.Piece.IsSheet.isParallelToFilled_of_mem_band`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N}

/-- A level off the suture in its band cobounds an annulus with it. -/
private theorem exists_levelAnnulus {x : N} (hx : x ∈ P.filled) {w : ℝ} (hw1 : w ≤ 1) {d : ℝ}
    (hd0 : d ≠ 0) (hdw : |d| ≤ w) :
    ∃ g : Circle × ℝ → N, ContinuousOn g (univ ×ˢ Icc 0 1) ∧ InjOn g (univ ×ˢ Icc 0 1) ∧
      MapsTo g (univ ×ˢ Icc 0 1) (connectedComponentIn {y ∈ P.edge | |P.sign y| ≤ w} x) ∧
      g '' (univ ×ˢ {0}) =
        {y ∈ connectedComponentIn {y ∈ P.edge | |P.sign y| ≤ w} x | P.sign y = d} ∧
      (∀ z, g (z, 1) ∈ P.filled) ∧
      ∀ z, ∀ s ∈ Icc (0 : ℝ) 1, P.sign (g (z, s)) = d * (1 - s) := by
  rcases hd0.lt_or_gt with hd | hd
  · have hset : {y ∈ P.neg.edge | |P.neg.sign y| ≤ w} = {y ∈ P.edge | |P.sign y| ≤ w} :=
      Set.ext fun y => and_congr_right fun _ => by
        rw [show P.neg.sign y = -P.sign y from rfl, abs_neg]
    obtain ⟨g, h1, h2, h3, h4, h5, h6⟩ := exists_annulus_bandComponent (P := P.neg) hx hw1
      (d := -d) (neg_pos.2 hd) (by rwa [← abs_of_neg hd])
    rw [hset] at h3 h4
    refine ⟨g, h1, h2, h3, h4.trans ?_, h5, fun z s hs => ?_⟩
    · exact Set.ext fun y => and_congr_right fun _ => neg_inj (a := P.sign y) (b := d)
    · linarith [show -P.sign (g (z, s)) = -d * (1 - s) from h6 z s hs]
  · exact exists_annulus_bandComponent hx hw1 hd (by rwa [abs_of_pos hd] at hdw)

/-- The rim in a band in which the sheet climbs is parallel to filled sutures. -/
theorem IsSheet.isParallelToFilled_of_mem_band {φ : N → ℂ} (hφ : P.IsSheet φ) {x : N}
    (hx : x ∈ P.filled) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {θ : ℝ → ℝ}
    (hmono : MonotoneOn θ (Icc (-δ) δ)) (hcont : ContinuousOn θ (Icc (-δ) δ))
    (hl : Circle.exp (θ (-δ)) ≠ 1) (hr : Circle.exp (θ δ) ≠ 1)
    (heq : ∀ y ∈ connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ δ} x,
      φ y = Circle.exp (θ (P.sign y)))
    {y : N} (hy : y ∈ P.rim φ)
    (hyB : y ∈ connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ δ} x) :
    P.IsParallelToFilled φ y := by
  set K := connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ δ} x
  set d := P.sign y with hd
  have hKB : ∀ z ∈ K, z ∈ P.edge ∧ |P.sign z| ≤ δ := fun z hz =>
    (connectedComponentIn_subset {z ∈ P.edge | |P.sign z| ≤ δ} x hz :)
  have hone : Circle.exp (θ d) = 1 :=
    Subtype.ext (by rw [hd, ← heq y hyB, hy.2, Circle.coe_one])
  have hdlt : |d| < δ := by
    refine (hKB y hyB).2.lt_of_ne fun h => ?_
    rcases (abs_eq hδ.le).1 h with h | h
    exacts [hr (h ▸ hone), hl (h ▸ hone)]
  have hxs : P.sign x = 0 := (P.filled_subset hx).2
  have hxK : x ∈ K := mem_connectedComponentIn
    ⟨(P.filled_subset hx).1, by rw [hxs, abs_zero]; exact hδ.le⟩
  have hd0 : d ≠ 0 := fun h0 => hφ.ne_one_of_filled x hx (by
    rw [heq x hxK, hxs, ← h0, hone, Circle.coe_one])
  obtain ⟨g, hg, hgi, hgm, hg0, hg1, hgs⟩ :=
    exists_levelAnnulus hx hδ1 hd0 hdlt.le
  set L := {z ∈ K | P.sign z = d}
  have hLrim : L ⊆ P.rim φ := fun z hz =>
    ⟨(hKB z hz.1).1, by rw [heq z hz.1, hz.2, hone, Circle.coe_one]⟩
  -- the level is open in the rim
  obtain ⟨hsm, hderiv⟩ := hφ.exists_bandAngle (P.filled_subset hx) hδ hδ1 hmono hcont heq
  have hdI : d ∈ Ioo (-δ) δ := abs_lt.1 hdlt
  have hI := Ioo_mem_nhds hdI.1 hdI.2
  have hnear : ∀ᶠ s in 𝓝 d, |s| < δ ∧ (Circle.exp (θ s) = 1 → s = d) := by
    have hθc : ContinuousAt θ d := hsm.continuousOn.continuousAt hI
    have h1 : ∀ᶠ s in 𝓝 d, s ≠ d → θ s ≠ θ d := eventually_nhdsWithin_iff.1
      ((((hsm.differentiableOn (by simp)).differentiableAt hI).hasDerivAt).eventually_ne
        (hderiv d hdI hone).ne')
    filter_upwards [hI, h1, (hθc.sub continuousAt_const).abs.eventually
      (gt_mem_nhds (show |θ d - θ d| < π by simpa using Real.pi_pos))] with s hs hne hlt
    refine ⟨abs_lt.2 hs, fun he => by_contra fun hsd => hne hsd ?_⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (he.trans hone.symm)
    obtain ⟨h2, h3⟩ : -π < θ s - θ d ∧ θ s - θ d < π := abs_lt.1 hlt
    rcases lt_trichotomy m 0 with hm0 | rfl | hm0
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      nlinarith [Real.pi_pos]
    · simpa using hm
    · have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      nlinarith [Real.pi_pos]
  obtain ⟨O, hO, hOK⟩ := isOpen_induced_iff.1 (isOpen_band_diff_ends (P := P) x δ)
  obtain ⟨I, hIn, hIo, hdI'⟩ := _root_.mem_nhds_iff.1 hnear
  set O' := O ∩ P.sign ⁻¹' I
  have hLO : L ⊆ O' := fun z hz => ⟨(Set.ext_iff.1 hOK ⟨z, (hKB z hz.1).1⟩).2
    ⟨hz.1, show |P.sign z| < δ from hz.2.symm ▸ hdlt⟩, show P.sign z ∈ I from hz.2.symm ▸ hdI'⟩
  have hO'L : O' ∩ P.rim φ ⊆ L := fun z ⟨⟨hzO, hzI⟩, hz⟩ => by
    have hzK : z ∈ K := ((Set.ext_iff.1 hOK ⟨z, hz.1⟩).1 hzO).1
    exact ⟨hzK, (hIn hzI).2 (Subtype.ext (by rw [← heq z hzK, hz.2, Circle.coe_one]))⟩
  have hLc : IsClosed L := hg0 ▸ ((isCompact_univ.prod isCompact_singleton).image_of_continuousOn
    (hg.mono (prod_mono_right (by simp)))).isClosed
  have hcomp : connectedComponentIn (P.rim φ) y = L := by
    refine Subset.antisymm ?_ ?_
    · refine fun z hz => by_contra fun hzL => ?_
      obtain ⟨w, hw, hwO, hwL⟩ := isPreconnected_connectedComponentIn O' Lᶜ
        (hO.inter (hIo.preimage P.continuous_sign)) hLc.isOpen_compl
        (fun u _ => (em (u ∈ L)).imp (fun h => hLO h) id)
        ⟨y, mem_connectedComponentIn hy, hLO ⟨hyB, rfl⟩⟩ ⟨z, hz, hzL⟩
      exact hwL (hO'L ⟨hwO, connectedComponentIn_subset _ _ hw⟩)
    · refine IsPreconnected.subset_connectedComponentIn ?_ ⟨hyB, rfl⟩ hLrim
      rw [← hg0]
      exact (isPreconnected_univ.prod isPreconnected_singleton).image _
        (hg.mono (prod_mono_right (by simp)))
  refine ⟨hy, g, hg, hgi, fun p hp => (hKB _ (hgm hp)).1, hg0.trans hcomp.symm, hg1,
    fun z s hs => ?_⟩
  rw [hgs z s (Ico_subset_Icc_self hs)]
  exact mul_ne_zero hd0 (by linarith [hs.2])

end Canon.Sutured.Piece

end
