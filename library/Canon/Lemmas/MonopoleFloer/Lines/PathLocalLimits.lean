/-
Convergent paths on a slice have local limits on the cylinder.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.LocalLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Paths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.NeckSections

/-!
# Local limits of convergent paths

Lemmas only.  Paths of pairs on a three-manifold that converge up to gauge transformations of the
slice have local limits as pairs on the cylinder.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.tendstoSmoothlyAt_of_tendsToPath`
* `FurtherProofs.MonopoleKnot.SliceDatum.gauge_pathEquiv_slice`
* `FurtherProofs.MonopoleKnot.SliceDatum.hasLocalLimit_of_tendsToPath`
-/

open Filter Manifold MonopoleFloer Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- **Convergent paths** converge as pairs on the cylinder. -/
theorem SliceDatum.tendstoSmoothlyAt_of_tendsToPath (D : SliceDatum)
    {z : ℕ → ℝ → MonopoleFloer.Field D.Slice} (hz : ∀ n, IsSmoothFamily (z n))
    {w : ℝ → MonopoleFloer.Field D.Slice} (hw : IsSmoothFamily w) {a b : ℝ}
    (h : TendsToPath D.frame (Icc a b) z w) {x : ℝ × D.Slice} (hx : x.1 ∈ Ioo a b) :
    D.spinc.pairs.TendstoSmoothlyAt atTop (fun n => D.pathEquiv (0, z n)) (D.pathEquiv (0, w))
      x := by
  have hc := InstantonFloer.isLocalFrameOn_cylinderFrame D.isLocalFrameOn
  refine (tendstoSmoothlyAt_toPath_iff D.isLocalFrameOn D.contMDiff_field D.field_ne_zero).2 ?_
  have h0 : (fun (t : ℝ) (y : D.Slice) => 2 * (0 : ℝ → D.Slice → ℝ) t y) = 0 := by
    simp only [Pi.zero_apply, mul_zero]
    rfl
  simp only [h0]
  obtain ⟨a', ha, ha'⟩ := exists_between hx.1
  obtain ⟨b', hb', hb⟩ := exists_between hx.2
  have hK : IsCompact (Icc a' b' ×ˢ (univ : Set D.Slice)) := isCompact_Icc.prod isCompact_univ
  have hf {w : ℝ → MonopoleFloer.Field D.Slice} (hw : IsSmoothFamily w) :=
    contMDiff_slabField (c := 0) contMDiff_const hw
  refine tendstoNearM_of_isSupClose hc (fun n => hf (hz n)) (hf hw)
    (prod_mem_nhds (Icc_mem_nhds ha' hb') univ_mem) fun k => ?_
  obtain ⟨C, hC⟩ := exists_supSize_le hc hK (L := Icc a b ×ˢ univ) (by
    rw [interior_prod_eq, interior_Icc, interior_univ]
    exact prod_mono (Icc_subset_Ioo ha hb) subset_rfl) k PairSpace
  have hab : a ≤ b := (hx.1.trans hx.2).le
  exact tendsto_zero_of_le_mul ENNReal.coe_ne_top
    (h a (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) _)
    (Eventually.of_forall fun n => hC _ ((hf (hz n)).sub (hf hw)))

/-- **Gauge transformations of the slice** transform the pairs of a path. -/
theorem SliceDatum.gauge_pathEquiv_slice (D : SliceDatum) {g : D.Slice → ℂ}
    (hg : g ∈ gaugeGroup D.Slice) (z : ℝ → MonopoleFloer.Field D.Slice) :
    gauge D.metric.cylinder (fun p => g p.2) (D.pathEquiv (0, z)) =
      D.pathEquiv (0, fun t => gaugeField D.isLocalFrameOn D.field g (z t)) := by
  refine (D.gauge_pathEquiv (g := fun p => g p.2) (hg.1.comp contMDiff_snd) 0 z).trans ?_
  simp only [Pi.zero_apply, deriv_const, mul_zero, Complex.zero_im, sub_zero]
  rfl

/-- **Paths that converge up to gauge transformations of the slice** have local limits. -/
theorem SliceDatum.hasLocalLimit_of_tendsToPath (D : SliceDatum)
    {z : ℕ → ℝ → MonopoleFloer.Field D.Slice} (hz : ∀ n, IsSmoothFamily (z n))
    {g : ℕ → D.Slice → ℂ} (hg : ∀ n, g n ∈ gaugeGroup D.Slice)
    {w : ℝ → MonopoleFloer.Field D.Slice} (hw : IsSmoothFamily w) {a b : ℝ}
    (h : TendsToPath D.frame (Icc a b)
      (fun n t => gaugeField D.isLocalFrameOn D.field (g n) (z n t)) w)
    {x : ℝ × D.Slice} (hx : x.1 ∈ Ioo a b) :
    D.spinc.HasLocalLimit (fun n => D.pathEquiv (0, z n)) x := by
  have he := D.isLocalFrameOn
  have hO : IsOpen (Ioo a b ×ˢ (univ : Set D.Slice)) := isOpen_Ioo.prod isOpen_univ
  set y : ℕ → ℝ → MonopoleFloer.Field D.Slice := fun n t => gaugeField he D.field (g n) (z n t)
  have hy (n) : IsSmoothFamily (y n) := isSmoothFamily_gaugeField he D.contMDiff_field
    D.field_ne_zero (hz n) (G := fun _ => g n) ((hg n).1.comp contMDiff_snd) fun _ => (hg n).2
  have hs {w : ℝ → MonopoleFloer.Field D.Slice} (hw : IsSmoothFamily w) :
      D.spinc.pairs.IsSmooth (D.pathEquiv (0, w)) :=
    (isSmooth_toPath he D.contMDiff_field D.field_ne_zero).2
      (contMDiff_const.prodMk_space (hw.1.prodMk_space hw.2))
  refine ⟨_, id, fun n p => g n p.2, D.pathEquiv (0, w), hO, ⟨hx, trivial⟩, strictMono_id,
    fun n => ⟨((hg n).1.comp contMDiff_snd).contMDiffOn, fun p _ => (hg n).2 p.2⟩,
      fun p _ => (hs hw).isSmoothAt p, ?_⟩
  simp only [id, D.gauge_pathEquiv_slice (hg _)]
  exact (MetricBundle.convergesSmoothly_iff hO (fun n p _ => (hs (hy n)).isSmoothAt p)
    fun p _ => (hs hw).isSmoothAt p).2 fun p hp =>
      D.tendstoSmoothlyAt_of_tendsToPath hy hw h hp.1

end FurtherProofs.MonopoleKnot

end
