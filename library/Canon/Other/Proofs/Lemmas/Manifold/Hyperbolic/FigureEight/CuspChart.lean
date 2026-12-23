import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.BentCusp
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.CuspSlices
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.Regular
import Canon.Other.Proofs.Lemmas.Topology.LocallyInjective

/-!
# The slices of equal depth high in the cusp

Above height two the depth falls strictly along vertical lines, so for small depth the points of
one depth form a graph over the plane, and depth and horizontal coordinate are coordinates there.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.strictAnti_depth`
* `Canon.UpperHalfSpace3.FigureEight.slicePoint`
-/

noncomputable section

open Set Filter Topology
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3.FigureEight

open EisensteinInt
open scoped QuadraticAlgebra

/-- Above height two the depth falls strictly with the height. -/
theorem strictAnti_depth {p q : UpperHalfSpace3} (hp : 2 < p.height) (hpq : p.height < q.height)
    (hb : p.base = q.base) : depth q < depth p := by
  let col : ℝ → UpperHalfSpace3 := fun h => ⟨p.base, max h 2, lt_max_of_lt_right two_pos⟩
  have hcol : ∀ {h : ℝ}, 2 < h → (col h).height = h := fun h => max_eq_left h.le
  have hcont : Continuous (depth ∘ col) :=
    continuous_depth.comp (continuous_mk continuous_const (by fun_prop) _)
  -- no two points of one vertical line have one depth
  have hinj : InjOn (depth ∘ col) (Ioi 2) := by
    refine injOn_of_locallyInjOn_real hcont.continuousOn fun c hc => ?_
    obtain ⟨U, hU, hslice⟩ := Parameters.exists_nhds_slice (x := col c) (by rwa [hcol hc])
    refine ⟨col ⁻¹' U, (continuous_mk continuous_const (by fun_prop) _ :
      Continuous col).continuousAt hU, fun x hx y hy hxy => ?_⟩
    have h := congrArg UpperHalfSpace3.height (hslice _ Parameters.isPositive_regular _ hx.2 _ hy.2
      hxy (by simp [Parameters.developing_regular, col]))
    rwa [hcol hx.1, hcol hy.1] at h
  -- the depth tends to zero
  have hlo := depth_pos p
  set b := max (q.height + 1) (1 / depth p + 3) with hbdef
  have hb1 : q.height + 1 ≤ b := le_max_left _ _
  have hbtop : depth (col b) < depth p := by
    have hb2 : 1 / depth p + 3 ≤ b := le_max_right _ _
    have hb0 : 2 < b := by linarith [div_pos one_pos hlo]
    obtain ⟨-, -, -, -, -, -, -, -, hle, -⟩ := exists_heavyCorner (p := col b) (by rwa [hcol hb0])
    rw [hcol hb0] at hle
    refine hle.trans_lt ?_
    rw [div_lt_iff₀ (by linarith)]
    have : 1 / depth p * depth p = 1 := div_mul_cancel₀ _ hlo.ne'
    nlinarith
  have hp' : col p.height = p := by ext1 <;> simp [col, hp.le]
  have hq' : col q.height = q := by ext1 <;> simp [col, hb, (hp.trans hpq).le]
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (a := p.height) (b := b) (by linarith)
    hcont.continuousOn (hinj.mono fun x hx => hp.trans_le hx.1) with h | h
  · have := h ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : p.height < b)
    simp only [Function.comp_apply, hp'] at this
    linarith
  · have := h ⟨le_rfl, by linarith⟩ ⟨hpq.le, by linarith⟩ hpq
    simpa only [Function.comp_apply, hp', hq'] using this

/-- The depth below which the slices are graphs over the plane. -/
def sliceBound : ℝ := 1 / 50

/-- A point above height two of depth below the bound is above height three. -/
theorem three_lt_height {p : UpperHalfSpace3} (hp : 2 < p.height) (hd : depth p < sliceBound) :
    3 < p.height := by
  by_contra hle
  have h := le_depth hp
  have : 1 / 50 < 1 / (4 * (p.height ^ 2 + 1)) :=
    one_div_lt_one_div_of_lt (by positivity) (by nlinarith [p.height_pos])
  rw [sliceBound] at hd
  linarith

/-- Every vertical line has a point of each small depth. -/
theorem exists_slicePoint {e : ℝ} (he : e ∈ Ioo 0 sliceBound) (z : ℂ) :
    ∃ p : UpperHalfSpace3, 3 < p.height ∧ p.base = z ∧ depth p = e := by
  let col : ℝ → UpperHalfSpace3 := fun h => ⟨z, max h 2, lt_max_of_lt_right two_pos⟩
  have hcont : Continuous (depth ∘ col) :=
    continuous_depth.comp (continuous_mk continuous_const (by fun_prop) _)
  set b := max 4 (1 / e + 3)
  have h3 : 1 / 50 < depth (col 3) := by
    have hh : (col 3).height = 3 := max_eq_left (by norm_num)
    have := le_depth (p := col 3) (by rw [hh]; norm_num)
    rw [hh] at this
    norm_num at this ⊢
    linarith
  have hbtop : depth (col b) < e := by
    have hb2 : 1 / e + 3 ≤ b := le_max_right _ _
    have hb4 : 4 ≤ b := le_max_left _ _
    have hh : (col b).height = b := max_eq_left (by linarith)
    obtain ⟨-, -, -, -, -, -, -, -, hle, -⟩ :=
      exists_heavyCorner (p := col b) (by rw [hh]; linarith)
    rw [hh] at hle
    refine hle.trans_lt ?_
    rw [div_lt_iff₀ (by linarith)]
    have : 1 / e * e = 1 := div_mul_cancel₀ _ he.1.ne'
    nlinarith [he.1]
  obtain ⟨h, hh, hde⟩ := intermediate_value_Icc' (a := 3) (b := b)
    (le_trans (by norm_num) (le_max_left _ _)) hcont.continuousOn
    ⟨hbtop.le, (he.2.trans (by rw [sliceBound]; exact h3)).le⟩
  refine ⟨col h, ?_, rfl, hde⟩
  have h2 : (col h).height = h := max_eq_left (by linarith [hh.1])
  exact three_lt_height (by rw [h2]; linarith [hh.1]) (hde.trans_lt he.2)

/-- The point above height three of a given small depth over a point of the plane; an arbitrary
point for other depths. -/
def slicePoint (e : ℝ) (z : ℂ) : UpperHalfSpace3 :=
  open scoped Classical in
  if h : e ∈ Ioo 0 sliceBound then (exists_slicePoint h z).choose else ⟨z, 4, four_pos⟩

/-- The height, horizontal coordinate and depth of a slice point. -/
theorem slicePoint_spec {e : ℝ} (he : e ∈ Ioo 0 sliceBound) (z : ℂ) :
    3 < (slicePoint e z).height ∧ (slicePoint e z).base = z ∧ depth (slicePoint e z) = e := by
  rw [slicePoint, dif_pos he]
  exact (exists_slicePoint he z).choose_spec

/-- A high point of small depth is the slice point of its coordinates. -/
theorem slicePoint_eq {p : UpperHalfSpace3} (hp : 2 < p.height) (hd : depth p < sliceBound) :
    slicePoint (depth p) p.base = p := by
  obtain ⟨h1, h2, h3⟩ := slicePoint_spec ⟨depth_pos p, hd⟩ p.base
  refine UpperHalfSpace3.ext h2 (le_antisymm ?_ ?_) <;> refine not_lt.1 fun h => ?_
  · exact (strictAnti_depth hp h h2.symm).ne h3
  · exact (strictAnti_depth (by linarith) h h2).ne h3.symm

/-- The slice points depend continuously on depth and horizontal coordinate. -/
theorem continuousOn_slicePoint :
    ContinuousOn (fun x : ℝ × ℂ => slicePoint x.1 x.2) (Ioo 0 sliceBound ×ˢ univ) := by
  have hopen : IsOpen (Ioo 0 sliceBound ×ˢ (univ : Set ℂ)) := isOpen_Ioo.prod isOpen_univ
  rintro ⟨e, z⟩ ⟨he, -⟩
  replace he : e ∈ Ioo 0 sliceBound := he
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨h1, h2, h3⟩ := slicePoint_spec he z
  set h := (slicePoint e z).height
  have hb : ContinuousAt (fun x : ℝ × ℂ => (slicePoint x.1 x.2).base) (e, z) :=
    continuousAt_snd.congr (Filter.eventually_of_mem (hopen.mem_nhds ⟨he, trivial⟩)
      fun x hx => (slicePoint_spec hx.1 x.2).2.1.symm)
  have hh : ContinuousAt (fun x : ℝ × ℂ => (slicePoint x.1 x.2).height) (e, z) := by
    rw [Metric.continuousAt_iff']
    intro η hη
    set d := min (η / 2) ((h - 2) / 2) with hd
    have hd0 : 0 < d := lt_min (half_pos hη) (by linarith)
    have hd2 : d ≤ (h - 2) / 2 := min_le_right _ _
    let col : ℝ → ℂ → UpperHalfSpace3 := fun s w => ⟨w, max s 2, lt_max_of_lt_right two_pos⟩
    have hcol : ∀ s w, 2 < s → (col s w).height = s := fun s w hs => max_eq_left hs.le
    have hc : ∀ s, Continuous fun x : ℝ × ℂ => depth (col s x.2) - x.1 := fun s =>
      (continuous_depth.comp (continuous_mk continuous_snd continuous_const _)).sub continuous_fst
    have hlo : depth (col (h + d) z) < e := (strictAnti_depth (p := slicePoint e z)
      (by linarith) (by rw [hcol _ _ (by linarith)]; linarith) h2).trans_eq h3
    have hhi : e < depth (col (h - d) z) := (strictAnti_depth (p := col (h - d) z)
      (by rw [hcol _ _ (by linarith)]; linarith)
        (by rw [hcol _ _ (by linarith)]; linarith) h2.symm).trans_eq' h3
    filter_upwards [hopen.mem_nhds ⟨he, trivial⟩,
      (hc (h + d)).continuousAt.eventually_lt_const
        (show depth (col (h + d) z) - e < 0 by linarith),
      (hc (h - d)).continuousAt.eventually_const_lt
        (show 0 < depth (col (h - d) z) - e by linarith)]
      with x hx hx1 hx2
    obtain ⟨g1, g2, g3⟩ := slicePoint_spec hx.1 x.2
    rw [Real.dist_eq, abs_lt]
    have hη2 : d ≤ η / 2 := min_le_left _ _
    constructor <;> by_contra hcon
    · have := strictAnti_depth (p := slicePoint x.1 x.2) (q := col (h - d) x.2) (by linarith)
        (by rw [hcol _ _ (by linarith)]; linarith) g2
      linarith
    · have := strictAnti_depth (p := col (h + d) x.2) (q := slicePoint x.1 x.2)
        (by rw [hcol _ _ (by linarith)]; linarith) (by rw [hcol _ _ (by linarith)]; linarith)
        g2.symm
      linarith
  refine (LatticeCusp.shear (0 : ℂ)).isInducing.continuousAt_iff.2 ?_
  refine hb.prodMk (IsInducing.subtypeVal.continuousAt_iff.2 ?_)
  simpa [Function.comp_def, LatticeCusp.shear] using hh

/-- Cusp shifts move slice points to slice points. -/
theorem slicePoint_add {e : ℝ} (he : e ∈ Ioo 0 sliceBound) (z : ℂ) (n j : ℤ) :
    slicePoint e (z + (n * 1 + j * toComplex longitude)) =
      translationMatrix (n * 1 + j * toComplex longitude) • slicePoint e z := by
  obtain ⟨h1, h2, h3⟩ := slicePoint_spec he z
  rw [← toGroup_cuspShift_smul]
  have hd : depth (toGroup (cuspShift n j) • slicePoint e z) = e := by rw [depth_smul, h3]
  have := slicePoint_eq (p := toGroup (cuspShift n j) • slicePoint e z)
    (by rw [toGroup_cuspShift_smul, translationMatrix_smul_height]; linarith)
      (by rw [hd]; exact he.2)
  rwa [hd, toGroup_cuspShift_smul, translationMatrix_smul_base, h2, ← toGroup_cuspShift_smul]
    at this

end Canon.UpperHalfSpace3.FigureEight

end
