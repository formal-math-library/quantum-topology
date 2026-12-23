/-
The framed points after the marked points of a surface are in standard position.
-/
import Canon.Lemmas.Manifold.HalfSpaceCurve
import Canon.Lemmas.Skein.RelFibred.CollarShadow
import Canon.Lemmas.Skein.RelFibred.Curves
import Canon.Lemmas.Skein.Relative.Rails.StandardEnds
import Canon.Lemmas.MixedLemmas.Skein.EndCharts

/-!
# Framed points after the marked points

The framed points on the middle level of the thickened surface `F × [0, 1]` which lie after the
marked points (`MixedLemmas.Skein.levelEnds`) are in standard position: each is the edge of the
half disc of radius `2` in a half-plane chart of the surface, and these half discs are disjoint.

## Main results

* `MixedLemmas.Skein.isFramedPoints_of_isStandardEnds`: segments in standard position are framed
  points.
* `MixedLemmas.Skein.IsEndCharts.isStandardEnds`: the standard position.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

section Standard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Segments in standard position are framed points. -/
theorem isFramedPoints_of_isStandardEnds (hps : Fibred.IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) : IsFramedPoints I univ ξ := by
  have hsm : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (ξ i) (Icc (-1) 1) := fun i => by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (collarBand s (χ i)) ({0} ×ˢ Icc (-1) 1) :=
      contMDiffOn_collarBand hps (hst.isSmoothChart i) fun r hr => by
        obtain ⟨h0, h1⟩ := hr
        rw [mem_singleton_iff] at h0
        exact ⟨h0.ge, h0 ▸ hst.halfPoint_mem_target i zero_le_one (abs_le.2 h1)⟩
    have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => ((0 : ℝ), t) :=
      (contDiff_const.prodMk contDiff_id).contMDiff
    exact (h1.comp h2.contMDiffOn fun t ht => ⟨rfl, ht⟩).congr fun t ht => hst.apply_eq i t ht
  have hproj : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, p (ξ i t) = (χ i).symm (halfPoint 0 t) := fun i t ht => by
    rw [hst.apply_eq i t ht]
    exact hps.proj_section _
  have hsrc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, p (ξ i t) ∈ (χ i).source := fun i t ht => by
    rw [hproj i t ht]
    exact (χ i).map_target (hst.halfPoint_mem_target i zero_le_one (abs_le.2 ht))
  refine ⟨hsm, fun i t ht => ?_, fun i j t ht t' ht' h => ?_, fun i t ht => Or.inr ⟨mem_univ _, ?_⟩⟩
  · refine Manifold.mfderivWithin_ne_zero_of_comp (π := fun x => (collarCoord p (χ i) x).2) (c := 1)
      ?_ ((hsm i t ht).mdifferentiableWithinAt (by simp)) (uniqueDiffOn_Icc (by norm_num) t ht) ?_
      one_ne_zero
    · exact ((contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := ∞)).contMDiff.contMDiffAt.comp _
        (contMDiffAt_collarCoord hps.contMDiff_proj (hst.isSmoothChart i)
          (hsrc i t ht))).mdifferentiableAt (by simp)
    · refine (hasDerivAt_id t).hasDerivWithinAt.congr_of_mem (fun u hu => ?_) ht
      have hu' : halfPoint ((0 : ℝ), u).1 ((0 : ℝ), u).2 ∈ (χ i).target :=
        hst.halfPoint_mem_target i zero_le_one (abs_le.2 hu)
      rw [Function.comp_apply, hst.apply_eq i u hu,
        collarCoord_collarBand hps.proj_section le_rfl hu']
      rfl
  · have h1 : p (ξ i t) = p (ξ j t') := congrArg p h
    have hij : i = j := by
      by_contra hij
      exact (hst.disjoint hij).ne_of_mem (hsrc i t ht) (hsrc j t' ht') h1
    subst hij
    rw [hproj i t ht, hproj i t' ht'] at h1
    have h2 := (χ i).symm.injOn (hst.halfPoint_mem_target i zero_le_one (abs_le.2 ht))
      (hst.halfPoint_mem_target i zero_le_one (abs_le.2 ht')) h1
    exact ⟨rfl, congrArg (fun z : EuclideanHalfSpace 2 => z.1 1) h2⟩
  · by_contra hb
    have h1 := hps.isInteriorPoint_proj ((I.isInteriorPoint_iff_not_isBoundaryPoint _).2 hb)
    rw [hproj i t ht, ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at h1
    exact h1 ((hst.isBoundaryPoint_symm_halfPoint_iff i zero_le_one (abs_le.2 ht)).2 le_rfl)

end Standard

section Level

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {r k : ℕ} {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F}
  {κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {β : Fin k → Fin r}

/-- The shift `(x, y) ↦ (x, y + c)` of the half-plane along its boundary. -/
def shiftChart (c : ℝ) : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanHalfSpace 2) :=
  stretchChart 1 1 one_pos one_ne_zero (Homeomorph.addRight c).toOpenPartialHomeomorph

/-- The chart of the surface about the centre of the `i`-th framed point after the marked points:
the half disc of radius `2` about that point in the end chart. -/
def levelChart (κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (β : Fin k → Fin r)
    (i : Fin k) : OpenPartialHomeomorph F (EuclideanHalfSpace 2) :=
  ((κ (β i)).trans (shiftChart (Real.exp (i + 1))).symm).trans
    (OpenPartialHomeomorph.ofSet {z : EuclideanHalfSpace 2 | ‖z.1‖ < 2}
      (isOpen_lt (by fun_prop) continuous_const))

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The inverse of the chart about the centre of a framed point after the marked points. -/
theorem levelChart_symm_apply (i : Fin k) (x y : ℝ) :
    (levelChart κ β i).symm (halfPoint x y) =
      (κ (β i)).symm (halfPoint x (y + Real.exp (i + 1))) := by
  show (κ (β i)).symm (shiftChart (Real.exp (i + 1)) (halfPoint x y)) = _
  congr 1
  refine Subtype.ext ?_
  rw [shiftChart, coe_stretchChart_apply, halfPoint_val, halfPoint_val]
  simp

/-- The centres of different framed points after one marked point have distance at least `4`. -/
theorem four_le_exp_sub_exp {i j : ℕ} (h : i < j) :
    4 ≤ Real.exp ((j : ℝ) + 1) - Real.exp ((i : ℝ) + 1) := by
  have h1 : Real.exp ((i : ℝ) + 1 + 1) ≤ Real.exp ((j : ℝ) + 1) :=
    Real.exp_le_exp.2 (by exact_mod_cast (by lia : i + 1 + 1 ≤ j + 1))
  have h2 : Real.exp 1 ≤ Real.exp ((i : ℝ) + 1) := Real.exp_le_exp.2 (by simp)
  have h3 := Real.exp_one_gt_d9
  rw [Real.exp_add _ 1] at h1
  nlinarith

/-- The framed points after the marked points are in standard position. -/
theorem IsEndCharts.isStandardEnds (hκ : IsEndCharts o B κ) (β : Fin k → Fin r) :
    IsStandardEnds (fun x : F => (x, unitInterval.half)) (levelEnds κ β) (levelChart κ β) where
  isSmoothChart i := by
    refine SurfaceDiagram.IsSmoothChart.trans (SurfaceDiagram.IsSmoothChart.trans
      (hκ.isSmoothChart (β i)) ?_ ?_) contMDiffOn_id contMDiffOn_id
    · exact contMDiffOn_stretchChart_symm one_pos one_ne_zero _
        (contDiff_id.add contDiff_const : ContDiff ℝ ∞ fun y => y + -Real.exp (i + 1)).contDiffOn
    · exact contMDiffOn_stretchChart one_pos one_ne_zero _
        (contDiff_id.add contDiff_const).contDiffOn
  ball_subset i z hz := ⟨hz, mem_univ _, by
    rw [hκ.target_eq]
    exact mem_univ _⟩
  disjoint i j hij := disjoint_left.2 <| by
    rintro x ⟨⟨hxi, -⟩, hi⟩ ⟨⟨hxj, -⟩, hj⟩
    have key : ∀ (c : ℝ) (z : EuclideanHalfSpace 2), ‖((shiftChart c).symm z).1‖ < 2 →
        |z.1 1 - c| < 2 := fun c z hz => by
      have h1 : ((shiftChart c).symm z).1 1 = z.1 1 - c := by
        show (1 : ℝ)⁻¹ * (z.1 1 + -c) = z.1 1 - c
        ring
      rw [← h1]
      exact (PiLp.norm_apply_le (p := 2) ((shiftChart c).symm z).1 1).trans_lt hz
    by_cases hβ : β i = β j
    · have h1 : |(κ (β i) x).1 1 - Real.exp (i + 1)| < 2 := key _ _ hi
      have h2 : |(κ (β j) x).1 1 - Real.exp (j + 1)| < 2 := key _ _ hj
      rw [hβ, abs_lt] at h1
      rw [abs_lt] at h2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
      · linarith [four_le_exp_sub_exp h]
      · linarith [four_le_exp_sub_exp h]
    · exact (hκ.disjoint hβ).ne_of_mem hxi hxj rfl
  apply_eq i t ht := by
    show levelEnds κ β i t = ((levelChart κ β i).symm (halfPoint 0 t), unitInterval.half)
    rw [levelChart_symm_apply]
    rfl

end Level

end MixedLemmas.Skein
