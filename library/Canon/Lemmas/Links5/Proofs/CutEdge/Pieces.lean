/-
Where the short edges and the new leaves go when an edge is cut.
-/
import Canon.Lemmas.Links5.Proofs.CutEdge.CutPair
import Canon.Lemmas.Links5.Proofs.CutEdge.Window

/-!
# The pieces of a cut edge

The maps `Links5.CutEdge.cutPair` carry the bands of the short edges and the annuli of the new
leaves onto the bent pieces in the band of the old edge.

## Main result

* `Links5.CutEdge.exists_isEdgeCut_image`
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Links5.CutEdge

open Canon.UnknotTube (V contDiff_coord)
open Canon.Clasper (Constituent leafPlace IsEdgeCut)
open Clasper Clasper.ModelBridge

variable {d : Bool → Constituent × Bool} {a : Constituent × Bool} {X : ℝ} {r : V}

/-- The constituents at the ends of a short edge, with the senses of the joints: at the end `b` the
old one, at the other end a leaf. -/
def cutData (d : Bool → Constituent × Bool) (b β : Bool) : Constituent × Bool :=
  if β = b then d b else (.leaf, false)

theorem cutData_false (d : Bool → Constituent × Bool) : cutData d false = shortData (d false) := by
  funext β
  cases β <;> rfl

theorem cutData_true (d : Bool → Constituent × Bool) :
    cutData d true ∘ not = shortData (d true) := by
  funext β
  cases β <;> rfl

theorem image_planeFlip_flatBand (b : Bool) : planeFlip b '' flatBand = flatBand := by
  have h : ∀ q ∈ flatBand, planeFlip b q ∈ flatBand := fun q hq => by
    show planeChart (planeFlip b q) ∈ stdBand
    rw [planeChart_planeFlip]
    exact stdFlip_mem_stdBand b hq
  refine Subset.antisymm (image_subset_iff.2 h) fun q hq => ⟨_, h q hq, planeFlip_planeFlip b q⟩

/-- The band of a short edge in the coordinates of the leaf. -/
theorem image_leafMap_band (a : Constituent × Bool) :
    leafMap a '' flatBand = edgeFlat (shortData a) '' flatBand := by
  conv_rhs => rw [← image_planeFlip_flatBand (!a.2), image_image]
  refine image_congr fun r hr => ?_
  have h2 : 2 ≤ r 0 := hr.2.1
  rw [leafMap, comp_apply, holeMap_eq_of_le_abs' (by linarith [le_abs_self (r 0)]), shortMap]
  split_ifs with h
  · exact leafPlace_endBack a (by linarith) (by linarith)
  · rfl

theorem re_le_two (hr : r ∈ flatLeaf (19 / 10)) : r 0 ≤ 2 := by simpa [slotDir] using hr.1.2.2 0

theorem holeMap_zero (r : V) : holeMap r 0 = holeStretch (planeChart r).2 * r 0 := by
  simp [holeMap, TwistedStar.rayMap, planeChart_symm_apply]

theorem leafMap_of_mem (hr : r ∈ flatLeaf (19 / 10)) :
    leafMap a r = leafPlace false (endBack (holeMap r)) := by
  obtain ⟨h1, h2⟩ := holeStretch_bounds (planeChart r).2
  rw [leafMap, comp_apply, shortMap, if_pos]
  rw [holeMap_zero]
  rcases le_total (r 0) 0 with h | h
  · nlinarith
  · nlinarith [re_le_two hr]

/-- The annulus of the new leaf in its coordinates. -/
theorem image_leafMap_leaf (a : Constituent × Bool) : leafMap a '' flatLeaf (19 / 10) =
    leafPlace false '' (kindBack .leaf '' stdAnnulus) := by
  have h : planeChart.symm '' stdAnnulus = flatLeaf (1 / 2) := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨by simpa using hp.1, by simpa using hp.2⟩
    · exact fun hq => ⟨_, hq, planeChart.symm_apply_apply q⟩
  rw [show kindBack .leaf = endBack ∘ holePush ∘ planeChart.symm from rfl, image_comp, image_comp,
    h, ← image_holeMap, ← image_comp, ← image_comp]
  exact image_congr fun r hr => leafMap_of_mem hr

/-- The new leaf and the band of a short edge. -/
def flatSurface : Set V := flatBand ∪ flatLeaf (19 / 10)

theorem flatSurface_bounds (hr : r ∈ flatSurface) :
    r 2 = 0 ∧ -29 / 10 ≤ r 0 ∧ r 0 ≤ 16 / 5 ∧ |r 1| ≤ 29 / 10 := by
  rcases hr with ⟨h, h0, h0', h1⟩ | hr
  · have a0 : 2 ≤ r 0 := h0
    have a1 : |r 1| ≤ 21 / 10 := h1
    exact ⟨h, by linarith, h0', by linarith⟩
  · have h1 : ‖(planeChart r).2‖ ≤ 29 / 10 := hr.1.2.1
    have h2 : |r 0| ≤ 29 / 10 := (Complex.abs_re_le_norm _).trans h1
    exact ⟨hr.1.1, by linarith [(abs_le.1 h2).1], by linarith [re_le_two hr],
      (Complex.abs_im_le_norm _).trans h1⟩

theorem abs_leafMap_le (hr : r ∈ flatSurface) : |leafMap a r 0| ≤ 10 + settle (29 / 10) := by
  have hs := settle_props.1
  rcases hr with hr | hr
  · have h2 : 2 ≤ r 0 := hr.2.1
    have h3 : r 0 ≤ 16 / 5 := hr.2.2.1
    have e : leafMap a r ∈ edgeFlat (shortData a) '' flatBand :=
      image_leafMap_band a ▸ mem_image_of_mem _ hr
    obtain ⟨q, hq, h⟩ := e
    rw [← h, edgeFlat_eq, comp_apply]
    have h4 := (edgeBack_bounds (shortData a false).1 (shortData a true).1
      ((shortData a false).2 == (shortData a true).2) (q := q)
      (by linarith [show 2 ≤ q 0 from hq.2.1]) (by linarith [show q 0 ≤ 16 / 5 from hq.2.2.1])).1
    show |edgeBack _ _ _ q 0| ≤ _
    linarith
  · obtain ⟨h1, h2⟩ := holeStretch_bounds (planeChart r).2
    have h3 := flatSurface_bounds (.inr hr)
    have h4 : -29 / 10 ≤ holeMap r 0 ∧ holeMap r 0 ≤ 2 := by
      rw [holeMap_zero]
      rcases le_total (r 0) 0 with h | h <;> constructor <;> nlinarith [re_le_two hr]
    have h5 := strictMono_endRun.monotone h4.1
    have h6 := strictMono_endRun.monotone h4.2
    simp only [axisRun_bounds.1 (by norm_num : (-29 / 10 : ℝ) ≤ 79 / 50)] at h5
    have h7 : axisRun 2 2 < 6 := axisRun_bounds.2.2.2 (by norm_num)
    rw [show (-29 / 10 : ℝ) = -(29 / 10) by norm_num, settle_neg] at h5
    have h8 : leafMap a r 0 = 10 - axisRun (holeMap r 0) (holeMap r 0) := by
      rw [leafMap_of_mem hr, leafPlace_false, ← endBack_zero]
      rfl
    rw [h8, abs_le]
    constructor <;> linarith

/-- A squeeze fixes the surface of a short edge and its leaf. -/
theorem exists_bound (a : Constituent × Bool) : ∃ X : ℝ, 1 ≤ X ∧ ∀ r ∈ flatSurface,
    |leafMap a r 1| ≤ settle X ∧ |leafMap a r 2| ≤ settle X := by
  have hc : ∀ i : Fin 3, Continuous fun r : V => |leafMap a r i| := fun i =>
    ((contDiff_coord i).continuous.comp (contDiff_iff_contDiffAt.2 fun r =>
      (isPosEmbedding_leafMap a).contDiffAt r trivial).continuous).abs
  set S : Set V := (fun x : ℝ × ℝ => !₂[x.1, x.2, 0]) ''
    (Icc (-29 / 10) (16 / 5) ×ˢ Icc (-29 / 10) (29 / 10)) with hS
  have hSc : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i
      exacts [continuous_fst, continuous_snd, continuous_const]))
  have hsub : ∀ r ∈ flatSurface, r ∈ S := fun r hr => by
    obtain ⟨h2, h0, h0', h1⟩ := flatSurface_bounds hr
    refine ⟨(r 0, r 1), ⟨⟨h0, h0'⟩, by linarith [(abs_le.1 h1).1], (abs_le.1 h1).2⟩, ?_⟩
    ext i
    fin_cases i <;> simp [h2]
  have hne : S.Nonempty := ⟨_, (0, 0), ⟨by norm_num, by norm_num⟩, rfl⟩
  have key : ∀ i : Fin 3, (∀ r, leafMap a r i ∈ range settle) →
      ∃ w, ∀ r ∈ flatSurface, |leafMap a r i| ≤ settle w := fun i hi => by
    obtain ⟨r₀, -, hm⟩ := hSc.exists_isMaxOn hne (hc i).continuousOn
    obtain ⟨w, hw⟩ := hi r₀
    refine ⟨|w|, fun r hr => (hm (hsub r hr)).trans ?_⟩
    show |leafMap a r₀ i| ≤ _
    rw [← hw, abs_le, ← settle_neg]
    exact ⟨strictMono_settle.monotone (neg_abs_le w), strictMono_settle.monotone (le_abs_self w)⟩
  obtain ⟨w₁, h₁⟩ := key 1 fun r => (shortMap_mem a _).1
  obtain ⟨w₂, h₂⟩ := key 2 fun r => (shortMap_mem a _).2
  exact ⟨max 1 (max w₁ w₂), le_max_left _ _, fun r hr =>
    ⟨(h₁ r hr).trans (strictMono_settle.monotone ((le_max_left _ _).trans (le_max_right _ _))),
      (h₂ r hr).trans (strictMono_settle.monotone ((le_max_right _ _).trans (le_max_right _ _)))⟩⟩

theorem bandMap_eq (h : r 2 = 0) :
    bandMap d r = edgeFlat d (bentPoint (twistSign (!(d false).2)) r) := by
  refine congrArg (edgeFlat d) ?_
  ext i
  fin_cases i <;> simp [bendMap, planeFlip, bentPoint, h, bendHeight_zero]

/-- The image of a part of the surface under the first map. -/
theorem image_cutMap (hX : 1 ≤ X)
    (h : ∀ r ∈ flatSurface, |leafMap (d false) r 1| ≤ settle X ∧ |leafMap (d false) r 2| ≤ settle X)
    {S : Set V} (hS : S ⊆ flatSurface) : cutMap d X '' (leafMap (d false) '' S) =
      edgeFlat d '' (bentPoint (twistSign (!(d false).2)) '' S) := by
  have hX0 := zero_le_one.trans hX
  rw [image_image, image_image]
  refine image_congr fun r hr => ?_
  rw [cutMap_leafMap hX0 d, bandMap_eq (flatSurface_bounds (hS hr)).1]
  ext i
  fin_cases i
  exacts [(boxRun_props _).1 (abs_leafMap_le (hS hr)), boxSide_eq_self hX0 (h r (hS hr)).1,
    boxSide_eq_self hX0 (h r (hS hr)).2]

/-- The image of a part of the surface under the second map. -/
theorem image_cutPair_true (hX : 1 ≤ X)
    (h : ∀ r ∈ flatSurface, |leafMap (d true) r 1| ≤ settle X ∧ |leafMap (d true) r 2| ≤ settle X)
    {S : Set V} (hS : S ⊆ flatSurface) :
    cutPair d X true '' (boxFlip true '' (leafMap (d true) '' S)) =
      edgeFlat d '' (windowTurn true '' (bentPoint
        (-twistSign ((d false).2 == (d true).2) * twistSign (!(d true).2)) '' S)) := by
  have h1 := image_cutMap (d := d ∘ not) hX h hS
  have h2 : cutPair d X true '' (boxFlip true '' (leafMap (d true) '' S)) =
      boxFlip true '' (cutMap (d ∘ not) X '' (leafMap ((d ∘ not) false) '' S)) := by
    simp only [image_image]
    refine image_congr fun r _ => ?_
    rw [cutPair, if_pos rfl, comp_apply, comp_apply, boxFlip_boxFlip]
    rfl
  rw [h2, h1]
  simp only [image_image, boxFlip_edgeFlat]
  refine image_congr fun r _ => congrArg (edgeFlat d) ?_
  show planeFlip _ (bentPoint (twistSign (!(d true).2)) r) = _
  generalize ((d false).2 == (d true).2) = b
  generalize (!(d true).2) = c
  cases b <;> cases c <;> ext i <;> fin_cases i <;>
    simp [windowTurn, planeFlip, bentPoint, twistSign] <;> ring

/-- The band of an edge in its box. -/
theorem image_dataBack (c : Bool → Constituent × Bool) :
    dataBack c false '' stdBand = edgeFlat c '' flatBand := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨planeChart.symm z, ?_, by rw [edgeFlat, ContinuousLinearEquiv.apply_symm_apply]⟩
    show planeChart (planeChart.symm z) ∈ stdBand
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, hq, rfl⟩

/-- **Maps that cut an edge.**  They carry the band of each short edge and the annulus of its new
leaf onto the bent pieces. -/
theorem exists_isEdgeCut_image (d : Bool → Constituent × Bool) : ∃ K, IsEdgeCut K ∧ ∀ b,
    ∃ σ : ℝ, σ * σ = 1 ∧
      K b '' (dataBack (cutData d b) false '' stdBand) =
        edgeFlat d '' (windowTurn b '' (bentPoint σ '' flatBand)) ∧
      K b '' (leafPlace b '' (kindBack .leaf '' stdAnnulus)) =
        edgeFlat d '' (windowTurn b '' (bentPoint σ '' flatLeaf (19 / 10))) := by
  obtain ⟨X₀, h₀, h₀'⟩ := exists_bound (d false)
  obtain ⟨X₁, h₁, h₁'⟩ := exists_bound (d true)
  set X := max X₀ X₁
  have hX : 1 ≤ X := h₀.trans (le_max_left _ _)
  have hm₀ := strictMono_settle.monotone (le_max_left X₀ X₁)
  have hm₁ := strictMono_settle.monotone (le_max_right X₀ X₁)
  refine ⟨cutPair d X, isEdgeCut_cutPair hX d, fun b => ?_⟩
  cases b
  · have hid : ∀ S : Set V, windowTurn false '' S = S := fun S => image_id' S
    have key : ∀ {S : Set V}, S ⊆ flatSurface → cutPair d X false '' (leafMap (d false) '' S) = _ :=
      image_cutMap hX fun r hr => ⟨(h₀' r hr).1.trans hm₀, (h₀' r hr).2.trans hm₀⟩
    refine ⟨twistSign (!(d false).2), twistSign_mul _, ?_, ?_⟩
    · rw [image_dataBack, cutData_false, ← image_leafMap_band, hid, key subset_union_left]
    · rw [← image_leafMap_leaf (d false), hid, key subset_union_right]
  · have key : ∀ {S : Set V}, S ⊆ flatSurface → _ :=
      image_cutPair_true hX fun r hr => ⟨(h₁' r hr).1.trans hm₁, (h₁' r hr).2.trans hm₁⟩
    refine ⟨-twistSign ((d false).2 == (d true).2) * twistSign (!(d true).2), ?_, ?_, ?_⟩
    · linear_combination (twistSign ((d false).2 == (d true).2)) ^ 2 *
        twistSign_mul (!(d true).2) + twistSign_mul ((d false).2 == (d true).2)
    · rw [← key subset_union_left, image_leafMap_band, ← cutData_true, image_dataBack]
      conv_lhs => rw [← image_planeFlip_flatBand
        ((cutData d true false).2 == (cutData d true true).2)]
      simp only [image_image, boxFlip_edgeFlat]
    · rw [← key subset_union_right, image_leafMap_leaf]
      simp only [image_image, leafPlace_true]

end Links5.CutEdge
