/-
Charts of the thickening of a fundamental shadow link.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Collar

/-!
# The thickening as a manifold with boundary

The thickening of a fundamental shadow link is a four-dimensional manifold, whose boundary is the
manifold of the link.

## Main results

* `FundamentalShadowLink.mk_mem_range_toThickening_iff`: the points of the boundary.
* `FundamentalShadowLink.exists_chart_thickening`: the charts.
-/

noncomputable section

open Set Topology
open Checks.ShadowLinkBlocks

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- Crossing a facet keeps the height in absolute value. -/
theorem abs_flipHeight (e : Fin g × Fin 4) (t : ℝ) : |D.flipHeight e t| = |t| := by
  rw [flipHeight]
  split_ifs
  exacts [abs_neg t, rfl]

/-- **The image of the manifold of the link** consists of the points of greatest and of least
height. -/
theorem mk_mem_range_toThickening_iff (x : Fin g × ThickBlock) :
    Quot.mk D.ThickGlued x ∈ range D.toThickening ↔ |x.2.1.2| = low x.2.1.1.1 := by
  constructor
  · rintro ⟨⟨y⟩, h⟩
    have hy : |(layerPoint y).2.1.2| = low (layerPoint y).2.1.1.1 := abs_height y.2
    rcases D.mk_thick_eq_iff.1 h with h | ⟨i, -, h⟩
    · rwa [← h]
    · rw [← h]
      exact (D.abs_flipHeight _ _).trans (hy.trans (low_permBlock _ _).symm)
  · obtain ⟨v, ⟨q, t⟩, hx⟩ := x
    intro h
    have h0 : |t| = low q.1 := h
    refine ⟨Quot.mk _ (v, q, decide (0 ≤ t)), congrArg (Quot.mk D.ThickGlued)
      (Prod.ext rfl (Subtype.ext (Prod.ext rfl ?_)))⟩
    show height (q, decide (0 ≤ t)) = t
    by_cases ht : 0 ≤ t
    · simp [height, ht, ← h0, abs_of_nonneg ht]
    · simp [height, ht, ← h0, abs_of_neg (not_le.1 ht)]

/-- Without a coordinate above the height, the boundary is given by the other coordinates. -/
theorem low_ofThick_eq_iff {i : Fin 4} {x : ThickBlock} (h : |x.1.2| < x.1.1.1 i) :
    low (Wedge.ofThick i x).1.1 - |x.1.2| = 0 ↔ |x.1.2| = low x.1.1.1 := by
  rw [sub_eq_zero, eq_comm]
  constructor
  · intro h1
    refine le_antisymm (le_low_iff.2 x.2) ?_
    obtain ⟨k, hk⟩ := exists_low_eq (Wedge.ofThick i x).1.1
    rw [h1, hk]
    exact low_le _ _
  · intro h1
    refine le_antisymm (le_low_iff.2 fun k => x.2 _) ?_
    obtain ⟨j, hj⟩ := exists_low_eq x.1.1.1
    rw [h1, hj]
    have hji : j ≠ i := by
      rintro rfl
      rw [h1, hj] at h
      exact lt_irrefl _ h
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    exact low_le (Wedge.ofThick i x).1.1 k

/-- A chart from two open embeddings of a space. -/
theorem exists_chart_of_isOpenEmbeddings {X Y M : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace M] {c : M → X} {d : M → Y} (hc : IsOpenEmbedding c) (hd : IsOpenEmbedding d)
    (m : M) : ∃ e : OpenPartialHomeomorph X Y, c m ∈ e.source ∧
      ∀ y ∈ e.source, ∃ n, c n = y ∧ d n = e y := by
  have : Nonempty M := ⟨m⟩
  refine ⟨(hc.toOpenPartialHomeomorph c).symm.trans (hd.toOpenPartialHomeomorph d), by simp, ?_⟩
  intro y hy
  obtain ⟨n, rfl⟩ : y ∈ range c := by simpa using hy
  exact ⟨n, rfl, congrArg d ((hc.toOpenPartialHomeomorph c).left_inv (mem_univ n)).symm⟩

/-- A chart from two open embeddings of a space under which two sets have the same preimage. -/
theorem exists_chart_of_isOpenEmbedding {X Y M : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace M] {c : M → X} {d : M → Y} (hc : IsOpenEmbedding c) (hd : IsOpenEmbedding d)
    {s : Set X} {t : Set Y} (h : ∀ m, d m ∈ t ↔ c m ∈ s) (m : M) :
    ∃ e : OpenPartialHomeomorph X Y, c m ∈ e.source ∧ ∀ y ∈ e.source, e y ∈ t ↔ y ∈ s := by
  obtain ⟨e, he, h1⟩ := exists_chart_of_isOpenEmbeddings hc hd m
  refine ⟨e, he, fun y hy => ?_⟩
  obtain ⟨n, rfl, hn⟩ := h1 y hy
  rw [← hn, h]

/-- The boundary hyperplane of the half space. -/
def halfSpaceBoundary : Set (EuclideanHalfSpace 4) := {y | y.1 0 = 0}

/-- The open part of a thick block on which the `i`th coordinate exceeds the height, without the
facets. -/
def side (i : Fin 4) : Set ThickBlock := {x | (∀ j, x.1.1.1 j < 2 / 3) ∧ |x.1.2| < x.1.1.1 i}

/-- The side is open. -/
theorem isOpen_side (i : Fin 4) : IsOpen (side i) := by
  have hcoord (j : Fin 4) : Continuous fun x : ThickBlock => x.1.1.1 j :=
    (continuous_coord j).comp (continuous_fst.comp continuous_subtype_val)
  simp only [side, ofPred_and, ofPred_forall]
  exact (isOpen_iInter_of_finite fun j => isOpen_lt (hcoord j) continuous_const).inter
    (isOpen_lt (continuous_snd.comp continuous_subtype_val).abs (hcoord i))

/-- The side is an open part of the wedge. -/
theorem isOpenEmbedding_ofThick (i : Fin 4) :
    IsOpenEmbedding fun x : side i => Wedge.ofThick i x.1 := by
  refine ⟨IsEmbedding.subtypeVal.comp ((Wedge.sideHomeo i).isEmbedding.comp
    IsEmbedding.subtypeVal), ?_⟩
  have : range (fun x : side i => Wedge.ofThick i x.1) =
      {m | 1 / 3 < m.sum ∧ |m.1.2| < 1 - m.sum ∧ ∀ k, m.1.1 k < 2 / 3} := by
    ext m
    constructor
    · rintro ⟨x, rfl⟩
      have h1 := x.2.1 i
      have h2 := x.2.2
      refine ⟨?_, ?_, fun k => x.2.1 _⟩ <;> rw [Wedge.sum_ofThick]
      · linarith
      · rwa [sub_sub_cancel]
    · rintro ⟨h1, h2, h3⟩
      have hm : m.IsSide := ⟨h1.le, h2.le, fun k => (h3 k).le⟩
      have h4 : Wedge.ofThick i ((Wedge.sideHomeo i).symm ⟨m, hm⟩) = m :=
        congrArg Subtype.val ((Wedge.sideHomeo i).apply_symm_apply ⟨m, hm⟩)
      have h5 := Wedge.sum_ofThick i ((Wedge.sideHomeo i).symm ⟨m, hm⟩)
      rw [h4] at h5
      refine ⟨⟨(Wedge.sideHomeo i).symm ⟨m, hm⟩, i.forall_iff_succAbove.2 ⟨?_, fun k => ?_⟩,
        ?_⟩, h4⟩
      · linarith
      · refine lt_of_eq_of_lt ?_ (h3 k)
        exact congrArg (fun n : Wedge => n.1.1 k) h4
      · have h6 : ((Wedge.sideHomeo i).symm ⟨m, hm⟩).1.2 = m.1.2 := rfl
        rw [h6]
        linarith
  rw [this]
  simp only [ofPred_and, ofPred_forall]
  exact (isOpen_lt continuous_const Wedge.continuous_sum).inter
    ((isOpen_lt Wedge.continuous_height.abs (continuous_const.sub Wedge.continuous_sum)).inter
      (isOpen_iInter_of_finite fun k => isOpen_lt (Wedge.continuous_coord k) continuous_const))

/-- The charts along a side of a thick block. -/
theorem exists_chart_side {v : Fin g} {i : Fin 4} {x : ThickBlock} (hx : ∀ j, x.1.1.1 j < 2 / 3)
    (hi : |x.1.2| < x.1.1.1 i) :
    ∃ e : OpenPartialHomeomorph D.Thickening (EuclideanHalfSpace 4),
      Quot.mk D.ThickGlued (v, x) ∈ e.source ∧
        ∀ y ∈ e.source, e y ∈ halfSpaceBoundary ↔ y ∈ range D.toThickening :=
  exists_chart_of_isOpenEmbedding (D.isOpenEmbedding_inner v (isOpen_side i) fun _ hx => hx.1)
    (Wedge.toHalfSpace.isOpenEmbedding.comp (isOpenEmbedding_ofThick i))
    (fun m => (low_ofThick_eq_iff m.2.2).trans (D.mk_mem_range_toThickening_iff (v, m.1)).symm)
    ⟨x, hx, hi⟩

/-- The boundary in a collar, on the side of the first block. -/
theorem cornerPoint_boundary_iff (i : Fin 4) (m : Belt.upper) :
    low m.1.1.1.1 - |m.1.1.1.2| = 0 ↔
      |(cornerPoint i m).1.2| = low (cornerPoint i m).1.1.1 := by
  have h : |(cornerPoint i m).1.2| < (cornerPoint i m).1.1.1 i := by
    have h1 := half_lt_cornerPoint i m
    have h2 := (cornerPoint i m).2 (i.succAbove 0)
    refine lt_of_le_of_lt h2 (lt_of_not_ge fun h3 => ?_)
    exact Fin.succAbove_ne i 0 (eq_of_half_lt (cornerPoint i m).1.1 (h1.trans_le h3) h1)
  rw [← low_ofThick_eq_iff h, ofThick_cornerPoint]
  rfl

/-- The belt is an open part of the wedge. -/
theorem Belt.isOpenEmbedding_val : IsOpenEmbedding fun m : Belt => m.1 := by
  have h : IsOpen {m : Wedge | 2 / 9 < m.sum ∧ m.sum < 1 / 2} :=
    (isOpen_lt continuous_const Wedge.continuous_sum).inter
      (isOpen_lt Wedge.continuous_sum continuous_const)
  exact h.isOpenEmbedding_subtypeVal

/-- The charts at the facets. -/
theorem exists_chart_collar (e : Fin g × Fin 4) (m : Belt) :
    ∃ f : OpenPartialHomeomorph D.Thickening (EuclideanHalfSpace 4),
      D.collar e m ∈ f.source ∧
        ∀ y ∈ f.source, f y ∈ halfSpaceBoundary ↔ y ∈ range D.toThickening := by
  refine exists_chart_of_isOpenEmbedding (D.isOpenEmbedding_collar e)
    (Wedge.toHalfSpace.isOpenEmbedding.comp Belt.isOpenEmbedding_val) (fun m => ?_) m
  show low m.1.1.1 - |m.1.1.2| = 0 ↔ _
  rcases le_total (1 / 3) m.1.sum with h | h
  · have h1 : D.collar e m = Quot.mk D.ThickGlued (e.1, cornerPoint e.2 ⟨m, h⟩) := dif_pos h
    rw [h1]
    exact (cornerPoint_boundary_iff e.2 ⟨m, h⟩).trans
      (D.mk_mem_range_toThickening_iff (e.1, cornerPoint e.2 ⟨m, h⟩)).symm
  · rw [D.collar_of_le e ⟨m, h⟩]
    refine Iff.trans ?_ (D.mk_mem_range_toThickening_iff _).symm
    have h0 := m.sum_pos
    have hc : 0 < (9 * m.1.sum ^ 2)⁻¹ := by positivity
    have h1 := cornerPoint_boundary_iff e.2 (Belt.reflectHomeo ⟨m, h⟩)
    have h2 : low (Belt.reflectHomeo ⟨m, h⟩).1.1.1.1 - |(Belt.reflectHomeo ⟨m, h⟩).1.1.1.2| =
        (9 * m.1.sum ^ 2)⁻¹ * (low m.1.1.1 - |m.1.1.2|) := by
      have h3 : |(9 * m.1.sum ^ 2)⁻¹ * m.1.1.2| = (9 * m.1.sum ^ 2)⁻¹ * |m.1.1.2| := by
        rw [abs_mul, abs_of_pos hc]
      rw [mul_sub, ← low_smul _ hc, ← h3]
      rfl
    rw [h2, mul_eq_zero, or_iff_right hc.ne'] at h1
    rw [h1]
    show _ ↔ |D.flipHeight _ _| = low (permBlock _ _).1
    rw [abs_flipHeight, low_permBlock]

/-- The coordinates with given differences and the sum one. -/
def withDifferences (y : EuclideanHalfSpace 4) (j : Fin 4) : ℝ :=
  ![y.1 1, y.1 2, y.1 3, 0] j + (1 - (y.1 1 + y.1 2 + y.1 3)) / 4

/-- They depend continuously on the differences. -/
theorem continuous_withDifferences : Continuous withDifferences := by
  have h (j : Fin 4) : Continuous fun y : EuclideanHalfSpace 4 => y.1 j :=
    (PiLp.continuous_apply 2 _ j).comp continuous_subtype_val
  refine continuous_pi fun j => Continuous.add ?_
    ((continuous_const.sub (((h 1).add (h 2)).add (h 3))).div_const 4)
  fin_cases j
  exacts [h 1, h 2, h 3, continuous_const]

/-- Their sum is one. -/
theorem sum_withDifferences (y : EuclideanHalfSpace 4) : ∑ j, withDifferences y j = 1 := by
  simp only [withDifferences, Fin.sum_univ_four, Matrix.cons_val]
  ring

/-- The depth below the boundary, and the differences of the coordinates. -/
def depth (x : ThickBlock) : EuclideanHalfSpace 4 :=
  ⟨WithLp.toLp 2 ![low x.1.1.1 - |x.1.2|, x.1.1.1 0 - x.1.1.1 3, x.1.1.1 1 - x.1.1.1 3,
    x.1.1.1 2 - x.1.1.1 3], sub_nonneg.2 (le_low_iff.2 x.2)⟩

/-- The coordinates are known from the differences. -/
theorem withDifferences_depth (x : ThickBlock) : withDifferences (depth x) = x.1.1.1 := by
  have h := x.1.1.2.2
  rw [Fin.sum_univ_four] at h
  ext j
  fin_cases j <;> simp [withDifferences, depth] <;> linarith

/-- The charts above and below the middle of a thick block. -/
theorem exists_chart_apex {v : Fin g} {x : ThickBlock} (hx : ∀ j, x.1.1.1 j < 2 / 3)
    (ht : x.1.2 ≠ 0) :
    ∃ e : OpenPartialHomeomorph D.Thickening (EuclideanHalfSpace 4),
      Quot.mk D.ThickGlued (v, x) ∈ e.source ∧
        ∀ y ∈ e.source, e y ∈ halfSpaceBoundary ↔ y ∈ range D.toThickening := by
  obtain ⟨s, hs, hsx⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * x.1.2 := by
    rcases ht.lt_or_gt with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hs1 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs2 (t : ℝ) (h : 0 < s * t) : |t| = s * t := by
    rcases hs with rfl | rfl
    · rw [one_mul] at h ⊢; exact abs_of_pos h
    · rw [neg_one_mul] at h ⊢; exact abs_of_neg (neg_pos.1 h)
  let U : Set ThickBlock := {x | (∀ j, x.1.1.1 j < 2 / 3) ∧ 0 < s * x.1.2}
  have hcoord (j : Fin 4) : Continuous fun x : ThickBlock => x.1.1.1 j :=
    (continuous_coord j).comp (continuous_fst.comp continuous_subtype_val)
  have hheight : Continuous fun x : ThickBlock => x.1.2 :=
    continuous_snd.comp continuous_subtype_val
  have hU : IsOpen U := by
    simp only [U, ofPred_and, ofPred_forall]
    exact (isOpen_iInter_of_finite fun j => isOpen_lt (hcoord j) continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.mul hheight))
  have hdepth : Continuous depth := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)) _
    fin_cases k
    · exact (continuous_low.comp (continuous_pi hcoord)).sub hheight.abs
    · exact (hcoord 0).sub (hcoord 3)
    · exact (hcoord 1).sub (hcoord 3)
    · exact (hcoord 2).sub (hcoord 3)
  have hzero : Continuous fun y : EuclideanHalfSpace 4 => low (withDifferences y) - y.1 0 :=
    (continuous_low.comp continuous_withDifferences).sub
      ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
  have hd : IsOpenEmbedding fun x : U => depth x.1 := by
    refine ⟨.of_comp (g := fun y => (withDifferences y, s * (low (withDifferences y) - y.1 0)))
      (hdepth.comp continuous_subtype_val)
      (continuous_withDifferences.prodMk (continuous_const.mul hzero)) ?_, ?_⟩
    · have h0 : IsEmbedding fun x : ThickBlock => (x.1.1.1, x.1.2) :=
        (IsEmbedding.subtypeVal.prodMap .id).comp .subtypeVal
      have h : IsEmbedding fun x : U => (x.1.1.1.1, x.1.1.2) := h0.comp .subtypeVal
      convert h using 2 with x
      show (withDifferences (depth x.1), s * (low (withDifferences (depth x.1)) -
        (low x.1.1.1.1 - |x.1.1.2|))) = _
      rw [withDifferences_depth, sub_sub_cancel, hs2 _ x.2.2, ← mul_assoc, hs1, one_mul]
    · have : range (fun x : U => depth x.1) =
          {y | 0 < low (withDifferences y) - y.1 0 ∧ ∀ j, withDifferences y j < 2 / 3} := by
        ext y
        constructor
        · rintro ⟨x, rfl⟩
          show 0 < low (withDifferences (depth x.1)) - (low x.1.1.1.1 - |x.1.1.2|) ∧
            ∀ j, withDifferences (depth x.1) j < 2 / 3
          rw [withDifferences_depth, sub_sub_cancel, hs2 _ x.2.2]
          exact ⟨x.2.2, x.2.1⟩
        · rintro ⟨h1, h2⟩
          have h0 : 0 ≤ y.1 0 := y.2
          have h3 : s * (s * (low (withDifferences y) - y.1 0)) =
              low (withDifferences y) - y.1 0 := by rw [← mul_assoc, hs1, one_mul]
          have h4 : |s * (low (withDifferences y) - y.1 0)| = low (withDifferences y) - y.1 0 :=
            (hs2 _ (h3.symm ▸ h1)).trans h3
          refine ⟨⟨⟨(⟨withDifferences y, fun j => ⟨?_, (h2 j).le⟩, sum_withDifferences y⟩,
            s * (low (withDifferences y) - y.1 0)), fun j => ?_⟩, h2, h3.symm ▸ h1⟩, ?_⟩
          · linarith [low_le (withDifferences y) j]
          · rw [h4]
            linarith [low_le (withDifferences y) j]
          · refine Subtype.ext (PiLp.ext fun k => ?_)
            fin_cases k
            · show low (withDifferences y) - |s * (low (withDifferences y) - y.1 0)| = y.1 0
              rw [h4, sub_sub_cancel]
            all_goals simp [depth, withDifferences]
      rw [this]
      simp only [ofPred_and, ofPred_forall]
      exact (isOpen_lt continuous_const hzero).inter (isOpen_iInter_of_finite fun j =>
        isOpen_lt ((continuous_apply j).comp continuous_withDifferences) continuous_const)
  exact exists_chart_of_isOpenEmbedding (D.isOpenEmbedding_inner v hU fun x hx => hx.1) hd
    (fun m => (sub_eq_zero.trans eq_comm).trans (D.mk_mem_range_toThickening_iff (v, m.1)).symm)
    ⟨x, hx, hsx⟩

/-- **The thickening is a manifold with boundary**, and its boundary is the manifold of the
link. -/
theorem exists_chart_thickening (x : D.Thickening) :
    ∃ e : OpenPartialHomeomorph D.Thickening (EuclideanHalfSpace 4), x ∈ e.source ∧
      ∀ y ∈ e.source, e y ∈ halfSpaceBoundary ↔ y ∈ range D.toThickening := by
  obtain ⟨⟨v, x⟩, rfl⟩ := Quot.mk_surjective x
  by_cases h : ∃ i, 1 / 2 < x.1.1.1 i
  · obtain ⟨i, hi⟩ := h
    obtain ⟨m, rfl⟩ := (range_cornerPoint i).ge hi
    have h1 : D.collar (v, i) m = Quot.mk D.ThickGlued (v, cornerPoint i m) := dif_pos m.2
    rw [← h1]
    exact D.exists_chart_collar (v, i) m
  · have hx (j : Fin 4) : x.1.1.1 j < 2 / 3 :=
      lt_of_le_of_lt (not_lt.1 fun hj => h ⟨j, hj⟩) (by norm_num)
    by_cases ht : x.1.2 = 0
    · obtain ⟨i, hi⟩ : ∃ i, 0 < x.1.1.1 i := by
        by_contra h0
        have h1 : ∑ i, x.1.1.1 i ≤ 0 := Finset.sum_nonpos fun i _ => not_lt.1 fun hi => h0 ⟨i, hi⟩
        rw [x.1.1.2.2] at h1
        linarith
      exact D.exists_chart_side hx (by rwa [ht, abs_zero])
    · exact D.exists_chart_apex hx ht

end FundamentalShadowLink
