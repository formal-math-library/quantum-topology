/-
The polyhedron of a fundamental shadow link is locally flat.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.EdgeModel
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Spine
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.VertexModel

/-!
# Flat charts

In the charts of the thickening the polyhedron of a fundamental shadow link is a local model of
simple polyhedra in a hyperplane.

## Main results

* `FundamentalShadowLink.exists_chart_flat`: the charts.
-/

noncomputable section

open Set Topology SimplePolyhedron
open Checks.ShadowLinkBlocks

namespace FundamentalShadowLink

/-- The least coordinate is attained twice if and only if two of them are equal to it. -/
theorem isTwiceLeast_iff {ι : Type*} [Fintype ι] [Nonempty ι] {p : ι → ℝ} :
    IsTwiceLeast p ↔ ∃ i j, i ≠ j ∧ p i = low p ∧ p j = low p := by
  constructor
  · rintro ⟨i, j, hij, h, hi⟩
    have h1 : p i = low p := (le_low_iff.2 hi).antisymm (low_le p i)
    exact ⟨i, j, hij, h1, h ▸ h1⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    exact ⟨i, j, hij, hi.trans hj.symm, fun k => hi.trans_le (low_le p k)⟩

/-- A coordinate that is not the least one does not matter. -/
theorem isTwiceLeast_succAbove_iff {p : Fin 4 → ℝ} {i : Fin 4} (h : low p < p i) :
    IsTwiceLeast (fun k => p (i.succAbove k)) ↔ IsTwiceLeast p := by
  have h0 : low (fun k => p (i.succAbove k)) = low p := by
    refine le_antisymm ?_ (le_low_iff.2 fun k => low_le p _)
    obtain ⟨j, hj⟩ := exists_low_eq p
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq fun hji : j = i => h.ne (hji ▸ hj)
    rw [hj]
    exact low_le (fun k => p (i.succAbove k)) k
  rw [isTwiceLeast_iff, isTwiceLeast_iff, h0]
  constructor
  · rintro ⟨k, l, hkl, hk, hl⟩
    exact ⟨_, _, i.succAbove_right_injective.ne hkl, hk, hl⟩
  · rintro ⟨k, l, hkl, hk, hl⟩
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq fun hki : k = i => h.ne' (hki ▸ hk)
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq fun hli : l = i => h.ne' (hli ▸ hl)
    exact ⟨k, l, fun h => hkl (h ▸ rfl), hk, hl⟩

/-- Multiplying with a positive number does not matter. -/
theorem isTwiceLeast_mul_iff {ι : Type*} {p : ι → ℝ} {c : ℝ} (hc : 0 < c) :
    IsTwiceLeast (fun k => c * p k) ↔ IsTwiceLeast p := by
  simp only [IsTwiceLeast, mul_right_inj' hc.ne', mul_le_mul_iff_right₀ hc]

/-- Adding a number does not matter. -/
theorem isTwiceLeast_sub_iff {ι : Type*} {p : ι → ℝ} {c : ℝ} :
    IsTwiceLeast (fun k => p k - c) ↔ IsTwiceLeast p := by
  simp only [IsTwiceLeast, sub_left_inj, sub_le_sub_iff_right]

/-- The order of the coordinates does not matter. -/
theorem isTwiceLeast_permBlock_iff (σ : Equiv.Perm (Fin 4)) (q : Block) :
    IsTwiceLeast (permBlock σ q).1 ↔ IsTwiceLeast q.1 := by
  refine ⟨fun h => ?_, fun h => isTwiceLeast_permBlock h σ⟩
  have h1 : permBlock σ.symm (permBlock σ q) = q := by
    refine Subtype.ext (funext fun k => ?_)
    simp [permBlock]
  exact h1 ▸ isTwiceLeast_permBlock h σ.symm

/-- The model of a triple line: the least of three numbers is attained twice. -/
theorem mem_edge_iff_isTwiceLeast {y : Fin 3 → ℝ} :
    y ∈ LocalModel.edge.carrier ↔ IsTwiceLeast ![y 1, y 2, 0] := by
  have h0 : low ![y 1, y 2, 0] = min (min (y 1) (y 2)) 0 := by
    refine le_antisymm (le_min (le_min ?_ ?_) ?_) (le_low_iff.2 fun k => ?_)
    · exact low_le ![y 1, y 2, 0] 0
    · exact low_le ![y 1, y 2, 0] 1
    · exact low_le ![y 1, y 2, 0] 2
    · fin_cases k <;> simp
  rw [mem_edge_iff, isTwiceLeast_iff, h0]
  constructor
  · intro h
    obtain ⟨k, l, hkl, hk, hl⟩ : ∃ k l, k ≠ l ∧ edgeCoord y k = 0 ∧ edgeCoord y l = 0 := by
      rcases h.2 0 1 (by decide) with h0 | h0
      · rcases h.2 1 2 (by decide) with h1 | h1
        exacts [⟨0, 1, by decide, h0, h1⟩, ⟨0, 2, by decide, h0, h1⟩]
      · rcases h.2 0 2 (by decide) with h1 | h1
        exacts [⟨0, 1, by decide, h1, h0⟩, ⟨1, 2, by decide, h0, h1⟩]
    exact ⟨k, l, hkl, sub_eq_zero.1 hk, sub_eq_zero.1 hl⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    refine ⟨edgeCoord_nonneg y, fun k l hkl => ?_⟩
    have h : k = i ∨ k = j ∨ l = i ∨ l = j := by
      clear hi hj
      revert i j k l
      decide
    rcases h with rfl | rfl | rfl | rfl
    exacts [.inl (sub_eq_zero.2 hi), .inl (sub_eq_zero.2 hj), .inr (sub_eq_zero.2 hi),
      .inr (sub_eq_zero.2 hj)]

/-- The model of a vertex: the least of the four forms is attained twice. -/
theorem mem_vertex_iff_isTwiceLeast {y : Fin 3 → ℝ} :
    y ∈ LocalModel.vertex.carrier ↔ IsTwiceLeast (vertexForm y) := by
  have h0 : low (vertexForm y) = vertexMin y := by
    refine le_antisymm ?_ (le_low_iff.2 (vertexMin_le y))
    exact le_min (le_min (low_le _ 0) (low_le _ 1)) (le_min (low_le _ 2) (low_le _ 3))
  rw [mem_vertex_iff, isTwiceLeast_iff, h0, IsSectorVector, and_iff_right (vertexCoord_nonneg y)]
  simp only [vertexCoord, sub_eq_zero]

/-- In the half space the polyhedron is the model of a triple line. -/
theorem toHalfSpace_mem_flatCarrier_iff (m : Wedge) :
    Wedge.toHalfSpace m ∈ LocalModel.edge.flatCarrier 0 ↔ m.1.2 = 0 ∧ IsTwiceLeast m.1.1 := by
  refine and_comm.trans (and_congr_right fun _ => mem_edge_iff_isTwiceLeast.trans
    (.trans (iff_of_eq (congrArg IsTwiceLeast (funext fun k => ?_)))
      (isTwiceLeast_sub_iff (c := m.1.1 2))))
  fin_cases k
  exacts [rfl, rfl, (sub_self (m.1.1 2)).symm]

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The coordinates of a thick block are continuous. -/
private theorem continuous_thick_coord (j : Fin 4) :
    Continuous fun x : ThickBlock => x.1.1.1 j :=
  (continuous_apply j).comp
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))

/-- The belt is an open part of the wedge. -/
private theorem isOpenEmbedding_belt : IsOpenEmbedding fun m : Belt => m.1 := by
  have h (p : Wedge → Prop) (hp : IsOpen {m | p m}) :
      IsOpenEmbedding (Subtype.val : Subtype p → Wedge) :=
    ⟨.subtypeVal, by rwa [Subtype.range_coe_subtype]⟩
  refine h _ ?_
  first
  | exact isOpen_Ioo.preimage Wedge.continuous_sum
  | exact (isOpen_lt continuous_const Wedge.continuous_sum).inter
      (isOpen_lt Wedge.continuous_sum continuous_const)
  | exact (isOpen_lt Wedge.continuous_sum continuous_const).inter
      (isOpen_lt continuous_const Wedge.continuous_sum)

/-- The charts away from the middle of a thick block. -/
theorem exists_chart_flat_side {v : Fin g} {i : Fin 4} {x : ThickBlock}
    (hx : ∀ j, x.1.1.1 j < 2 / 3) (hi : low x.1.1.1 < x.1.1.1 i) :
    ∃ e : OpenPartialHomeomorph D.Thickening (EuclideanHalfSpace 4),
      Quot.mk D.ThickGlued (v, x) ∈ e.source ∧
        ∀ y ∈ e.source, e y ∈ LocalModel.edge.flatCarrier 0 ↔ y ∈ D.polyhedron := by
  let U : Set ThickBlock := {x | (∀ j, x.1.1.1 j < 2 / 3) ∧ low x.1.1.1 < x.1.1.1 i}
  have hlow : Continuous fun x : ThickBlock => low x.1.1.1 :=
    continuous_low.comp (continuous_pi continuous_thick_coord)
  have hU : IsOpen U := by
    simp only [U, ofPred_and, ofPred_forall]
    exact (isOpen_iInter_of_finite fun j => isOpen_lt (continuous_thick_coord j)
      continuous_const).inter (isOpen_lt hlow (continuous_thick_coord i))
  have hUs : U ⊆ side i := fun x hx => ⟨hx.1, (le_low_iff.2 x.2).trans_lt hx.2⟩
  have hd : IsOpenEmbedding fun x : U => Wedge.ofThick i x.1 :=
    (isOpenEmbedding_ofThick i).comp ⟨.inclusion hUs, by
      rw [range_inclusion]
      exact hU.preimage continuous_subtype_val⟩
  exact exists_chart_of_isOpenEmbedding (D.isOpenEmbedding_inner v hU fun _ hx => hx.1)
    (Wedge.toHalfSpace.isOpenEmbedding.comp hd)
    (fun m => (toHalfSpace_mem_flatCarrier_iff _).trans ((and_congr_right fun _ =>
      isTwiceLeast_succAbove_iff m.2.2).trans (D.mk_mem_polyhedron_iff (v, m.1)).symm))
    ⟨x, hx, hi⟩

/-- The polyhedron near a facet. -/
theorem cornerPoint_mem_iff (i : Fin 4) (m : Belt.upper) :
    (cornerPoint i m).1.2 = 0 ∧ IsTwiceLeast (cornerPoint i m).1.1.1 ↔
      m.1.1.1.2 = 0 ∧ IsTwiceLeast m.1.1.1.1 := by
  have h1 := half_lt_cornerPoint i m
  have h2 : low (cornerPoint i m).1.1.1 < (cornerPoint i m).1.1.1 i := by
    refine lt_of_le_of_lt (low_le _ (i.succAbove 0)) (lt_of_not_ge fun h3 => ?_)
    exact Fin.succAbove_ne i 0 (eq_of_half_lt (cornerPoint i m).1.1 (h1.trans_le h3) h1)
  rw [← isTwiceLeast_succAbove_iff h2]
  have h3 := ofThick_cornerPoint i m
  exact iff_of_eq (congrArg (fun n : Wedge => n.1.2 = 0 ∧ IsTwiceLeast n.1.1) h3)

/-- The polyhedron in a collar. -/
theorem collar_mem_polyhedron_iff (e : Fin g × Fin 4) (m : Belt) :
    D.collar e m ∈ D.polyhedron ↔ m.1.1.2 = 0 ∧ IsTwiceLeast m.1.1.1 := by
  rcases le_total (1 / 3) m.1.sum with h | h
  · have h1 : D.collar e m = Quot.mk D.ThickGlued (e.1, cornerPoint e.2 ⟨m, h⟩) := dif_pos h
    rw [h1]
    exact (D.mk_mem_polyhedron_iff _).trans (cornerPoint_mem_iff e.2 ⟨m, h⟩)
  · rw [D.collar_of_le e ⟨m, h⟩]
    have h0 := m.sum_pos
    have hc : 0 < (9 * m.1.sum ^ 2)⁻¹ := by positivity
    refine (D.mk_mem_polyhedron_iff _).trans ((and_congr ?_ (isTwiceLeast_permBlock_iff _ _)).trans
      ((cornerPoint_mem_iff e.2 (Belt.reflectHomeo ⟨m, h⟩)).trans (and_congr ?_
        (isTwiceLeast_mul_iff hc))))
    · rw [← abs_eq_zero, ← abs_eq_zero (a := (cornerPoint _ _).1.2)]
      exact iff_of_eq (congrArg (· = 0) (D.abs_flipHeight _ _))
    · exact mul_eq_zero.trans (or_iff_right hc.ne')

/-- The charts at the facets. -/
theorem exists_chart_flat_collar (e : Fin g × Fin 4) (m : Belt) :
    ∃ f : OpenPartialHomeomorph D.Thickening (EuclideanHalfSpace 4),
      D.collar e m ∈ f.source ∧
        ∀ y ∈ f.source, f y ∈ LocalModel.edge.flatCarrier 0 ↔ y ∈ D.polyhedron :=
  exists_chart_of_isOpenEmbedding (D.isOpenEmbedding_collar e)
    (Wedge.toHalfSpace.isOpenEmbedding.comp isOpenEmbedding_belt) (fun m =>
      (toHalfSpace_mem_flatCarrier_iff _).trans (D.collar_mem_polyhedron_iff e m).symm) m

/-- A point of a thick block in the coordinates of the model of a vertex, and its height. -/
def centreCoord (x : ThickBlock) : EuclideanHalfSpace 4 :=
  ⟨WithLp.toLp 2 ![vertexPoint x.1.1.1 0 + 2, vertexPoint x.1.1.1 1, vertexPoint x.1.1.1 2, x.1.2],
    by
      have h := x.1.1.2.1
      show 0 ≤ x.1.1.1 0 + x.1.1.1 1 - x.1.1.1 2 - x.1.1.1 3 + 2
      linarith [(h 0).1, (h 1).1, (h 2).2, (h 3).2]⟩

/-- The barycentric coordinates of a point with given coordinates in the model of a vertex. -/
def centreForm (y : EuclideanHalfSpace 4) (j : Fin 4) : ℝ :=
  vertexForm ![y.1 0 - 2, y.1 1, y.1 2] j + 1 / 4

/-- They are the coordinates of the block. -/
theorem centreForm_centreCoord (x : ThickBlock) : centreForm (centreCoord x) = x.1.1.1 := by
  funext j
  have h : ![(centreCoord x).1 0 - 2, (centreCoord x).1 1, (centreCoord x).1 2] =
      vertexPoint x.1.1.1 := by
    funext k
    fin_cases k <;> simp [centreCoord]
  rw [centreForm, h, vertexForm_vertexPoint, x.1.1.2.2]
  ring

/-- Around the middle of a thick block the polyhedron is the model of a vertex. -/
theorem centreCoord_mem_flatCarrier_iff (x : ThickBlock) :
    centreCoord x ∈ LocalModel.vertex.flatCarrier 2 ↔ x.1.2 = 0 ∧ IsTwiceLeast x.1.1.1 := by
  refine and_comm.trans (and_congr_right fun _ => mem_vertex_iff_isTwiceLeast.trans ?_)
  rw [← isTwiceLeast_sub_iff (p := x.1.1.1) (c := 1 / 4)]
  refine iff_of_eq (congrArg IsTwiceLeast (funext fun k => ?_))
  rw [← centreForm_centreCoord x, centreForm, add_sub_cancel_right]

/-- The charts at the middle of a thick block. -/
theorem exists_chart_flat_centre {v : Fin g} {x : ThickBlock} (hx : ∀ j, x.1.1.1 j < 2 / 3)
    (ht : |x.1.2| < low x.1.1.1) :
    ∃ e : OpenPartialHomeomorph D.Thickening (EuclideanHalfSpace 4),
      Quot.mk D.ThickGlued (v, x) ∈ e.source ∧
        ∀ y ∈ e.source, e y ∈ LocalModel.vertex.flatCarrier 2 ↔ y ∈ D.polyhedron := by
  let U : Set ThickBlock := {x | (∀ j, x.1.1.1 j < 2 / 3) ∧ |x.1.2| < low x.1.1.1}
  have hheight : Continuous fun x : ThickBlock => x.1.2 :=
    continuous_snd.comp continuous_subtype_val
  have hlow : Continuous fun x : ThickBlock => low x.1.1.1 :=
    continuous_low.comp (continuous_pi continuous_thick_coord)
  have hU : IsOpen U := by
    simp only [U, ofPred_and, ofPred_forall]
    exact (isOpen_iInter_of_finite fun j => isOpen_lt (continuous_thick_coord j)
      continuous_const).inter (isOpen_lt hheight.abs hlow)
  have hpoint (k : Fin 3) : Continuous fun x : ThickBlock => vertexPoint x.1.1.1 k :=
    (continuous_apply k).comp (continuous_vertexPoint.comp (continuous_pi continuous_thick_coord))
  have hcoord : Continuous centreCoord := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)) _
    fin_cases k
    exacts [(hpoint 0).add continuous_const, hpoint 1, hpoint 2, hheight]
  have hy (k : Fin 4) : Continuous fun y : EuclideanHalfSpace 4 => y.1 k :=
    (PiLp.continuous_apply 2 _ k).comp continuous_subtype_val
  have hform : Continuous centreForm := by
    refine continuous_pi fun j => ((continuous_vertexForm j).comp (continuous_pi fun k => ?_)).add
      continuous_const
    fin_cases k
    exacts [(hy 0).sub continuous_const, hy 1, hy 2]
  have hd : IsOpenEmbedding fun x : U => centreCoord x.1 := by
    refine ⟨.of_comp (g := fun y => (centreForm y, y.1 3)) (hcoord.comp continuous_subtype_val)
      (hform.prodMk (hy 3)) ?_, ?_⟩
    · have h0 : IsEmbedding fun x : ThickBlock => (x.1.1.1, x.1.2) :=
        (IsEmbedding.subtypeVal.prodMap .id).comp .subtypeVal
      have h : IsEmbedding fun x : U => (x.1.1.1.1, x.1.1.2) := h0.comp .subtypeVal
      convert h using 2 with x
      exact Prod.ext (centreForm_centreCoord x.1) rfl
    · have : range (fun x : U => centreCoord x.1) =
          {y | |y.1 3| < low (centreForm y) ∧ ∀ j, centreForm y j < 2 / 3} := by
        ext y
        constructor
        · rintro ⟨x, rfl⟩
          show |x.1.1.2| < low (centreForm (centreCoord x.1)) ∧
            ∀ j, centreForm (centreCoord x.1) j < 2 / 3
          rw [centreForm_centreCoord]
          exact ⟨x.2.2, x.2.1⟩
        · rintro ⟨h1, h2⟩
          have h3 (j : Fin 4) : |y.1 3| ≤ centreForm y j := h1.le.trans (low_le _ j)
          have h4 : ∑ j, centreForm y j = 1 := by
            simp only [centreForm, vertexForm, Fin.sum_univ_four, Matrix.cons_val]
            ring
          refine ⟨⟨⟨(⟨centreForm y, fun j => ⟨(abs_nonneg _).trans (h3 j), (h2 j).le⟩, h4⟩,
            y.1 3), h3⟩, h2, h1⟩, Subtype.ext (PiLp.ext fun k => ?_)⟩
          fin_cases k
          · show vertexPoint (centreForm y) 0 + 2 = y.1 0
            simp only [vertexPoint, centreForm, vertexForm, Matrix.cons_val]
            ring
          · show vertexPoint (centreForm y) 1 = y.1 1
            simp only [vertexPoint, centreForm, vertexForm, Matrix.cons_val]
            ring
          · show vertexPoint (centreForm y) 2 = y.1 2
            simp only [vertexPoint, centreForm, vertexForm, Matrix.cons_val]
            ring
          · rfl
      rw [this]
      simp only [ofPred_and, ofPred_forall]
      exact (isOpen_lt (hy 3).abs (continuous_low.comp hform)).inter
        (isOpen_iInter_of_finite fun j => isOpen_lt ((continuous_apply j).comp hform)
          continuous_const)
  exact exists_chart_of_isOpenEmbedding (D.isOpenEmbedding_inner v hU fun _ hx => hx.1) hd
    (fun m => (centreCoord_mem_flatCarrier_iff m.1).trans (D.mk_mem_polyhedron_iff (v, m.1)).symm)
    ⟨x, hx, ht⟩

/-- **The polyhedron is locally flat**: in a chart at each of its points it is a local model in a
hyperplane. -/
theorem exists_chart_flat {x : D.Thickening} (hx : x ∈ D.polyhedron) :
    ∃ (m : LocalModel) (c : ℝ) (e : OpenPartialHomeomorph D.Thickening (EuclideanHalfSpace 4)),
      x ∈ e.source ∧ ∀ y ∈ e.source, e y ∈ m.flatCarrier c ↔ y ∈ D.polyhedron := by
  obtain ⟨⟨v, x⟩, rfl⟩ := Quot.mk_surjective x
  by_cases h : ∃ i, 1 / 2 < x.1.1.1 i
  · obtain ⟨i, hi⟩ := h
    obtain ⟨m, rfl⟩ := (range_cornerPoint i).ge hi
    have h1 : D.collar (v, i) m = Quot.mk D.ThickGlued (v, cornerPoint i m) := dif_pos m.2
    rw [← h1]
    exact ⟨.edge, 0, D.exists_chart_flat_collar (v, i) m⟩
  · have hx' (j : Fin 4) : x.1.1.1 j < 2 / 3 :=
      lt_of_le_of_lt (not_lt.1 fun hj => h ⟨j, hj⟩) (by norm_num)
    by_cases hi : ∃ i, low x.1.1.1 < x.1.1.1 i
    · obtain ⟨i, hi⟩ := hi
      exact ⟨.edge, 0, D.exists_chart_flat_side hx' hi⟩
    · refine ⟨.vertex, 2, D.exists_chart_flat_centre hx' ?_⟩
      have h0 : x.1.2 = 0 := ((D.mk_mem_polyhedron_iff (v, x)).1 hx).1
      rw [h0, abs_zero]
      refine lt_of_not_ge fun hle => ?_
      have h1 : ∑ j, x.1.1.1 j ≤ 0 :=
        Finset.sum_nonpos fun j _ => (not_lt.1 fun hj => hi ⟨j, hj⟩).trans hle
      rw [x.1.1.2.2] at h1
      linarith

end FundamentalShadowLink
