import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.LayoutHeights
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.StripGerm
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.WhiteSurface

/-!
# The cells of a layout next to the steps of its routes

A point of a step is a visit of a crossing, the foot of an arm, a lattice point further along, or
an inner point of an arm or of a level step. Two segments that cover the link near such a point
point along the steps there, and next to a level step the white cells keep off the right.

## Main results

* `Canon.Flyping.exists_pos_smul_eq_sub`: the directions of two segments that cover the link.
* `Canon.UnorientedDiagram.Layout.IsValid.spot_cases`
* `Canon.UnorientedDiagram.Layout.IsValid.eventually_notMem_white`
-/

noncomputable section

namespace Canon.Flyping

open Filter
open scoped Topology

/-- From an inner point the two ends of a segment are not in one direction. -/
theorem sub_ne_smul_of_mem_openSegment {E : Type*} [AddCommGroup E] [Module ℝ E] {x u w : E}
    (huw : w ≠ u) (hx : x ∈ openSegment ℝ u w) {r : ℝ} (hr : 0 < r) :
    w - x ≠ r • (u - x) := by
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hx
  intro e
  obtain rfl : α = 1 - β := by linarith
  have : ((1 - β) + r * β) • (w - u) = 0 := by
    linear_combination (norm := module) e
  rcases smul_eq_zero.1 this with g | g
  exacts [(by nlinarith : (0 : ℝ) < (1 - β) + r * β).ne' g, huw (sub_eq_zero.1 g)]

/-- An inner point of a segment inside another is an inner point of that one. -/
theorem mem_openSegment_of_segment_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A B u w x : E} (hsub : segment ℝ u w ⊆ segment ℝ A B) (huw : u ≠ w)
    (hx : x ∈ openSegment ℝ u w) : x ∈ openSegment ℝ A B := by
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hx
  have hu := hsub (left_mem_segment ℝ u w)
  have hw := hsub (right_mem_segment ℝ u w)
  rw [segment_eq_image'] at hu hw
  obtain ⟨θ, hθ, rfl⟩ := hu
  obtain ⟨η, hη, rfl⟩ := hw
  have hne : θ ≠ η := fun e => huw (by rw [e])
  refine ⟨1 - (α * θ + β * η), α * θ + β * η, ?_, ?_, by ring, ?_⟩
  · rcases hne.lt_or_gt with g | g <;> nlinarith [hθ.1, hθ.2, hη.1, hη.2]
  · rcases hne.lt_or_gt with g | g <;> nlinarith [hθ.1, hθ.2, hη.1, hη.2]
  · obtain rfl : α = 1 - β := by linarith
    module

/-- If two segments from a point hold the points near it of a set that holds two segments in
other directions, then they point in these two directions. -/
theorem exists_pos_smul_eq_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    {x a b u w : E} (hP : ∀ᶠ y in 𝓝 x, y ∈ P ↔ y ∈ segment ℝ x a ∨ y ∈ segment ℝ x b)
    (hu : segment ℝ x u ⊆ P) (hw : segment ℝ x w ⊆ P) (hu0 : u ≠ x) (hw0 : w ≠ x)
    (huw : ∀ r : ℝ, 0 < r → w - x ≠ r • (u - x)) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ (a - x = s • (u - x) ∧ b - x = t • (w - x) ∨
      a - x = s • (w - x) ∧ b - x = t • (u - x)) := by
  have key : ∀ v, v ≠ x → segment ℝ x v ⊆ P →
      ∃ s : ℝ, 0 < s ∧ (a - x = s • (v - x) ∨ b - x = s • (v - x)) := fun v hv hvP => by
    obtain ⟨e, he, he0, he1⟩ := ((eventually_nhdsGT_add_smul hP (v - x)).and
      (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    have hmem : x + e • (v - x) ∈ P :=
      hvP (by rw [segment_eq_image']; exact ⟨e, ⟨he0.le, he1.le⟩, rfl⟩)
    have scale : ∀ y, x + e • (v - x) ∈ segment ℝ x y →
        ∃ s : ℝ, 0 < s ∧ y - x = s • (v - x) := fun y hy => by
      rw [segment_eq_image'] at hy
      obtain ⟨θ, hθ, hθy⟩ := hy
      have h' : θ • (y - x) = e • (v - x) := add_left_cancel hθy
      have hθ0 : 0 < θ := hθ.1.lt_of_ne fun g => by
        rw [← g, zero_smul, eq_comm, smul_eq_zero, sub_eq_zero] at h'
        exact h'.elim he0.ne' hv
      exact ⟨e / θ, div_pos he0 hθ0, by
        rw [div_eq_inv_mul, mul_smul, ← h', inv_smul_smul₀ hθ0.ne']⟩
    rcases he.1 hmem with g | g <;> obtain ⟨s, hs, g⟩ := scale _ g
    exacts [⟨s, hs, .inl g⟩, ⟨s, hs, .inr g⟩]
  obtain ⟨s, hs, hs'⟩ := key u hu0 hu
  obtain ⟨t, ht, ht'⟩ := key w hw0 hw
  have apart : ∀ y, y - x = s • (u - x) → y - x ≠ t • (w - x) := fun y h h' =>
    huw (t⁻¹ * s) (by positivity) (by rw [mul_smul, ← h, h', inv_smul_smul₀ ht.ne'])
  rcases hs' with g | g <;> rcases ht' with g' | g'
  exacts [absurd g' (apart _ g), ⟨s, t, hs, ht, .inl ⟨g, g'⟩⟩, ⟨t, s, ht, hs, .inr ⟨g', g⟩⟩,
    absurd g' (apart _ g)]

namespace FrameCells

/-- The link lies in the cells. -/
theorem linkSet_subset_space {C : Type*} {F : Frame C} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [DecidableEq E] (S : FrameCells F E) : S.linkSet ⊆ S.space := fun z hz => by
  obtain ⟨k, e, he, hze⟩ : ∃ k, ∃ e ∈ chainEdges (S.link k) (S.linkLength k),
      z ∈ convexHull ℝ (e : Set E) := by simpa [linkSet] using hz
  obtain ⟨t, ht⟩ := Finset.card_pos.1 ((S.card_white_link k e he).symm ▸ Nat.one_pos)
  exact Set.mem_iUnion₂.2 ⟨t, (S.mem_triangles t).2 (.inl ⟨_, (Finset.mem_filter.1 ht).1⟩),
    convexHull_mono (Finset.coe_subset.2 (Finset.mem_filter.1 ht).2) hze⟩

end FrameCells

end Canon.Flyping

namespace Canon.UnorientedDiagram.Layout

open Finset Canon Canon.Flyping PLDisc Filter
open scoped Topology

private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {D : UnorientedDiagram} {P : D.Layout}

/-- The end of a slot and that of the slot straight across are one point. -/
theorem endSpot_opposite (x : Fin D.numCrossings × Fin 4) :
    endSpot (D.opposite x) = endSpot x := by
  obtain ⟨c, s⟩ := x
  fin_cases s <;> simp [endSpot, UnorientedDiagram.opposite]

/-- A coordinate at a lattice point is affine. -/
theorem exists_latticeForm (v : ℤ × ℤ) (d : Fin 4) : ∃ l : Space →ᴬ[ℝ] ℝ,
    (∀ X, l X = latticeCoord v d X) ∧ ∀ w, l.contLinear w = latticeCoord 0 d w := by
  refine ⟨(((axisVector d).1 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
      ((axisVector d).2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ _ (-((axisVector d).1 * (v.1 : ℝ) + (axisVector d).2 * v.2)),
    fun X => ?_, fun w => ?_⟩ <;> simp [latticeCoord] <;> ring

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- A step of a route is no point, and runs level in the direction of the step. -/
theorem coord_step_sub {x : Fin D.numCrossings × Fin 4} {a : ℕ} (ha : a < P.routeLength x) :
    (P.spotPoint (P.routeSpot x (a + 1)) - P.spotPoint (P.routeSpot x a)) 0 =
        (axisVector (P.routeStep x a)).1 ∧
      (P.spotPoint (P.routeSpot x (a + 1)) - P.spotPoint (P.routeSpot x a)) 1 =
        (axisVector (P.routeStep x a)).2 := by
  have hc : ∀ j ≤ P.routeLength x, P.spotPoint (P.routeSpot x j) 0 = (P.routePoint x j).1 ∧
      P.spotPoint (P.routeSpot x j) 1 = (P.routePoint x j).2 := fun j hj => by
    rcases hj.eq_or_lt with rfl | hj'
    · rw [← hP.routeSpot_edge le_rfl, Nat.sub_self, show P.routeSpot (D.edge x) 0 =
        endSpot (D.edge x) from if_pos rfl]
      have := hP.routePoint_edge x (Nat.zero_le (P.routeLength x))
      rw [Nat.sub_zero, IsValid.routePoint_zero] at this
      rw [← this]
      exact ⟨(coord_endSpot _).1, (coord_endSpot _).2.1⟩
    · rcases j.eq_zero_or_pos with rfl | h0
      · rw [show P.routeSpot x 0 = endSpot x from if_pos rfl, IsValid.routePoint_zero]
        exact ⟨(coord_endSpot _).1, (coord_endSpot _).2.1⟩
      · exact ⟨(coord_routeSpot h0 hj').1, (coord_routeSpot h0 hj').2.1⟩
  obtain ⟨a0, a1⟩ := hc a ha.le
  obtain ⟨b0, b1⟩ := hc (a + 1) ha
  simp [a0, a1, b0, b1, routePoint_succ ha]

/-- A step of a route has two ends. -/
theorem spotPoint_succ_ne {x : Fin D.numCrossings × Fin 4} {a : ℕ} (ha : a < P.routeLength x) :
    P.spotPoint (P.routeSpot x (a + 1)) ≠ P.spotPoint (P.routeSpot x a) := fun e => by
  obtain ⟨h0, h1⟩ := hP.coord_step_sub ha
  rw [e, sub_self] at h0 h1
  generalize P.routeStep x a = d at h0 h1
  fin_cases d <;> simp [axisVector] at h0 h1

/-- At a lattice point of a route the two steps do not point one way. -/
theorem step_sub_ne_smul {x : Fin D.numCrossings × Fin 4} {a : ℕ} (h0 : 0 < a)
    (ha : a < P.routeLength x) {r : ℝ} (hr : 0 < r) :
    P.spotPoint (P.routeSpot x (a + 1)) - P.spotPoint (P.routeSpot x a) ≠
      r • (P.spotPoint (P.routeSpot x (a - 1)) - P.spotPoint (P.routeSpot x a)) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  obtain ⟨u0, u1⟩ := hP.coord_step_sub (x := x) (a := b) (by omega)
  obtain ⟨w0, w1⟩ := hP.coord_step_sub ha
  have hne := (hP.routePoint_ne h0 ha).2
  rw [Nat.add_sub_cancel] at hne ⊢
  intro e
  rw [e] at w0 w1
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at u0 u1 w0 w1
  have e0 : ((axisVector (P.routeStep x (b + 1))).1 : ℝ) =
      -(r * (axisVector (P.routeStep x b)).1) := by rw [← w0, ← u0]; ring
  have e1 : ((axisVector (P.routeStep x (b + 1))).2 : ℝ) =
      -(r * (axisVector (P.routeStep x b)).2) := by rw [← w1, ← u1]; ring
  generalize P.routeStep x (b + 1) = d at hne e0 e1
  generalize P.routeStep x b = d' at hne e0 e1
  fin_cases d <;> fin_cases d' <;> simp [axisVector] at hne e0 e1 <;> linarith

/-- At a crossing the two arms of a strand do not point one way. -/
theorem arm_sub_ne_smul (x : Fin D.numCrossings × Fin 4) (r : ℝ) :
    P.spotPoint (P.routeSpot (D.opposite x) 1) - P.spotPoint (endSpot x) ≠
      r • (P.spotPoint (P.routeSpot x 1) - P.spotPoint (endSpot x)) := by
  intro e
  obtain ⟨a0, a1, -⟩ := hP.armForm_ends x
  obtain ⟨-, -, b2, b3⟩ := hP.armForm_ends (D.opposite x)
  have h1 := congrArg (fun w => (P.armForm x).contLinear w) e
  simp only [map_smul, smul_eq_mul] at h1
  have hopp : D.opposite (D.opposite x) = x := by
    obtain ⟨c, s⟩ := x
    fin_cases s <;> simp [UnorientedDiagram.opposite]
  rw [hopp] at b2
  rw [show P.routeSpot x 0 = endSpot x from if_pos rfl] at a0
  rw [affine_contLinear_sub, affine_contLinear_sub, a0, a1, b2] at h1
  linarith

/-- The steps of the routes are in the link. -/
theorem segment_subset_linkSet (h : D.IsAlternating) (hsph : (Frame.ofDiagram h).IsSpherical)
    (hred : (Frame.ofDiagram h).IsReduced) {x : Fin D.numCrossings × Fin 4} {a : ℕ}
    (ha : a < P.routeLength x) :
    segment ℝ (P.spotPoint (P.routeSpot x a)) (P.spotPoint (P.routeSpot x (a + 1))) ⊆
      (hP.layoutCells h hsph hred).linkSet := fun y hy => by
  rw [hP.linkSet_layoutCells h hsph hred]
  exact Set.mem_iUnion.2 ⟨x, Set.mem_biUnion (Set.mem_Iio.2 ha) hy⟩

/-- **The points of the steps.** A point of a step is a visit, a foot, an inner lattice point, an
inner point of an arm or of a level step. -/
theorem spot_cases {x : Fin D.numCrossings × Fin 4} {a : ℕ} (ha : a < P.routeLength x)
    {X : Space}
    (hX : X ∈ segment ℝ (P.spotPoint (P.routeSpot x a)) (P.spotPoint (P.routeSpot x (a + 1)))) :
    (∃ y, X = P.spotPoint (endSpot y)) ∨ (∃ y, X = P.spotPoint (P.routeSpot y 1)) ∨
      (∃ y b, 1 < b ∧ b + 1 < P.routeLength y ∧ X = P.spotPoint (P.routeSpot y b)) ∨
      (∃ y, X ∈ openSegment ℝ (P.spotPoint (P.routeSpot y 0)) (P.spotPoint (P.routeSpot y 1))) ∨
      ∃ y b, 0 < b ∧ b + 1 < P.routeLength y ∧
        X ∈ openSegment ℝ (P.spotPoint (P.routeSpot y b))
          (P.spotPoint (P.routeSpot y (b + 1))) := by
  have hend : ∀ b ≤ P.routeLength x, X = P.spotPoint (P.routeSpot x b) →
      (∃ y, X = P.spotPoint (endSpot y)) ∨ (∃ y, X = P.spotPoint (P.routeSpot y 1)) ∨
      ∃ y b, 1 < b ∧ b + 1 < P.routeLength y ∧ X = P.spotPoint (P.routeSpot y b) := by
    intro b hb hXb
    rcases (show b = 0 ∨ b = 1 ∨ b = P.routeLength x ∨ b + 1 = P.routeLength x ∨
      (1 < b ∧ b + 1 < P.routeLength x) by omega) with rfl | rfl | rfl | hb' | hb'
    · exact .inl ⟨x, hXb.trans (congrArg _ (if_pos rfl))⟩
    · exact .inr (.inl ⟨x, hXb⟩)
    · rw [← hP.routeSpot_edge le_rfl, Nat.sub_self] at hXb
      exact .inl ⟨D.edge x, hXb.trans (congrArg _ (if_pos rfl))⟩
    · rw [← hP.routeSpot_edge hb, show P.routeLength x - b = 1 by omega] at hXb
      exact .inr (.inl ⟨D.edge x, hXb⟩)
    · exact .inr (.inr ⟨x, b, hb'.1, hb'.2, hXb⟩)
  rcases eq_or_ne (P.spotPoint (P.routeSpot x a)) X with e | e
  · rcases hend a ha.le e.symm with g | g | g
    exacts [.inl g, .inr (.inl g), .inr (.inr (.inl g))]
  rcases eq_or_ne (P.spotPoint (P.routeSpot x (a + 1))) X with e' | e'
  · rcases hend (a + 1) ha e'.symm with g | g | g
    exacts [.inl g, .inr (.inl g), .inr (.inr (.inl g))]
  have hXo := mem_openSegment_of_ne_left_right e e' hX
  rcases (show a = 0 ∨ a + 1 = P.routeLength x ∨ (0 < a ∧ a + 1 < P.routeLength x) by omega)
    with rfl | hlast | hb
  · exact .inr (.inr (.inr (.inl ⟨x, hXo⟩)))
  · refine .inr (.inr (.inr (.inl ⟨D.edge x, ?_⟩)))
    rwa [openSegment_symm, ← hP.routeSpot_edge ha.le, ← hP.routeSpot_edge hlast.le,
      show P.routeLength x - a = 1 by omega,
      show P.routeLength x - (a + 1) = 0 by omega] at hXo
  · exact .inr (.inr (.inr (.inr ⟨x, a, hb.1, hb.2, hXo⟩)))

variable (h : D.IsAlternating) (hsph : (Frame.ofDiagram h).IsSpherical)
  (hred : (Frame.ofDiagram h).IsReduced)
include hsph hred

/-- **The white cells keep off the right of a level step.** -/
theorem eventually_notMem_white (K : Fin D.numCrossings × Bool) {a : ℕ} (h1 : 0 < a)
    (h2 : a + 1 < P.routeLength (Frame.overSlot K)) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ X in 𝓝 ((1 - r) • P.spotPoint (P.routeSpot (Frame.overSlot K) a) +
        r • P.spotPoint (P.routeSpot (Frame.overSlot K) (a + 1))),
      X 2 = 0 → latticeCoord (P.routePoint (Frame.overSlot K) a)
          (P.routeStep (Frame.overSlot K) a + 1) X < 0 →
        X ∉ ⋃ t ∈ (hP.layoutCells h hsph hred).whiteTriangles, convexHull ℝ (t : Set Space) := by
  classical
  have hf := hP.eventually_flat_step h hsph hred K h1 h2 hr
  refine hf.eventually_nhds.mono fun X hX hz hy hXW => ?_
  obtain ⟨t, ht, hXt⟩ := Set.mem_iUnion₂.1 hXW
  obtain ⟨k, hk⟩ := FrameCells.mem_whiteTriangles.1 ht
  set S := hP.layoutCells h hsph hred
  have htS : t ∈ S.triangles := (S.mem_triangles t).2 (.inl ⟨k, hk⟩)
  -- inner points of the triangle near `X` are on the right as well
  obtain ⟨m, hm⟩ := openFace_nonempty (s := t) (Finset.coe_nonempty.1
    (convexHull_nonempty_iff.1 ⟨X, hXt⟩))
  have hopen : ∀ e : ℝ, 0 < e → e ≤ 1 → X + e • (m - X) ∈ openFace t := by
    intro e he he1
    obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hXt
    obtain ⟨f, hf, hf1, rfl⟩ := hm
    refine ⟨fun u => (1 - e) * w u + e * f u, fun u hu => ?_, ?_, ?_⟩
    · nlinarith [hw u hu, hf u hu]
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw1, hf1]
    · simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
      module
  have hlc : Continuous fun Y : Space => latticeCoord (P.routePoint (Frame.overSlot K) a)
      (P.routeStep (Frame.overSlot K) a + 1) Y := continuous_latticeCoord _ _
  obtain ⟨e, ⟨hY, hYy⟩, he0, he1⟩ := ((eventually_nhdsGT_add_smul
    (hX.and ((hlc.tendsto X).eventually_lt_const hy)) (m - X)).and
      (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have hYo := hopen e he0 he1.le
  have hY0 : (X + e • (m - X)) 2 = 0 :=
    hY.1.1 ⟨t, htS, openFace_subset_convexHull _ hYo⟩
  obtain ⟨τ, hτ, hYτ⟩ := hY.2.2 hY0 hYy.le
  have hτS : τ ∈ S.triangles := (S.mem_triangles τ).2 (.inr ⟨K, hτ⟩)
  have hsub : t ⊆ t ∩ τ := by
    have hmem := S.isEmbedded.convexHull_inter t htS τ hτS
    simp only [Set.image_id] at hmem
    exact subset_of_mem_openFace (S.isEmbedded.affineIndependent t htS) subset_rfl
      Finset.inter_subset_left hYo (hmem ⟨openFace_subset_convexHull _ hYo, hYτ⟩)
  have : t = τ := Finset.eq_of_subset_of_card_le (hsub.trans Finset.inter_subset_right)
    (by rw [S.isEmbedded.card_eq t htS, S.isEmbedded.card_eq τ hτS])
  exact Finset.disjoint_left.1 (S.disjoint_white_black k K) hk (this ▸ hτ)

end IsValid

end Canon.UnorientedDiagram.Layout
