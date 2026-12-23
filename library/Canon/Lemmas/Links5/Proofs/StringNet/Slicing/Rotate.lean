/-
The picture of a star with its first leg at the last place.
-/
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Jordan.ConvexCrosscut
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.Cone
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.FromDrawn
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.Radial
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.Turned

/-!
# Rotated stars are pictured

A star in a convex piece of a disc is the picture of its vertex with the first leg at the last
place. A map of the square onto the piece that is linear on the segments from a point inside makes
the star one of the square. Two crosscuts, one after the other, then let the first leg turn over the
vertex and leave the other legs in their places.

## Main results

* `Links5.StringNet.exists_turnMap`: the map of the square that straightens the turning leg.
* `Links5.StringNet.isPictured_rotate`: the picture of a star with its first leg at the last place.
-/

open CategoryTheory MonoidalCategory Set Function Topology

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (Leg GraphData castLine rotateLine)
open BordismPresentation.StringNets (IsPiece IsCcwList cross ccw_of_cross isCompact_unitSquare
  isPiece_unitSquare interior_unitSquare lowerSide upperSide mem_segment_iff_exists)
open Canon (TangleEnd)
open Canon.StringNet (unitSquare openUnitSquare)

universe s v u

/-! ### The turn -/

/-- Two segments with a common end that meet there alone. -/
theorem isArc_segments {p q r : ℂ} (hpq : p ≠ q) (hqr : q ≠ r)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - s : ℝ) * p + (s : ℝ) * q = (1 - t : ℝ) * q + (t : ℝ) * r → s = 1) :
    Jordan.IsArc (segment ℝ p q ∪ segment ℝ q r) p r := by
  refine (Jordan.isArc_segment hpq).union (Jordan.isArc_segment hqr) (Subset.antisymm ?_ ?_)
  · rintro z ⟨hz, hz'⟩
    obtain ⟨s, hs, rfl⟩ := mem_segment_iff_exists.1 hz
    obtain ⟨t, ht, e⟩ := mem_segment_iff_exists.1 hz'
    simp [h s hs t ht e.symm]
  · rintro z rfl
    exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

/-- The segments from a point inside a convex plate to two points of the plate. -/
theorem segments_subset {A : Set ℂ} (hA : Convex ℝ A) {p q r : ℂ} (hp : p ∈ A) (hq : q ∈ interior A)
    (hr : r ∈ A) : segment ℝ p q ∪ segment ℝ q r ⊆ interior A ∪ {p, r} := by
  have key : ∀ p ∈ A, segment ℝ p q ⊆ insert p (interior A) := fun p hp => by
    rw [← insert_endpoints_openSegment]
    exact insert_subset_insert (insert_subset hq
      (hA.openSegment_closure_interior_subset_interior (subset_closure hp) hq))
  rw [segment_symm ℝ q r]
  rintro z (hz | hz)
  · exact (key p hp hz).elim (fun h => .inr (.inl h)) .inl
  · exact (key r hr hz).elim (fun h => .inr (.inr h)) .inl

/-- A homeomorphism that moves no point outside the open square is a map of the square. -/
theorem isPlateMap_of_fix {Φ : ℂ ≃ₜ ℂ} (h : ∀ z ∉ openUnitSquare, Φ z = z) :
    IsPlateMap Φ unitSquare unitSquare := by
  refine .of_fix_frontier isCompact_unitSquare Φ.continuous.continuousOn Φ.injective.injOn ?_
    fun z hz => h z fun hz' => hz.2 (interior_unitSquare.symm.subset hz')
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨z, hz, rfl⟩
    by_contra hn
    have := h (Φ z) fun h' => hn (BordismPresentation.StringNets.openUnitSquare_subset h')
    exact hn (by rwa [Φ.injective this])
  · refine ⟨Φ.symm z, ?_, Φ.apply_symm_apply z⟩
    by_contra hn
    have := h (Φ.symm z) fun h' => hn (BordismPresentation.StringNets.openUnitSquare_subset h')
    rw [Φ.apply_symm_apply] at this
    exact hn (this ▸ hz)

/-- The coordinates of the points of a segment. -/
theorem exists_coord {p q z : ℂ} (h : z ∈ segment ℝ p q) : ∃ t ∈ Icc (0 : ℝ) 1,
    z.re = (1 - t) * p.re + t * q.re ∧ z.im = (1 - t) * p.im + t * q.im := by
  obtain ⟨t, ht, rfl⟩ := mem_segment_iff_exists.1 h
  exact ⟨t, ht, by simp, by simp⟩

theorem mem_interior_left {z : ℂ} : z ∈ interior (unitSquare ∩ lowerSide 1 (1 / 2)) ↔
    z ∈ openUnitSquare ∧ z.re < 1 / 2 := by
  rw [interior_inter, BordismPresentation.StringNets.interior_lowerSide one_ne_zero]
  exact and_congr (Set.ext_iff.1 interior_unitSquare z) (by simp)

theorem mem_interior_right {z : ℂ} : z ∈ interior (unitSquare ∩ upperSide ⟨2, 1⟩ (13 / 8)) ↔
    z ∈ openUnitSquare ∧ 13 / 8 < 2 * z.re + z.im := by
  rw [interior_inter, BordismPresentation.StringNets.interior_upperSide
    (fun h => by simpa using congrArg Complex.re h)]
  exact and_congr (Set.ext_iff.1 interior_unitSquare z) (by simp [Complex.mul_re])

/-- The way from the vertex over a point on the left to the point above it. -/
theorem isArc_left {x y : ℝ} (hx : x < 1 / 2) :
    Jordan.IsArc (segment ℝ (⟨1 / 2, 5 / 8⟩ : ℂ) ⟨x, y⟩ ∪ segment ℝ ⟨x, y⟩ ⟨1 / 2, 13 / 16⟩)
      ⟨1 / 2, 5 / 8⟩ ⟨1 / 2, 13 / 16⟩ := by
  refine isArc_segments (fun h => hx.ne' (congrArg Complex.re h))
    (fun h => hx.ne (congrArg Complex.re h)) fun s hs t ht e => ?_
  obtain ⟨e1, e2⟩ := Complex.ext_iff.1 e
  simp at e1 e2
  have hst : s + t = 1 := by
    have : (s + t - 1) * (x - 1 / 2) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_right (by linarith)]
  obtain rfl : t = 1 - s := by linarith
  linarith

/-- The turn above the vertex, moved inside the left half of the square. -/
theorem exists_leftMap : ∃ Φ : ℂ ≃ₜ ℂ, (∀ z, ¬ (z ∈ openUnitSquare ∧ z.re < 1 / 2) → Φ z = z) ∧
    Φ '' (segment ℝ ⟨1 / 2, 5 / 8⟩ ⟨1 / 4, 1 / 4⟩ ∪ segment ℝ ⟨1 / 4, 1 / 4⟩ ⟨1 / 2, 13 / 16⟩) =
      segment ℝ ⟨1 / 2, 5 / 8⟩ ⟨15 / 32, 23 / 32⟩ ∪
        segment ℝ ⟨15 / 32, 23 / 32⟩ ⟨1 / 2, 13 / 16⟩ := by
  have hA := isPiece_unitSquare.inter_lowerSide 1 (1 / 2)
  have hp : ∀ y ∈ Icc (0 : ℝ) 1, (⟨1 / 2, y⟩ : ℂ) ∈ frontier (unitSquare ∩ lowerSide 1 (1 / 2)) :=
    fun y hy => BordismPresentation.StringNets.mem_frontier_inter_lowerSide one_ne_zero
      ⟨by norm_num, hy⟩ (by simp)
  have h1 := hp (5 / 8) (by norm_num)
  have h2 := hp (13 / 16) (by norm_num)
  have h3 : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), ∀ y ∈ Ioo (0 : ℝ) 1,
      segment ℝ (⟨1 / 2, 5 / 8⟩ : ℂ) ⟨x, y⟩ ∪ segment ℝ ⟨x, y⟩ ⟨1 / 2, 13 / 16⟩ ⊆
        interior (unitSquare ∩ lowerSide 1 (1 / 2)) ∪ {⟨1 / 2, 5 / 8⟩, ⟨1 / 2, 13 / 16⟩} :=
    fun x hx y hy => segments_subset hA.convex (hA.frontier_subset h1)
      (mem_interior_left.2 ⟨⟨⟨hx.1, by linarith [hx.2]⟩, hy⟩, hx.2⟩) (hA.frontier_subset h2)
  obtain ⟨Φ, hΦ, hΦL⟩ := Jordan.exists_homeomorph_crosscut_of_convex hA.convex hA.isCompact
    (isArc_left (by norm_num)) (isArc_left (by norm_num)) h1 h2
    (h3 (1 / 4) (by norm_num) (1 / 4) (by norm_num))
    (h3 (15 / 32) (by norm_num) (23 / 32) (by norm_num))
  exact ⟨Φ, fun z hz => hΦ z (mt mem_interior_left.1 hz), hΦL⟩

/-- The turn above the vertex, moved to a segment on the right. -/
theorem exists_rightMap :
    ∃ Φ : ℂ ≃ₜ ℂ, (∀ z, ¬ (z ∈ openUnitSquare ∧ 13 / 8 < 2 * z.re + z.im) → Φ z = z) ∧
      Φ '' (segment ℝ ⟨1 / 2, 5 / 8⟩ ⟨15 / 32, 23 / 32⟩ ∪
        segment ℝ ⟨15 / 32, 23 / 32⟩ ⟨1 / 2, 13 / 16⟩ ∪ segment ℝ ⟨1 / 2, 13 / 16⟩ ⟨7 / 8, 0⟩) =
          segment ℝ ⟨1 / 2, 5 / 8⟩ ⟨7 / 8, 0⟩ := by
  have hA := isPiece_unitSquare.inter_upperSide ⟨2, 1⟩ (13 / 8)
  have h1 : (⟨1 / 2, 5 / 8⟩ : ℂ) ∈ frontier (unitSquare ∩ upperSide ⟨2, 1⟩ (13 / 8)) :=
    BordismPresentation.StringNets.mem_frontier_inter_upperSide
      (fun h => by simpa using congrArg Complex.re h) ⟨by norm_num, by norm_num⟩
      (by norm_num [Complex.mul_re])
  have h2 : (⟨7 / 8, 0⟩ : ℂ) ∈ frontier (unitSquare ∩ upperSide ⟨2, 1⟩ (13 / 8)) :=
    BordismPresentation.StringNets.mem_frontier_inter
      (mem_frontier_column ⟨by norm_num, by norm_num⟩ (.inl rfl)) isPiece_unitSquare.isClosed
      (by norm_num [upperSide, Complex.mul_re])
  have hw : (⟨15 / 32, 23 / 32⟩ : ℂ) ∈ interior (unitSquare ∩ upperSide ⟨2, 1⟩ (13 / 8)) :=
    mem_interior_right.2 ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hc : (⟨1 / 2, 13 / 16⟩ : ℂ) ∈ interior (unitSquare ∩ upperSide ⟨2, 1⟩ (13 / 8)) :=
    mem_interior_right.2 ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  have h3 : (segment ℝ (⟨1 / 2, 5 / 8⟩ : ℂ) ⟨15 / 32, 23 / 32⟩ ∪
      segment ℝ ⟨15 / 32, 23 / 32⟩ ⟨1 / 2, 13 / 16⟩) ∩ segment ℝ ⟨1 / 2, 13 / 16⟩ ⟨7 / 8, 0⟩ =
        {⟨1 / 2, 13 / 16⟩} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2
      ⟨.inr (right_mem_segment ℝ _ _), left_mem_segment ℝ _ _⟩)
    rintro z ⟨hz, hz'⟩
    have hre : z.re ≤ 1 / 2 := by
      rcases hz with hz | hz
      · exact (convex_halfSpace_re_le (1 / 2)).segment_subset (by norm_num) (by norm_num) hz
      · exact (convex_halfSpace_re_le (1 / 2)).segment_subset (by norm_num) (by norm_num) hz
    obtain ⟨t, ht, e1, e2⟩ := exists_coord hz'
    obtain rfl : t = 0 := by linarith [ht.1]
    exact Complex.ext (by simpa using e1) (by simpa using e2)
  have h4 := segments_subset hA.convex (hA.frontier_subset h1) hw (interior_subset hc)
  have h5 := segments_subset hA.convex (hA.frontier_subset h1) hc (hA.frontier_subset h2)
  have h6 : segment ℝ (⟨1 / 2, 5 / 8⟩ : ℂ) ⟨7 / 8, 0⟩ ⊆
      interior (unitSquare ∩ upperSide ⟨2, 1⟩ (13 / 8)) ∪ {⟨1 / 2, 5 / 8⟩, ⟨7 / 8, 0⟩} := by
    intro z hz
    obtain ⟨t, ht, e1, e2⟩ := exists_coord hz
    rcases ht.1.eq_or_lt with rfl | h0
    · exact .inr (.inl (Complex.ext (by simpa using e1) (by simpa using e2)))
    rcases ht.2.eq_or_lt with rfl | h1
    · exact .inr (.inr (Complex.ext (by simpa using e1) (by simpa using e2)))
    · exact .inl (mem_interior_right.2 ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
        by linarith⟩)
  obtain ⟨Φ, hΦ, hΦL⟩ := Jordan.exists_homeomorph_crosscut_of_convex hA.convex hA.isCompact
    ((isArc_left (x := 15 / 32) (y := 23 / 32) (by norm_num)).union
      (Jordan.isArc_segment (by norm_num [Complex.ext_iff])) h3)
    (Jordan.isArc_segment (by norm_num [Complex.ext_iff])) h1 h2
    (union_subset (fun z hz => (h4 hz).elim .inl fun h => h.elim (fun h => .inr (.inl h))
      fun h => .inl (h ▸ hc)) (subset_union_right.trans h5)) h6
  exact ⟨Φ, fun z hz => hΦ z (mt mem_interior_right.1 hz), hΦL⟩

/-- **The turn straightened.** A map of the square that fixes the frontier and the legs that go
straight carries the turning leg to a segment. -/
theorem exists_turnMap : ∃ Θ : ℂ → ℂ, IsPlateMap Θ unitSquare unitSquare ∧
    (∀ z ∉ openUnitSquare, Θ z = z) ∧
    (∀ x ∈ Icc (1 / 2 : ℝ) (3 / 4), ∀ z ∈ segment ℝ (⟨1 / 2, 5 / 8⟩ : ℂ) ⟨x, 0⟩, Θ z = z) ∧
    Θ '' turn = segment ℝ ⟨1 / 2, 5 / 8⟩ ⟨7 / 8, 0⟩ := by
  obtain ⟨Φ, hΦ, hΦL⟩ := exists_leftMap
  obtain ⟨Ψ, hΨ, hΨL⟩ := exists_rightMap
  refine ⟨Ψ ∘ Φ, (isPlateMap_of_fix fun z hz => hΨ z fun h => hz h.1).comp
    (isPlateMap_of_fix fun z hz => hΦ z fun h => hz h.1), fun z hz => ?_, fun x hx z hz => ?_, ?_⟩
  · rw [Function.comp_apply, hΦ z fun h => hz h.1, hΨ z fun h => hz h.1]
  · obtain ⟨t, ht, e1, e2⟩ := exists_coord hz
    simp only at e1 e2
    rw [Function.comp_apply, hΦ z fun h => ?_, hΨ z fun h => ?_]
    · nlinarith [h.2, ht.1, mul_nonneg ht.1 (sub_nonneg.2 hx.2)]
    · nlinarith [h.2, mul_nonneg ht.1 (sub_nonneg.2 hx.1)]
  · have h : EqOn Φ id (segment ℝ ⟨1 / 2, 13 / 16⟩ ⟨7 / 8, 0⟩) := fun z hz => hΦ z fun h => by
      obtain ⟨t, ht, e1, -⟩ := exists_coord hz
      linarith [h.2, ht.1]
    rw [image_comp, turn, segment_symm ℝ (⟨1 / 2, 13 / 16⟩ : ℂ) ⟨1 / 4, 1 / 4⟩, image_union, hΦL,
      h.image_eq, image_id, hΨL]

/-! ### The parameter along a leg -/

/-- The place of a point on the segment from `z` to `y`. -/
def placeOn (z y w : ℂ) : ℝ :=
  ((w - z) / (y - z)).re

theorem placeOn_mix {z y : ℂ} (hzy : z ≠ y) (t : ℝ) :
    placeOn z y ((1 - t : ℝ) * z + (t : ℝ) * y) = t := by
  have h : ((1 - t : ℝ) : ℂ) * z + t * y - z = t * (y - z) := by
    push_cast
    ring
  rw [placeOn, h, mul_div_cancel_right₀ _ (sub_ne_zero.2 hzy.symm), Complex.ofReal_re]

theorem placeOn_mem {z y w : ℂ} (hzy : z ≠ y) (hw : w ∈ segment ℝ z y) :
    placeOn z y w ∈ Icc (0 : ℝ) 1 ∧ (1 - placeOn z y w : ℝ) * z + (placeOn z y w : ℝ) * y = w := by
  obtain ⟨t, ht, rfl⟩ := mem_segment_iff_exists.1 hw
  rw [placeOn_mix hzy]
  exact ⟨ht, rfl⟩

theorem injOn_placeOn {z y : ℂ} (hzy : z ≠ y) : InjOn (placeOn z y) (segment ℝ z y) :=
  fun w hw w' hw' e => by
    have h := (placeOn_mem hzy hw).2
    rwa [e, (placeOn_mem hzy hw').2, eq_comm] at h

theorem continuous_placeOn (z y : ℂ) : Continuous (placeOn z y) :=
  Complex.continuous_re.comp ((continuous_sub_right z).div_const _)

section Strand

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  {B : Canon.StringNet.BoundaryValue S C} {G : Canon.StringNet.GraphData B} {h : ℂ → S}
  {a : TangleEnd (Fin G.numEdges)} {z y : ℂ} {ψ : ℝ → ℝ}

/-- A straight leg is straight on every segment that a map carries into it in its direction. -/
theorem IsStrand.comp (hψ : IsStrand G h a z y ψ) (hzy : z ≠ y) {F : ℂ → ℂ} {p q : ℂ} (hpq : p ≠ q)
    (hF : ContinuousOn F (segment ℝ p q)) (hi : InjOn F (segment ℝ p q))
    (hm : MapsTo F (segment ℝ p q) (segment ℝ z y))
    (hle : placeOn z y (F p) ≤ placeOn z y (F q)) :
    IsStrand G (h ∘ F) a p q fun t => ψ (placeOn z y (F ((1 - t : ℝ) * p + (t : ℝ) * q))) := by
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t : ℝ) * p + (t : ℝ) * q ∈ segment ℝ p q := fun t ht =>
    mem_segment_iff_exists.2 ⟨t, ht, rfl⟩
  have hc : ContinuousOn (fun t : ℝ => placeOn z y (F ((1 - t : ℝ) * p + (t : ℝ) * q))) (Icc 0 1) :=
    (continuous_placeOn z y).comp_continuousOn (hF.comp (by fun_prop) hseg)
  have hmaps : MapsTo (fun t : ℝ => placeOn z y (F ((1 - t : ℝ) * p + (t : ℝ) * q))) (Icc 0 1)
      (Icc 0 1) := fun t ht => (placeOn_mem hzy (hm (hseg t ht))).1
  have hmono : StrictMonoOn (fun t : ℝ => placeOn z y (F ((1 - t : ℝ) * p + (t : ℝ) * q)))
      (Icc 0 1) := by
    refine hc.strictMonoOn_of_injOn_Icc zero_le_one (by simpa using hle) fun t ht t' ht' e => ?_
    have e1 := hi (hseg t ht) (hseg t' ht')
      (injOn_placeOn hzy (hm (hseg t ht)) (hm (hseg t' ht')) e)
    rw [← placeOn_mix hpq t, e1, placeOn_mix hpq]
  exact ⟨fun t ht t' ht' h => hψ.strictMonoOn (hmaps ht) (hmaps ht') (hmono ht ht' h),
    hψ.continuousOn.comp hc hmaps, hψ.mapsTo.comp hmaps, fun t ht => by
      rw [hψ.germ_eq _ (hmaps ht), (placeOn_mem hzy (hm (hseg t ht))).2, Function.comp_apply]⟩

end Strand

/-! ### Rotated stars -/

/-- The places of the legs of the figure are counterclockwise seen from the vertex. -/
theorem isCcwList_legPlace (n : ℕ) : IsCcwList (⟨1 / 2, 5 / 8⟩ : ℂ) id
    ((List.range (n + 1)).map fun i : ℕ => (⟨legPlace n i, 0⟩ : ℂ)) := by
  rw [IsCcwList, List.triplewise_map]
  refine List.triplewise_iff_getElem.2 fun i j k hij hjk hk => ?_
  simp only [List.getElem_range, id]
  rw [List.length_range] at hk
  have key : ∀ a b : ℕ, a < b → b < n + 1 → 0 < cross ((⟨legPlace n a, 0⟩ : ℂ) - ⟨1 / 2, 5 / 8⟩)
      ((⟨legPlace n b, 0⟩ : ℂ) - ⟨1 / 2, 5 / 8⟩) := by
    intro a b hab hb
    simp only [cross, Complex.sub_re, Complex.sub_im]
    linarith [legPlace_lt hab hb]
  exact ccw_of_cross (key i j hij (hjk.trans hk)) (key j k hjk hk)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S] {Q : Set ℂ} {D : GraphData C S} {h : ℂ → S}

/-- **A star as the figure**, whose first leg turns round to the last place. -/
theorem exists_isTurnedStar (hQ : IsPiece Q) {v : Fin D.numVertices} {z y : ℂ} {q : List ℂ}
    (hs : D.IsStar h Q v z (y :: q)) (hnd : (y :: q).Nodup)
    (hccw : IsCcwList z id (y :: q)) {x : Fin D.numEdges × Bool}
    {H : List (Fin D.numEdges × Bool)} (hH : D.halfEdges v = x :: H) :
    ∃ F : ℂ → ℂ, IsPlateMap F unitSquare Q ∧ IsTurnedStar D (h ∘ F) v x H ∧
      ∀ (i : ℕ) w, (q ++ [y])[i]? = some w → F ⟨legPlace H.length i, 0⟩ = w := by
  obtain ⟨hz, hfr, hlen, hv, hleg, hw, he⟩ := hs
  have hlen' : q.length = H.length := by simpa [hH] using hlen
  set m : ℂ := ⟨1 / 2, 5 / 8⟩ with hm
  have hmi : m ∈ interior unitSquare :=
    interior_unitSquare.symm.subset ⟨by norm_num [hm], by norm_num [hm]⟩
  have hb : ∀ i < H.length + 1, (⟨legPlace H.length i, 0⟩ : ℂ) ∈ frontier unitSquare := fun i hi =>
    mem_frontier_column ⟨Ioo_subset_Icc_self ((isRow_legPlace H.length).1 i hi), by norm_num⟩
      (.inl rfl)
  obtain ⟨T, hT, hTl, hTi, -⟩ := exists_radialMap isCompact_unitSquare isPiece_unitSquare.convex
    hQ.isCompact hQ.convex hmi hz
    (p := (List.range (H.length + 1)).map fun i : ℕ => (⟨legPlace H.length i, 0⟩ : ℂ))
    (q := q ++ [y]) (fun w hw => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
      exact hb i (List.mem_range.1 hi)) (fun w hw => hfr w (by simpa [or_comm] using hw))
    (List.nodup_range.map_on fun i hi j hj e => by
      have e' := congrArg Complex.re e
      rcases lt_trichotomy i j with h | h | h
      · exact absurd e' (legPlace_lt h (List.mem_range.1 hj)).ne
      · exact h
      · exact absurd e' (legPlace_lt h (List.mem_range.1 hi)).ne')
    ((List.nodup_append_comm (l₁ := [y])).1 hnd) (isCcwList_legPlace H.length)
    (IsCcwList.append_comm (U := [y]) hccw)
  obtain ⟨Θ, hΘ, hΘo, hΘl, hΘt⟩ := exists_turnMap
  -- the marks and the straight legs
  have hTb : ∀ (i : ℕ) w, (q ++ [y])[i]? = some w → T ⟨legPlace H.length i, 0⟩ = w := fun i w hi =>
    hTi i _ w (by
      have : i < H.length + 1 := by simpa [hlen'] using (List.getElem?_eq_some_iff.1 hi).1
      simp [this]) hi
  have hTs : ∀ (i : ℕ) w, (q ++ [y])[i]? = some w → ∀ t ∈ Icc (0 : ℝ) 1,
      T ((1 - t : ℝ) * m + (t : ℝ) * (⟨legPlace H.length i, 0⟩ : ℂ)) =
        (1 - t : ℝ) * z + (t : ℝ) * w := fun i w hi t ht => by
    have : i < H.length + 1 := by simpa [hlen'] using (List.getElem?_eq_some_iff.1 hi).1
    rw [hTl _ (hb i this) t ht, hTb i w hi]
  have hΘm : Θ m = m := hΘl (1 / 2) (by norm_num) m (left_mem_segment ℝ _ _)
  have hTm : T m = z := by simpa using hTl _ (hb 0 (Nat.succ_pos _)) 0 (left_mem_Icc.2 zero_le_one)
  have hF := hT.comp hΘ
  have hTs' : ∀ i < H.length, ∀ w, q[i]? = some w → ∀ t ∈ Icc (0 : ℝ) 1,
      (T ∘ Θ) ((1 - t : ℝ) * m + (t : ℝ) * (⟨legPlace H.length i, 0⟩ : ℂ)) =
        (1 - t : ℝ) * z + (t : ℝ) * w := fun i hi w hw t ht => by
    rw [Function.comp_apply, hΘl _ (Ioo_subset_Icc_self (legPlace_mem hi)) _
      (mem_segment_iff_exists.2 ⟨t, ht, rfl⟩), hTs i w (by
        rw [List.getElem?_append_left (hlen'.symm ▸ hi), hw]) t ht]
  have himg : (h ∘ T ∘ Θ) '' unitSquare = h '' Q := by rw [image_comp, hF.image_eq]
  -- the turning leg
  have hy : (q ++ [y])[H.length]? = some y := by simp [← hlen']
  have hzy : z ≠ y := fun e => (hfr y List.mem_cons_self).2 (e ▸ hz)
  have htF : (T ∘ Θ) '' turn = segment ℝ z y := by
    rw [image_comp, hΘt]
    ext w
    have h1 := hTs _ y hy
    rw [legPlace_self] at h1
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨t, ht, rfl⟩ := mem_segment_iff_exists.1 hu
      exact h1 t ht ▸ mem_segment_iff_exists.2 ⟨t, ht, rfl⟩
    · intro hw
      obtain ⟨t, ht, rfl⟩ := mem_segment_iff_exists.1 hw
      exact ⟨_, mem_segment_iff_exists.2 ⟨t, ht, rfl⟩, h1 t ht⟩
  have htq : turn ⊆ unitSquare := subset_union_left.trans (turnedStar_subset H.length)
  obtain ⟨ψ, h0, hψ1, hψ2, hψ3, hψ4⟩ := hleg 0 x y (by simp [hH]) rfl
  have hψ : IsStrand (topData D) h x z y ψ := ⟨hψ1, hψ2, hψ3, hψ4⟩
  have hstr : ∀ {p q : ℂ}, p ≠ q → segment ℝ p q ⊆ turn →
      placeOn z y ((T ∘ Θ) p) ≤ placeOn z y ((T ∘ Θ) q) →
      IsStrand (topData D) (h ∘ T ∘ Θ) x p q
        fun t => ψ (placeOn z y ((T ∘ Θ) ((1 - t : ℝ) * p + (t : ℝ) * q))) :=
    fun hpq hs hle => hψ.comp hzy hpq (hF.continuousOn.mono (hs.trans htq))
      (hF.injOn.mono (hs.trans htq)) (fun w hw => htF ▸ mem_image_of_mem _ (hs hw)) hle
  have h1 : segment ℝ m ⟨1 / 4, 1 / 4⟩ ⊆ turn := subset_union_left.trans subset_union_left
  have h2 : segment ℝ (⟨1 / 4, 1 / 4⟩ : ℂ) ⟨1 / 2, 13 / 16⟩ ⊆ turn := by
    rw [segment_symm]
    exact subset_union_right.trans subset_union_left
  have h3 : segment ℝ (⟨1 / 2, 13 / 16⟩ : ℂ) ⟨7 / 8, 0⟩ ⊆ turn := subset_union_right
  have hpl : ∀ w ∈ turn, placeOn z y ((T ∘ Θ) w) ∈ Icc (0 : ℝ) 1 := fun w hw =>
    (placeOn_mem hzy (htF ▸ mem_image_of_mem _ hw)).1
  have hm0 : placeOn z y ((T ∘ Θ) m) = 0 := by
    rw [Function.comp_apply, hΘm, hTm]
    simp [placeOn]
  have hle : placeOn z y ((T ∘ Θ) ⟨1 / 4, 1 / 4⟩) ≤ placeOn z y ((T ∘ Θ) ⟨1 / 2, 13 / 16⟩) := by
    by_contra! hlt
    have hc : ContinuousOn (fun w => placeOn z y ((T ∘ Θ) w)) (segment ℝ m ⟨1 / 4, 1 / 4⟩) :=
      (continuous_placeOn z y).comp_continuousOn (hF.continuousOn.mono (h1.trans htq))
    have h4 := h2 (right_mem_segment ℝ _ _)
    obtain ⟨w, hw, e⟩ := (convex_segment m _).isPreconnected.intermediate_value
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) hc ⟨hm0.trans_le (hpl _ h4).1, hlt.le⟩
    have e1 := hF.injOn (htq (h1 hw)) (htq h4) (injOn_placeOn hzy
      (htF ▸ mem_image_of_mem _ (h1 hw)) (htF ▸ mem_image_of_mem _ h4) e)
    obtain ⟨t, ht, -, e2⟩ := exists_coord hw
    norm_num [e1, hm] at e2
    linarith [ht.1]
  refine ⟨T ∘ Θ, hF, ⟨hH, ?_, fun w hw' => hw w (himg ▸ hw'), ⟨_, hstr ?_ h1 ?_, ?_⟩,
    ⟨_, (hstr ?_ h2 hle).symm⟩, ⟨_, hstr ?_ h3 ?_⟩, ?_, ?_⟩, fun i w hi => ?_⟩
  · rw [hv, Function.comp_apply, Function.comp_apply, hΘm, hTm]
  · norm_num [hm, Complex.ext_iff]
  · exact hm0.trans_le (hpl _ (h1 (right_mem_segment ℝ _ _))).1
  · rw [show ((1 - 0 : ℝ) : ℂ) * m + ((0 : ℝ) : ℂ) * ⟨1 / 4, 1 / 4⟩ = m by simp, hm0, h0]
  · norm_num [Complex.ext_iff]
  · norm_num [Complex.ext_iff]
  · refine (hpl _ (h3 (left_mem_segment ℝ _ _))).2.trans_eq ?_
    rw [Function.comp_apply, hΘo _ fun h => h.2.1.ne rfl, ← legPlace_self H.length, hTb _ y hy]
    simpa using (placeOn_mix hzy 1).symm
  · intro i b hib
    have hi : i < H.length := (List.getElem?_eq_some_iff.1 hib).1
    have hq : q[i]? = some q[i] := List.getElem?_eq_getElem (hlen' ▸ hi)
    obtain ⟨χ, h0, h1, h2, h3, h4⟩ := hleg (i + 1) b q[i] (by simpa [hH] using hib) hq
    exact ⟨χ, ⟨h1, h2, h3, fun t ht =>
      (h4 t ht).trans (congrArg h (hTs' i hi _ hq t ht).symm)⟩, h0⟩
  · intro e t ht hte
    obtain ⟨w, hw, u, hu, hue⟩ := he e t ht (himg ▸ hte)
    rcases List.mem_cons.1 hw with rfl | hw
    · obtain ⟨u', hu', rfl⟩ := htF.symm.subset hu
      exact ⟨u', .inl hu', hue⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      obtain ⟨r, hr, rfl⟩ := mem_segment_iff_exists.1 hu
      refine ⟨_, .inr (mem_iUnion₂.2 ⟨i, hlen' ▸ hi, mem_segment_iff_exists.2 ⟨r, hr, rfl⟩⟩), ?_⟩
      rw [Function.comp_apply, hTs' i (hlen' ▸ hi) _ (List.getElem?_eq_getElem hi) r hr, hue]
  · rw [Function.comp_apply, hΘo _ fun h => h.2.1.ne rfl, hTb i w hi]

variable [PivotalCategoryB C]

attribute [local instance] PivotalCategoryB.toOther

/-- **A star is pictured with its first leg at the last place**, by a birth, the vertex and a
death. -/
theorem isPictured_rotate (hQ : IsPiece Q) (hh : InjOn h unitSquare) {a : Leg C} {L : List (Leg C)}
    {v : Fin D.numVertices} {z : ℂ} (e : D.ends v = a.colour :: L.map Leg.colour)
    (hs : D.IsStar h Q v z ((a :: L).map Leg.point)) (hnd : ((a :: L).map Leg.point).Nodup)
    (hccw : IsCcwList z id ((a :: L).map Leg.point)) :
    IsPictured D h Q (L ++ [a])
      (rotateLine a.colour (L.map Leg.colour) (D.vertexColour v ≫ castLine e) ≫
        castLine (by simp)) := by
  obtain ⟨x, H, hH, -⟩ := List.map_eq_cons_iff.1 e
  have hl : L.length = H.length := by
    simpa [GraphData.ends, hH] using (congrArg List.length e).symm
  obtain ⟨F, hF, ht, hm⟩ := exists_isTurnedStar hQ hs hnd hccw hH
  obtain ⟨N, hN, hv⟩ := ht.exists_isDrawn
    (hh.comp hF.injOn fun z hz => hQ.subset (hF.mapsTo hz)) e
  exact hN.isPictured hF (by simp) (fun i w hi => by
    rw [List.length_map, hl]
    refine hm i _ ?_
    rw [← List.map_singleton (f := Leg.point), ← List.map_append, List.getElem?_map, hi]
    rfl) hv

end Links5.StringNet

end
