/-
The surface of the fat graph dual to an ideal triangulation is the triangulated surface.
-/
import Canon.Lemmas.Published5.DualFatGraph
import Canon.Lemmas.Surface.IdealRealization.Hausdorff
import Canon.Published5.ThickenedDual

/-!
# The surface of the fat graph dual to an ideal triangulation

Every triangle of an ideal triangulation is cut into six sectors by the segments from its centre to
its vertices and to the middles of its sides.  A sector is the part of the triangle whose points
have their coordinates in a given order; it is given by a side `k` and one of the two ends of that
side.  The strips of the surface of the dual fat graph are cut into sectors in the same way, and
the map `Published5.triangulationMap` takes each of these sectors to one sector of a triangle.

## Main results

* `Published5.triangulationHomeomorph`: the homeomorphism of the thickened dual fat graph with the
  triangulated surface.
* `Published5.isTriangulationHomeomorph`, `Published5.IsTriangulationHomeomorph.eq`: it is the
  identification of the two, and the only one.
-/

noncomputable section

open Surface Surface.IdealRealization unitInterval Set

namespace Published5

variable {S : Type*} [TopologicalSpace S] {F : Type} {E : Type*} (T : IdealTriangulation S F E)
  (hT : ∀ e, T.IsInteriorEdge e)

namespace dualFatGraph

include hT in
/-- The points of the two sides of an edge on the same segment to a vertex are glued. -/
theorem faceMap_spokePoint_one (h : F × Fin 3) (y : Ico (0 : ℝ) 1) :
    T.faceMap h.1 (spokePoint h.2 (h.2 + 1) 1 y) = T.faceMap (partner T.side h.1 h.2).1
      (spokePoint (partner T.side h.1 h.2).2 (partner T.side h.1 h.2).2 1 y) := by
  have hp := partner_spec (not_isBoundarySide T hT h.1 h.2)
  refine congrArg T.toHomeomorph <|
    mk_eq_mk_of_glued ⟨h.2, (partner T.side h.1 h.2).2, hp.1.symm, hp.2.symm, ?_⟩
  simp [spokePoint]

theorem strip_of_le {h : F × Fin 3} {x : I} {y : Ico (0 : ℝ) 1} (hx : (x : ℝ) ≤ 1 / 2) :
    strip T h x y =
      T.faceMap h.1 (spokePoint h.2 (h.2 + 1) (projIcc 0 1 zero_le_one (2 * x)) y) :=
  if_pos hx

include hT in
theorem strip_of_ge {h : F × Fin 3} {x : I} {y : Ico (0 : ℝ) 1} (hx : 1 / 2 ≤ (x : ℝ)) :
    strip T h x y = T.faceMap (partner T.side h.1 h.2).1 (spokePoint (partner T.side h.1 h.2).2
      (partner T.side h.1 h.2).2 (projIcc 0 1 zero_le_one (2 * (1 - x))) y) := by
  rcases hx.eq_or_lt with hx | hx
  · rw [strip_of_le T hx.ge, ← hx]
    norm_num
    exact faceMap_spokePoint_one T hT h y
  · exact if_neg hx.not_ge

/-- At the parameter `0` the point does not depend on the vertex. -/
theorem spokePoint_zero_right (k j j' : Fin 3) (s : I) :
    spokePoint k j s 0 = spokePoint k j' s 0 := by
  simp [spokePoint]

/-- At the centre the point does not depend on the side. -/
theorem spokePoint_zero_left (k k' j : Fin 3) (y : Ico (0 : ℝ) 1) :
    spokePoint k j 0 y = spokePoint k' j 0 y := by
  simp [spokePoint]

include hT in
/-- The two strips along an edge agree on the edge. -/
theorem strip_edge (h : F × Fin 3) (x : I) :
    strip T h x 0 = strip T (partner T.side h.1 h.2) (σ x) 0 := by
  have hh : partner T.side (partner T.side h.1 h.2).1 (partner T.side h.1 h.2).2 = h :=
    partner_partner T.sideLeTwo (not_isBoundarySide T hT) h.1 h.2
  rcases le_total (x : ℝ) (1 / 2) with hx | hx
  · rw [strip_of_le T hx, strip_of_ge T hT (by rw [coe_symm_eq]; linarith), hh, coe_symm_eq,
      sub_sub_cancel]
    exact congrArg _ (spokePoint_zero_right ..)
  · rw [strip_of_ge T hT hx, strip_of_le T (by rw [coe_symm_eq]; linarith), coe_symm_eq]
    exact congrArg _ (spokePoint_zero_right ..)

include hT in
/-- The strips along two consecutive half-edges agree on their common end. -/
theorem strip_face (h : F × Fin 3) (y : Ico (0 : ℝ) 1) :
    strip T h 1 y = strip T ((partner T.side h.1 h.2).1, (partner T.side h.1 h.2).2 - 1) 0 y := by
  rw [strip_of_ge T hT (by norm_num), strip_of_le T (by norm_num)]
  simp only [sub_add_cancel]
  norm_num
  exact congrArg _ (spokePoint_zero_left ..)

end dualFatGraph

/-- The map of the thickened dual fat graph to the triangulated surface that is given by
`Published5.dualFatGraph.strip` on the strips. -/
def triangulationMap : (dualFatGraph T).surface → S :=
  Quot.lift (fun p => p.1.elim (fun h => dualFatGraph.strip T h p.2.1 p.2.2)
    fun h => (not_isBoundarySide T hT _ _ h.2).elim) <| by
    rintro _ _ (⟨h | h, x⟩ | ⟨h | h, y⟩)
    · rw [dualFatGraph.opp_inl T hT]
      exact dualFatGraph.strip_edge T hT h x
    · exact (not_isBoundarySide T hT _ _ h.2).elim
    · rw [dualFatGraph.facePerm_inl T hT]
      exact dualFatGraph.strip_face T hT h y
    · exact (not_isBoundarySide T hT _ _ h.2).elim

/-- The end of the side `k` on the right (`true`) or on the left (`false`) of a path that leaves the
triangle through that side. -/
def sideEnd (k : Fin 3) (b : Bool) : Fin 3 := if b then k else k + 1

/-- Every vertex is opposite to a given side or one of its two ends. -/
theorem sideEnd_cases (k : Fin 3) (b : Bool) (i : Fin 3) :
    i = k + 2 ∨ i = sideEnd k b ∨ i = sideEnd k !b := by
  fin_cases k <;> cases b <;> fin_cases i <;> simp [sideEnd]

/-- The ends of a side are not opposite to it. -/
theorem sideEnd_ne_add_two (k : Fin 3) (b : Bool) : sideEnd k b ≠ k + 2 := by
  fin_cases k <;> cases b <;> simp [sideEnd]

/-- The two ends of a side are different. -/
theorem sideEnd_not_ne (k : Fin 3) (b : Bool) : sideEnd k (!b) ≠ sideEnd k b := by
  fin_cases k <;> cases b <;> simp [sideEnd]

section Sector

variable (k : Fin 3) (b : Bool) (s : I) (y : Ico (0 : ℝ) 1)

/-- The coordinate at the vertex opposite to the side, which is the smallest one. -/
theorem spokePoint_opposite :
    (spokePoint k (sideEnd k b) s y : Fin 3 → ℝ) (k + 2) = (1 - y) * (1 - s) / 3 := by
  simp only [spokePoint, if_neg (sideEnd_ne_add_two k b).symm, if_true]
  ring

/-- The coordinate at the end of the side that the sector contains, which is the largest one. -/
theorem spokePoint_near :
    (spokePoint k (sideEnd k b) s y : Fin 3 → ℝ) (sideEnd k b) = (1 - y) * (1 / 3 + s / 6) + y := by
  simp only [spokePoint, if_neg (sideEnd_ne_add_two k b), if_true]
  ring

/-- The coordinate at the other end of the side, which is the middle one. -/
theorem spokePoint_far :
    (spokePoint k (sideEnd k b) s y : Fin 3 → ℝ) (sideEnd k !b) = (1 - y) * (1 / 3 + s / 6) := by
  simp only [spokePoint, if_neg (sideEnd_ne_add_two k !b), if_neg (sideEnd_not_ne k b)]
  ring

variable {k b s y}

/-- The coordinate opposite to the side is the smallest one, and the only smallest one except on the
segment from the centre to the vertex. -/
theorem opposite_le_spokePoint (i : Fin 3) :
    (1 - (y : ℝ)) * (1 - s) / 3 ≤ (spokePoint k (sideEnd k b) s y : Fin 3 → ℝ) i ∧
      ((spokePoint k (sideEnd k b) s y : Fin 3 → ℝ) i ≤ (1 - (y : ℝ)) * (1 - s) / 3 →
        (s : ℝ) = 0 ∨ i = k + 2) := by
  have h1 : 0 < 1 - (y : ℝ) := by linarith [y.2.2]
  have h2 : 0 ≤ (1 - (y : ℝ)) * s := mul_nonneg h1.le s.2.1
  have h3 : (1 - (y : ℝ)) * s ≤ 0 → (s : ℝ) = 0 := fun h =>
    (mul_eq_zero.1 (le_antisymm h h2)).resolve_left h1.ne'
  have h4 := y.2.1
  rcases sideEnd_cases k b i with rfl | rfl | rfl
  · simp [spokePoint_opposite]
  · rw [spokePoint_near]
    exact ⟨by linarith, fun h => Or.inl (h3 (by linarith))⟩
  · rw [spokePoint_far]
    exact ⟨by linarith, fun h => Or.inl (h3 (by linarith))⟩

/-- The coordinate at the end of the side is the largest one, and the only largest one except on the
segment from the centre to the middle of the side. -/
theorem spokePoint_le_near (i : Fin 3) :
    (spokePoint k (sideEnd k b) s y : Fin 3 → ℝ) i ≤ (1 - (y : ℝ)) * (1 / 3 + s / 6) + y ∧
      ((1 - (y : ℝ)) * (1 / 3 + s / 6) + y ≤ (spokePoint k (sideEnd k b) s y : Fin 3 → ℝ) i →
        (y : ℝ) = 0 ∨ i = sideEnd k b) := by
  have h1 : 0 < 1 - (y : ℝ) := by linarith [y.2.2]
  have h2 : 0 ≤ (1 - (y : ℝ)) * s := mul_nonneg h1.le s.2.1
  have h4 := y.2.1
  rcases sideEnd_cases k b i with rfl | rfl | rfl
  · rw [spokePoint_opposite]
    exact ⟨by linarith, fun h => Or.inl (by linarith)⟩
  · simp [spokePoint_near]
  · rw [spokePoint_far]
    exact ⟨by linarith, fun h => Or.inl (by linarith)⟩

end Sector

/-- A point that lies in two sectors has the same parameters in both; the sectors have the same side
or the first parameter is zero, and they have the same end or the second parameter is zero. -/
theorem eq_of_spokePoint_eq {k k' : Fin 3} {b b' : Bool} {s s' : I} {y y' : Ico (0 : ℝ) 1}
    (h : spokePoint k (sideEnd k b) s y = spokePoint k' (sideEnd k' b') s' y') :
    y = y' ∧ s = s' ∧ ((s : ℝ) = 0 ∨ k = k') ∧ ((y : ℝ) = 0 ∨ sideEnd k b = sideEnd k' b') := by
  have a1 := opposite_le_spokePoint (k := k) (b := b) (s := s) (y := y) (k' + 2)
  have a2 := opposite_le_spokePoint (k := k') (b := b') (s := s') (y := y') (k + 2)
  have a3 := spokePoint_le_near (k := k) (b := b) (s := s) (y := y) (sideEnd k' b')
  have a4 := spokePoint_le_near (k := k') (b := b') (s := s') (y := y') (sideEnd k b)
  rw [h, spokePoint_opposite] at a1
  rw [← h, spokePoint_opposite] at a2
  rw [h, spokePoint_near] at a3
  rw [← h, spokePoint_near] at a4
  have hy : (y : ℝ) = y' := by linarith
  have hy' : 0 < 1 - (y' : ℝ) := by linarith [y'.2.2]
  rw [hy] at a1 a2
  have hs : (s : ℝ) = s' := by
    have := mul_left_cancel₀ hy'.ne' (show (1 - (y' : ℝ)) * s = (1 - y') * s' by linarith)
    exact this
  refine ⟨Subtype.ext hy, Subtype.ext hs, ?_, ?_⟩
  · refine (a1.2 (by rw [hs])).imp_right fun h => ?_
    exact (add_right_cancel h).symm
  · exact (a3.2 (by rw [hy, hs])).imp_right Eq.symm

namespace dualFatGraph

/-- Half of a parameter. -/
def half (s : I) : I := ⟨s / 2, by linarith [s.2.1], by linarith [s.2.2]⟩

/-- The point of the surface of the dual fat graph on the right (`true`) or on the left (`false`)
of the first half of the half-edge `h`.  The points on the right are in the strip of the opposite
half-edge. -/
def sector (h : F × Fin 3) (b : Bool) (s : I) (y : Ico (0 : ℝ) 1) : (dualFatGraph T).surface :=
  if b then (dualFatGraph T).stripPoint ((dualFatGraph T).opp (.inl h)) (σ (half s)) y
  else (dualFatGraph T).stripPoint (.inl h) (half s) y

include hT in
/-- Without boundary edges the points on the right of a half-edge are in the strip of the half-edge
across the side that is glued to its side. -/
theorem sector_true (h : F × Fin 3) (s : I) (y : Ico (0 : ℝ) 1) : sector T h true s y =
    (dualFatGraph T).stripPoint (.inl (partner T.side h.1 h.2)) (σ (half s)) y := by
  rw [← opp_inl T hT h]
  rfl

/-- A sector of the surface of the dual fat graph goes to a sector of a triangle. -/
theorem triangulationMap_sector (h : F × Fin 3) (b : Bool) (s : I) (y : Ico (0 : ℝ) 1) :
    triangulationMap T hT (sector T h b s y) =
      T.faceMap h.1 (spokePoint h.2 (sideEnd h.2 b) s y) := by
  have hs : ((half s : I) : ℝ) ≤ 1 / 2 := by
    change (s : ℝ) / 2 ≤ 1 / 2
    linarith [s.2.2]
  have hs2 : projIcc (0 : ℝ) 1 zero_le_one (2 * (half s : I)) = s := by
    rw [show 2 * ((half s : I) : ℝ) = s from mul_div_cancel₀ _ two_ne_zero]
    exact projIcc_val _ s
  cases b
  · exact (strip_of_le T hs).trans (by rw [hs2]; rfl)
  · have hh : partner T.side (partner T.side h.1 h.2).1 (partner T.side h.1 h.2).2 = h :=
      partner_partner T.sideLeTwo (not_isBoundarySide T hT) h.1 h.2
    rw [sector_true T hT]
    refine (strip_of_ge T hT (by rw [coe_symm_eq]; linarith)).trans ?_
    rw [hh, coe_symm_eq, sub_sub_cancel, hs2]
    rfl

include hT in
/-- The two strips along an edge are glued along it. -/
theorem stripPoint_edge (h : F × Fin 3) (x : I) : (dualFatGraph T).stripPoint (.inl h) x 0 =
    (dualFatGraph T).stripPoint (.inl (partner T.side h.1 h.2)) (σ x) 0 := by
  rw [← opp_inl T hT h]
  exact Quot.sound (.edge (Γ := dualFatGraph T) (.inl h) x)

include hT in
/-- The strip along a half-edge is glued to the next strip around the face on its left. -/
theorem stripPoint_face (h : F × Fin 3) (y : Ico (0 : ℝ) 1) :
    (dualFatGraph T).stripPoint (.inl h) 1 y = (dualFatGraph T).stripPoint
      (.inl ((partner T.side h.1 h.2).1, (partner T.side h.1 h.2).2 - 1)) 0 y := by
  rw [← facePerm_inl T hT h]
  exact Quot.sound (.face (Γ := dualFatGraph T) (.inl h) y)

include hT in
/-- Every point of the surface of the dual fat graph is near the first half of a half-edge. -/
theorem exists_sector (z : (dualFatGraph T).surface) : ∃ h b s y, sector T h b s y = z := by
  obtain ⟨h | h, x, y⟩ := z
  swap
  · exact (not_isBoundarySide T hT _ _ h.2).elim
  rcases le_total (x : ℝ) (1 / 2) with hx | hx
  · refine ⟨h, false, ⟨2 * x, by linarith [x.2.1], by linarith⟩, y, ?_⟩
    exact congrArg ((dualFatGraph T).stripPoint (.inl h) · y) (Subtype.ext (by simp [half]))
  · have hh : partner T.side (partner T.side h.1 h.2).1 (partner T.side h.1 h.2).2 = h :=
      partner_partner T.sideLeTwo (not_isBoundarySide T hT) h.1 h.2
    refine ⟨partner T.side h.1 h.2, true, ⟨2 * (1 - x), by linarith [x.2.2], by linarith⟩, y, ?_⟩
    rw [sector_true T hT]
    exact congrArg₂ ((dualFatGraph T).stripPoint · · y) (congrArg _ hh)
      (Subtype.ext (by simp [half]))

include hT in
/-- On the half-edge the two sectors along it agree. -/
theorem sector_zero_right (h : F × Fin 3) (b b' : Bool) (s : I) :
    sector T h b s 0 = sector T h b' s 0 := by
  have := (stripPoint_edge T hT h (half s)).trans (sector_true T hT h s 0).symm
  cases b <;> cases b' <;> first | rfl | exact this | exact this.symm

include hT in
/-- A sector begins at the end of the strip on its vertex. -/
theorem sector_zero_left (h : F × Fin 3) (b : Bool) (y : Ico (0 : ℝ) 1) :
    sector T h b 0 y = (dualFatGraph T).stripPoint (.inl (h.1, sideEnd h.2 b - 1)) 0 y := by
  have h0 : half 0 = 0 := Subtype.ext (by simp [half])
  cases b
  · simp [sector, sideEnd, h0]
  · have hh : partner T.side (partner T.side h.1 h.2).1 (partner T.side h.1 h.2).2 = h :=
      partner_partner T.sideLeTwo (not_isBoundarySide T hT) h.1 h.2
    have := stripPoint_face T hT (partner T.side h.1 h.2) y
    rw [hh] at this
    simpa [sector_true T hT, sideEnd, h0] using this

include hT in
/-- Sectors with the same image in a triangle agree. -/
theorem sector_eq_of_spokePoint_eq (f : F) {k k' : Fin 3} {b b' : Bool} {s s' : I}
    {y y' : Ico (0 : ℝ) 1}
    (h : spokePoint k (sideEnd k b) s y = spokePoint k' (sideEnd k' b') s' y') :
    sector T (f, k) b s y = sector T (f, k') b' s' y' := by
  obtain ⟨rfl, rfl, hs, hy⟩ := eq_of_spokePoint_eq h
  rcases hy with hy | hy
  · obtain rfl : y = 0 := Subtype.ext hy
    rcases hs with hs | rfl
    · obtain rfl : s = 0 := Subtype.ext hs
      have step (k : Fin 3) : sector T (f, k - 1) false 0 0 = sector T (f, k) false 0 0 := by
        rw [sector_zero_right T hT (f, k) false true, sector_zero_left T hT, sector_zero_left T hT]
        simp [sideEnd]
      have all (k : Fin 3) : sector T (f, k) false 0 0 = sector T (f, 0) false 0 0 := by
        fin_cases k
        exacts [rfl, (step 1).symm, (step 2).symm.trans (step 1).symm]
      rw [sector_zero_right T hT (f, k) b false, sector_zero_right T hT (f, k') b' false, all k,
        all k']
    · exact sector_zero_right T hT (f, k) b b' s
  · rcases hs with hs | rfl
    · obtain rfl : s = 0 := Subtype.ext hs
      rw [sector_zero_left T hT, sector_zero_left T hT]
      simp only [hy]
    · have : b = b' := by
        revert hy
        fin_cases k <;> cases b <;> cases b' <;> simp [sideEnd]
      rw [this]

include hT in
/-- Every point of the second half of a half-edge is near the first half of the opposite one. -/
theorem sector_one (h : F × Fin 3) (b : Bool) (y : Ico (0 : ℝ) 1) :
    sector T h b 1 y = sector T (partner T.side h.1 h.2) (!b) 1 y := by
  have h1 : σ (half 1) = half 1 := Subtype.ext (by norm_num [half])
  have hh : partner T.side (partner T.side h.1 h.2).1 (partner T.side h.1 h.2).2 = h :=
    partner_partner T.sideLeTwo (not_isBoundarySide T hT) h.1 h.2
  cases b
  · rw [Bool.not_false, sector_true T hT, hh, h1]
    rfl
  · rw [sector_true T hT, h1]
    rfl

/-- A point of a sector that lies on a side of the triangle lies on the side of the sector. -/
theorem eq_of_spokePoint_eq_zero {k k' : Fin 3} {b : Bool} {s : I} {y : Ico (0 : ℝ) 1}
    (h : (spokePoint k (sideEnd k b) s y : Fin 3 → ℝ) (k' + 2) = 0) : k' = k ∧ s = 1 := by
  have h1 := opposite_le_spokePoint (k := k) (b := b) (s := s) (y := y) (k' + 2)
  have h2 : 0 < 1 - (y : ℝ) := by linarith [y.2.2]
  have hs : 0 ≤ 1 - (s : ℝ) := by linarith [s.2.2]
  have h3 : 1 - (s : ℝ) = 0 := by
    have : (1 - (y : ℝ)) * (1 - s) = 0 := le_antisymm (by linarith) (mul_nonneg h2.le hs)
    exact (mul_eq_zero.1 this).resolve_left h2.ne'
  refine ⟨add_right_cancel ((h1.2 ?_).resolve_left (by linarith)), Subtype.ext ?_⟩
  swap
  · exact (sub_eq_zero.1 h3).symm
  rw [h, h3]
  simp

/-- The map of the surface of the dual fat graph is injective. -/
theorem injective_triangulationMap : Function.Injective (triangulationMap T hT) := by
  intro z z' hz
  obtain ⟨⟨f, k⟩, b, s, y, rfl⟩ := exists_sector T hT z
  obtain ⟨⟨f', k'⟩, b', s', y', rfl⟩ := exists_sector T hT z'
  have hz' := hz
  rw [triangulationMap_sector, triangulationMap_sector] at hz'
  rcases (mk_eq_mk_iff T.sideLeTwo).1 (T.toHomeomorph.injective hz') with ⟨rfl, h⟩ | h
  · exact sector_eq_of_spokePoint_eq T hT f h
  · obtain ⟨k₀, l₀, hne, hkl, hk, hl, -⟩ := h
    obtain ⟨rfl, rfl⟩ := eq_of_spokePoint_eq_zero hk
    obtain ⟨rfl, rfl⟩ := eq_of_spokePoint_eq_zero hl
    have hp : (f', l₀) = partner T.side f k₀ := eq_partner T.sideLeTwo hne.symm hkl.symm
    rw [sector_one T hT (f, k₀), ← hp] at hz ⊢
    rw [triangulationMap_sector, triangulationMap_sector] at hz
    rcases (mk_eq_mk_iff T.sideLeTwo).1 (T.toHomeomorph.injective hz) with h | h
    · exact sector_eq_of_spokePoint_eq T hT f' h.2
    · obtain ⟨k, l, hne', -, hk, hl, -⟩ := h
      exact absurd (congrArg (f', ·) ((eq_of_spokePoint_eq_zero hk).1.trans
        (eq_of_spokePoint_eq_zero hl).1.symm)) hne'

/-- The points of a sector depend continuously on their parameters. -/
theorem continuous_spokePoint (k j : Fin 3) :
    Continuous fun p : I × Ico (0 : ℝ) 1 => spokePoint k j p.1 p.2 := by
  unfold spokePoint
  fun_prop

/-- The map of the surface of the dual fat graph is continuous. -/
theorem continuous_triangulationMap : Continuous (triangulationMap T hT) := by
  have h (f : F) (k j : Fin 3) {u : I × Ico (0 : ℝ) 1 → ℝ} (hu : Continuous u) :
      Continuous fun p => T.faceMap f (spokePoint k j (projIcc 0 1 zero_le_one (u p)) p.2) :=
    (T.continuous_faceMap f).comp ((continuous_spokePoint k j).comp
      (((continuous_projIcc (h := zero_le_one)).comp hu).prodMk continuous_snd))
  have hs (g : F × Fin 3) : Continuous fun p : I × Ico (0 : ℝ) 1 => strip T g p.1 p.2 :=
    (h _ _ _ (by fun_prop)).if_le (h _ _ _ (by fun_prop)) (by fun_prop) continuous_const
      fun p hp => (strip_of_le T hp.le).symm.trans (strip_of_ge T hT hp.ge)
  refine continuous_quot_lift _ (continuous_sigma fun h => ?_)
  rcases h with h | h
  · exact hs h
  · exact (not_isBoundarySide T hT _ _ h.2).elim

/-- The parameters of a point of the triangle in the sector of the side `k` and its end. -/
def sectorCoord (k : Fin 3) (b : Bool) (x : idealTriangle) : I × Ico (0 : ℝ) 1 :=
  have h : (x : Fin 3 → ℝ) (sideEnd k b) - (x : Fin 3 → ℝ) (sideEnd k !b) < 1 := by
    linarith [idealTriangle_lt_one x.2 (sideEnd k b), idealTriangle_nonneg x.2 (sideEnd k !b)]
  ⟨projIcc 0 1 zero_le_one (1 - 3 * (x : Fin 3 → ℝ) (k + 2) /
      (1 - max 0 ((x : Fin 3 → ℝ) (sideEnd k b) - (x : Fin 3 → ℝ) (sideEnd k !b)))),
    ⟨max 0 ((x : Fin 3 → ℝ) (sideEnd k b) - (x : Fin 3 → ℝ) (sideEnd k !b)), le_max_left ..,
      max_lt one_pos h⟩⟩

/-- The parameters of a sector depend continuously on the point of the triangle. -/
theorem continuous_sectorCoord (k : Fin 3) (b : Bool) : Continuous (sectorCoord k b) := by
  have h (i : Fin 3) : Continuous fun x : idealTriangle => (x : Fin 3 → ℝ) i :=
    (continuous_apply i).comp continuous_subtype_val
  have hm := (continuous_const (y := (0 : ℝ))).max ((h (sideEnd k b)).sub (h (sideEnd k !b)))
  refine Continuous.prodMk (continuous_projIcc.comp (continuous_const.sub
    ((continuous_const.mul (h _)).div (continuous_const.sub hm) fun x => ?_))) (hm.subtype_mk _)
  exact (sub_pos.2 (sectorCoord k b x).2.2.2).ne'

/-- The parameters of a point of a sector. -/
theorem sectorCoord_spokePoint (k : Fin 3) (b : Bool) (p : I × Ico (0 : ℝ) 1) :
    sectorCoord k b (spokePoint k (sideEnd k b) p.1 p.2) = p := by
  obtain ⟨s, y⟩ := p
  have hy : 0 < 1 - (y : ℝ) := by linarith [y.2.2]
  unfold sectorCoord
  simp only [spokePoint_near, spokePoint_far, spokePoint_opposite, add_sub_cancel_left,
    max_eq_right y.2.1]
  refine Prod.ext ?_ rfl
  have : 1 - 3 * ((1 - (y : ℝ)) * (1 - s) / 3) / (1 - y) = s := by
    field_simp
    ring
  exact (congrArg (projIcc 0 1 zero_le_one) this).trans (projIcc_val _ s)

/-- Three numbers can be put in order by choosing a side and one of its ends. -/
theorem exists_sideEnd_le (x : Fin 3 → ℝ) :
    ∃ k b, x (k + 2) ≤ x (sideEnd k !b) ∧ x (sideEnd k !b) ≤ x (sideEnd k b) := by
  rcases le_total (x 0) (x 1) with h1 | h1 <;> rcases le_total (x 1) (x 2) with h2 | h2 <;>
    rcases le_total (x 0) (x 2) with h3 | h3
  exacts [⟨1, false, h1, h2⟩, ⟨1, false, h1, h2⟩, ⟨1, true, h3, h2⟩, ⟨0, false, h3, h1⟩,
    ⟨2, true, h1, h3⟩, ⟨2, false, h2, h3⟩, ⟨0, true, h2, h1⟩, ⟨0, true, h2, h1⟩]

/-- Every point of the triangle lies in a sector. -/
theorem exists_spokePoint (x : idealTriangle) : ∃ k b s y, spokePoint k (sideEnd k b) s y = x := by
  obtain ⟨k, b, h1, h2⟩ := exists_sideEnd_le x
  have h0 := idealTriangle_nonneg x.2 (k + 2)
  have h3 : (x : Fin 3 → ℝ) (k + 2) + (x : Fin 3 → ℝ) (sideEnd k b) +
      (x : Fin 3 → ℝ) (sideEnd k !b) = 1 := by
    have := idealTriangle_sum x.2 k
    cases b <;> simp only [sideEnd] <;> simp <;> linarith
  have h4 := idealTriangle_lt_one x.2 (sideEnd k b)
  obtain ⟨y, hy⟩ : ∃ y : Ico (0 : ℝ) 1,
      (y : ℝ) = (x : Fin 3 → ℝ) (sideEnd k b) - (x : Fin 3 → ℝ) (sideEnd k !b) :=
    ⟨⟨_, sub_nonneg.2 h2, by linarith⟩, rfl⟩
  have hy1 : 0 < 1 - (y : ℝ) := by linarith
  obtain ⟨s, hs⟩ : ∃ s : I, (1 - (y : ℝ)) * s = 1 - y - 3 * (x : Fin 3 → ℝ) (k + 2) := by
    refine ⟨⟨(1 - y - 3 * (x : Fin 3 → ℝ) (k + 2)) / (1 - y), ?_, ?_⟩, ?_⟩
    · exact div_nonneg (by linarith) hy1.le
    · exact (div_le_one hy1).2 (by linarith)
    · exact mul_div_cancel₀ _ hy1.ne'
  refine ⟨k, b, s, y, Subtype.ext (funext fun i => ?_)⟩
  rcases sideEnd_cases k b i with rfl | rfl | rfl
  · rw [spokePoint_opposite]
    linarith
  · rw [spokePoint_near]
    linarith
  · rw [spokePoint_far]
    linarith

/-- The points of a sector of the surface depend continuously on their parameters. -/
theorem continuous_sector (h : F × Fin 3) (b : Bool) :
    Continuous fun p : I × Ico (0 : ℝ) 1 => sector T h b p.1 p.2 := by
  have key (g : (dualFatGraph T).H) {u : I × Ico (0 : ℝ) 1 → I} (hu : Continuous u) :
      Continuous fun p => (dualFatGraph T).stripPoint g (u p) p.2 :=
    continuous_quot_mk.comp ((@continuous_sigmaMk (dualFatGraph T).H
      (fun _ => I × Ico (0 : ℝ) 1) _ g).comp (hu.prodMk continuous_snd))
  have hh : Continuous fun p : I × Ico (0 : ℝ) 1 => half p.1 := by
    unfold half
    fun_prop
  cases b
  · exact key (.inl h) hh
  · exact key _ (continuous_symm.comp hh)

/-- The map of the surface of the dual fat graph is closed. -/
theorem isClosedMap_triangulationMap : IsClosedMap (triangulationMap T hT) := by
  have := T.finite_faces
  intro C hC
  have e : triangulationMap T hT '' C = ⋃ p : (F × Fin 3) × Bool, T.faceMap p.1.1 ''
      ((fun q : I × Ico (0 : ℝ) 1 => spokePoint p.1.2 (sideEnd p.1.2 p.2) q.1 q.2) ''
        ((fun q : I × Ico (0 : ℝ) 1 => sector T p.1 p.2 q.1 q.2) ⁻¹' C)) := by
    ext s
    simp only [mem_image, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨h, b, s, y, rfl⟩ := exists_sector T hT z
      exact ⟨(h, b), _, ⟨(s, y), hz, rfl⟩, (triangulationMap_sector T hT h b s y).symm⟩
    · rintro ⟨⟨h, b⟩, _, ⟨⟨s, y⟩, hz, rfl⟩, rfl⟩
      exact ⟨_, hz, triangulationMap_sector T hT h b s y⟩
  rw [e]
  refine isClosed_iUnion_of_finite fun p => T.isClosedMap_faceMap _ _ ?_
  exact (Function.LeftInverse.isClosedEmbedding (sectorCoord_spokePoint p.1.2 p.2)
    (continuous_sectorCoord p.1.2 p.2) (continuous_spokePoint _ _)).isClosedMap _
      (hC.preimage (continuous_sector T p.1 p.2))

/-- The surface of the fat graph dual to an ideal triangulation is the triangulated surface. -/
theorem isHomeomorph_triangulationMap : IsHomeomorph (triangulationMap T hT) := by
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨continuous_triangulationMap T hT,
    isClosedMap_triangulationMap T hT, injective_triangulationMap T hT, fun s => ?_⟩
  obtain ⟨⟨f, x⟩, rfl⟩ := T.surjective_sigma_faceMap s
  obtain ⟨k, b, s, y, rfl⟩ := exists_spokePoint x
  exact ⟨sector T (f, k) b s y, triangulationMap_sector T hT (f, k) b s y⟩

end dualFatGraph

/-- The homeomorphism of the thickened fat graph dual to an ideal triangulation with the
triangulated surface. -/
def triangulationHomeomorph : (dualFatGraph T).surface ≃ₜ S :=
  (dualFatGraph.isHomeomorph_triangulationMap T hT).homeomorph

/-- The homeomorphism is the identification of the thickened dual fat graph with the surface. -/
theorem isTriangulationHomeomorph : IsTriangulationHomeomorph T (triangulationHomeomorph T hT) :=
  ⟨hT, fun _ _ _ => rfl⟩

/-- It is the only one. -/
theorem IsTriangulationHomeomorph.eq {Φ : (dualFatGraph T).surface ≃ₜ S}
    (hΦ : IsTriangulationHomeomorph T Φ) : Φ = triangulationHomeomorph T hT := by
  ext ⟨h | h, x, y⟩
  · exact hΦ.2 h x y
  · exact (not_isBoundarySide T hT _ _ h.2).elim

end Published5
