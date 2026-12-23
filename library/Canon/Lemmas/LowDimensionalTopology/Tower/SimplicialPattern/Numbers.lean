/-
The pattern of numbers of flat discs in ordered tetrahedra.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatBase
import Canon.Lemmas.LowDimensionalTopology.Tower.EdgeLevels
import Canon.Lemmas.LowDimensionalTopology.Tower.SimplicialPattern
import Canon.Lemmas.LowDimensionalTopology.Tower.SimplicialPattern.Arcs

/-!
# The pattern of flat discs

Numbers of discs that agree on the common edges of coherently ordered tetrahedra give a pattern
in their complex of cells: the point number `i` of a dart is the point that divides its edge in
the ratio `i + 1` to the rest of the gaps, and an arc runs round the corner whose level it has.
Every point lies on one flat disc, and two points of one tetrahedron are on one curve exactly when
they lie on one disc.

## Main definitions

* `IsStageData.numbersPattern`: the pattern.
* `IsStageData.pointSpot`, `IsStageData.pointDisc`: the place of a point and its disc.
* `IsStageData.sideSign`: the side at every point of a side choice on the discs.

## Main results

* `IsStageData.pointDisc_eq`: a point lies on no other disc.
* `IsStageData.sameCurve_numbersPattern_iff`: a curve is one disc.
* `IsStageData.exists_pointDisc_eq`: every disc has a point on each edge across it.
* `IsStageData.placeMap_pointSpot_gluePoint`: glued points are at one place.
-/

open NormalSurface NormalSurfaces NormalSurfaces.Retriangulate LowDimensionalTopology.Tower
  TetrahedralGluing StateCircles

namespace NormalSurfaces.Knottedness.Simplicial

/-- Two edges lie in one face, or else every neighbour of the first lies in one with the other. -/
theorem exists_apex_eq : ∀ x y : EdgeDart,
    (apex x = apex y ∨ apex (flip x) = apex y ∨ apex x = apex (flip y) ∨
        apex (flip x) = apex (flip y)) ∨
      ∀ z, apex z = apex x → z ≠ x → apex z = apex y ∨ apex (flip z) = apex y ∨
        apex z = apex (flip y) ∨ apex (flip z) = apex (flip y) := by
  decide +kernel

/-- The darts of a face follow each other round it. -/
theorem eq_of_apex_eq : ∀ x y : EdgeDart, apex x = apex y →
    y = x ∨ y = rot (flip x) ∨ y = rot (flip (rot (flip x))) := by
  decide +kernel

/-- The ends of the three darts of a face. -/
theorem ends_next : ∀ x : EdgeDart, (rot (flip x)).1 = far x ∧
    far (rot (flip (rot (flip x)))) = x.1 ∧
    (rot (flip (rot (flip x)))).1 = far (rot (flip x)) := by
  decide +kernel

end Simplicial

namespace IsStageData

open Simplicial PatternedComplex

variable {n N : ℕ} {v : Fin n → Fin 4 → Fin N} (h : IsStageData v) {x : Fin n × Fin 10 → ℕ}

/-- The tetrahedron and the place in it of a dart. -/
abbrev dartCoord (h : IsStageData v) (d : Fin h.simplicialComplex.size) : Fin n × EdgeDart :=
  edgeDartEquiv n d

/-- The place of the next dart along a rim. -/
theorem dartCoord_next (d : Fin h.simplicialComplex.size) :
    h.dartCoord (h.simplicialComplex.next d) =
      ((h.dartCoord d).1, Simplicial.rot (Simplicial.flip (h.dartCoord d).2)) := by
  revert d
  show ∀ d : Fin (n * 12), edgeDartEquiv n (lift n Simplicial.rot (lift n Simplicial.flip d)) = _
  intro d
  simp only [edgeDartEquiv_lift]

/-- The place of the dart from the other end. -/
theorem dartCoord_flip (d : Fin h.simplicialComplex.size) :
    h.dartCoord (h.simplicialComplex.flip d) =
      ((h.dartCoord d).1, Simplicial.flip (h.dartCoord d).2) :=
  edgeDartEquiv_lift (n := n) _ d

/-- The darts of one region lie in one face. -/
theorem apex_dartCoord_of_sameRegion {d e : Fin h.simplicialComplex.size}
    (hde : h.simplicialComplex.SameRegion d e) :
    apex (h.dartCoord e).2 = apex (h.dartCoord d).2 := by
  obtain ⟨m, rfl⟩ := hde.exists_nat_pow_eq
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, h.dartCoord_next, (apex_rot_flip _).1]
    exact ih ⟨m, by simp⟩

/-- The place of a glued dart and the labels of its ends. -/
theorem exists_dartCoord_glue (d : Fin h.simplicialComplex.size)
    (hd : h.simplicialComplex.kind d = .glued) :
    ∃ (t : Fin n) (π : Equiv.Perm (Fin 4)), (h.dartCoord (h.simplicialComplex.glue d)).1 = t ∧
      (h.dartCoord (h.simplicialComplex.glue d)).2.1 = π (far (h.dartCoord d).2) ∧
      far (h.dartCoord (h.simplicialComplex.glue d)).2 = π (h.dartCoord d).2.1 ∧
      apex (h.dartCoord (h.simplicialComplex.glue d)).2 = π (apex (h.dartCoord d).2) ∧
      ∀ b, b ≠ apex (h.dartCoord d).2 → v t (π b) = v (h.dartCoord d).1 b := by
  obtain ⟨q, e⟩ := exists_matched_of_kind h (d := edgeDartEquiv n d) hd
  have e' : h.dartCoord (h.simplicialComplex.glue d) = glueFun v (edgeDartEquiv n d) :=
    edgeDartEquiv_gluePerm h d
  obtain ⟨-, h₂, h₃⟩ := glueFun_of_matched h e
  rw [e', h₂]
  refine ⟨q.1, Stage.matchPerm h e, rfl, ?_, ?_, h₃.trans ?_,
    fun b hb => (Stage.matchFun_spec h e hb).2⟩
  · rw [(ends_mapEdge _ _).1, (ends_flip_rot _).1]
  · rw [(ends_mapEdge _ _).2, (ends_flip_rot _).2.1]
  · exact (Stage.matchFun_opposite (v := v) (p := (_, _)) (q := q)).symm

section Counts

variable (x)

/-- The number of points of numbers of discs on a dart. -/
def edgePoints (h : IsStageData v) (d : Fin h.simplicialComplex.size) : ℕ :=
  edgeGaps x (h.dartCoord d).1 (h.dartCoord d).2.1 (far (h.dartCoord d).2) - 1

/-- The number of arcs round the tail of a dart in its face. -/
def cornerArcs (h : IsStageData v) (d : Fin h.simplicialComplex.size) : ℕ :=
  arcSum x ((h.dartCoord d).1, apex (h.dartCoord d).2) (h.dartCoord d).2.1

/-- The gaps of an edge by the arcs of a face at it. -/
theorem edgeGaps_eq_arcSum {t : Fin n} {a b c : Fin 4} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    edgeGaps x t a b = arcSum x (t, c) a + arcSum x (t, c) b + 1 := by
  rw [edgeGaps, dif_neg hab, edgeCount_eq x ⟨(t, a, b), hab⟩ hca hcb]

/-- An edge has the gaps of its dart and one more point. -/
theorem edgeGaps_dart (d : Fin h.simplicialComplex.size) :
    edgeGaps x (h.dartCoord d).1 (h.dartCoord d).2.1 (far (h.dartCoord d).2) =
      h.edgePoints x d + 1 := by
  obtain ⟨h₁, h₂, h₃⟩ := ends_ne (h.dartCoord d).2
  rw [edgePoints, edgeGaps_eq_arcSum x h₁ h₂.symm h₃.symm, Nat.add_sub_cancel]

/-- The arcs round the two ends of a dart make up its points. -/
theorem edgePoints_eq (d : Fin h.simplicialComplex.size) :
    h.edgePoints x d = h.cornerArcs x d + h.cornerArcs x (h.simplicialComplex.next d) := by
  obtain ⟨h₁, h₂, h₃⟩ := ends_ne (h.dartCoord d).2
  rw [edgePoints, edgeGaps_eq_arcSum x h₁ h₂.symm h₃.symm, Nat.add_sub_cancel, cornerArcs,
    cornerArcs, h.dartCoord_next, (apex_rot_flip _).1, (ends_next _).1]

variable {x} (hx : IsLabelledNumbers v x)
include hx

/-- The arcs round a corner of a face are read from the gaps of its edges. -/
theorem arcSum_eq_of_matched {t u : Fin n} {e : Fin 4} {π : Equiv.Perm (Fin 4)}
    (hπ : ∀ b, b ≠ e → v u (π b) = v t b) {b : Fin 4} (hb : b ≠ e) :
    arcSum x (u, π e) (π b) = arcSum x (t, e) b := by
  obtain ⟨c, d, hcb, hdb, hcd, hce, hde⟩ := (by decide : ∀ e b : Fin 4, b ≠ e →
    ∃ c d, c ≠ b ∧ d ≠ b ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e) e b hb
  have g : ∀ {a a' : Fin 4}, a ≠ e → a' ≠ e → a ≠ a' →
      arcSum x (u, π e) (π a) + arcSum x (u, π e) (π a') =
        arcSum x (t, e) a + arcSum x (t, e) a' := fun {a a'} ha ha' hne => by
    have := hx.edgeGaps_eq u t (π a) (π a') a a' (hπ a ha) (hπ a' ha')
    rw [edgeGaps_eq_arcSum x (π.injective.ne hne) (π.injective.ne ha.symm)
      (π.injective.ne ha'.symm), edgeGaps_eq_arcSum x hne ha.symm ha'.symm] at this
    omega
  have := g hb hce hcb.symm
  have := g hb hde hdb.symm
  have := g hce hde hcd
  omega

/-- The numbers of arcs agree across the gluing. -/
theorem cornerArcs_glue (d : Fin h.simplicialComplex.size)
    (hd : h.simplicialComplex.kind d = .glued) :
    h.cornerArcs x (h.simplicialComplex.glue d) =
      h.cornerArcs x (h.simplicialComplex.next d) := by
  obtain ⟨t, π, h₁, h₂, -, h₄, hπ⟩ := h.exists_dartCoord_glue d hd
  rw [cornerArcs, cornerArcs, h₁, h₂, h₄, h.dartCoord_next, (apex_rot_flip _).1, (ends_next _).1]
  exact arcSum_eq_of_matched hx hπ (ends_ne _).2.2

/-- Glued darts have as many points. -/
theorem edgePoints_glue (d : Fin h.simplicialComplex.size) :
    h.edgePoints x (h.simplicialComplex.glue d) = h.edgePoints x d := by
  by_cases hd : h.simplicialComplex.kind d = .glued
  · obtain ⟨t, π, h₁, h₂, h₃, -, hπ⟩ := h.exists_dartCoord_glue d hd
    rw [edgePoints, edgePoints, h₁, h₂, h₃,
      edgeGaps_comm t (π _) (π _),
      hx.edgeGaps_eq t (h.dartCoord d).1 _ _ _ _ (hπ _ (ends_ne _).2.1) (hπ _ (ends_ne _).2.2)]
  · rw [h.simplicialComplex.glue_eq_self hd]

omit hx in
/-- Both darts of an edge have as many points. -/
theorem edgePoints_flip (d : Fin h.simplicialComplex.size) :
    h.edgePoints x (h.simplicialComplex.flip d) = h.edgePoints x d := by
  rw [edgePoints, edgePoints, h.dartCoord_flip, (ends_flip_rot _).1, (ends_flip_rot _).2.1,
    edgeGaps_comm]

omit hx in
/-- A dart and the next one are different. -/
theorem next_simplicialComplex_ne (d : Fin h.simplicialComplex.size) :
    h.simplicialComplex.next d ≠ d := fun e => by
  have := congrArg (fun d => (h.dartCoord d).2.1) e
  rw [h.dartCoord_next] at this
  exact (ends_ne _).1 (this.symm.trans (ends_next _).1)

/-- **The pattern of numbers of flat discs.** -/
abbrev numbersPattern (h : IsStageData v) (hx : IsLabelledNumbers v x) :
    h.simplicialComplex.Pattern where
  count := h.edgePoints x
  count_flip := h.edgePoints_flip
  count_glue := h.edgePoints_glue hx
  count_eq_zero_of_cap d hd := absurd hd (h.kind_simplicialComplex_ne_cap d)
  arc := triangleArc h.next_next_next_simplicialComplex (h.edgePoints_eq x)
  arc_arc := (isArcSystem_triangleArc h.next_next_next_simplicialComplex (h.edgePoints_eq x)
    h.next_simplicialComplex_ne).arc_arc
  arc_ne p e := (isArcSystem_triangleArc h.next_next_next_simplicialComplex (h.edgePoints_eq x)
    h.next_simplicialComplex_ne).dart_ne p (congrArg Sigma.fst e)
  sameRegion_arc := (isArcSystem_triangleArc h.next_next_next_simplicialComplex
    (h.edgePoints_eq x) h.next_simplicialComplex_ne).sameRegion
  between_arc := (isArcSystem_triangleArc h.next_next_next_simplicialComplex
    (h.edgePoints_eq x) h.next_simplicialComplex_ne).between
  arc_glue := triangleArc_reversePoint h.next_next_next_simplicialComplex (h.edgePoints_eq x)
    (h.edgePoints_glue hx) (h.cornerArcs_glue hx)

end Counts

/-! ### The discs at the points -/

/-- The place of a point in its tetrahedron: the points of an edge are equally spaced. -/
noncomputable def pointSpot (h : IsStageData v) (p : Point (h.edgePoints x)) : Fin 4 → ℝ :=
  LowDimensionalTopology.Tower.edgePoint (h.dartCoord p.1).2.1 (far (h.dartCoord p.1).2)
    (((p.2.1 : ℝ) + 1) / edgeGaps x (h.dartCoord p.1).1 (h.dartCoord p.1).2.1
      (far (h.dartCoord p.1).2))

/-- The point is in its tetrahedron, on its edge. -/
theorem pointSpot_mem (p : Point (h.edgePoints x)) :
    h.pointSpot p ∈ stdSimplex ℝ (Fin 4) ∧
      h.pointSpot p (apex (h.dartCoord p.1).2) = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := ends_ne (h.dartCoord p.1).2
  have hp : (p.2.1 : ℝ) + 1 ≤ edgeGaps x (h.dartCoord p.1).1 (h.dartCoord p.1).2.1
      (far (h.dartCoord p.1).2) := by
    rw [edgeGaps_dart]
    exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt p.2.2)
  have hN : (0 : ℝ) < (p.2.1 : ℝ) + 1 := by positivity
  refine ⟨⟨fun c => ?_, ?_⟩, ?_⟩
  · have hr : ((p.2.1 : ℝ) + 1) / edgeGaps x (h.dartCoord p.1).1 (h.dartCoord p.1).2.1
        (far (h.dartCoord p.1).2) ≤ 1 := (div_le_one (hN.trans_le hp)).2 hp
    have hr0 := div_nonneg hN.le (hN.le.trans hp)
    simp only [pointSpot, LowDimensionalTopology.Tower.edgePoint, Pi.add_apply, Pi.single_apply]
    split_ifs <;> linarith
  · simp [pointSpot, LowDimensionalTopology.Tower.edgePoint, Finset.sum_add_distrib]
  · simp [pointSpot, LowDimensionalTopology.Tower.edgePoint, h₂.symm, h₃.symm]

/-- The level of a type at a point. -/
theorem discLevel_pointSpot (p : Point (h.edgePoints x)) (k : Fin 7) :
    discLevel x (h.dartCoord p.1).1 k (h.pointSpot p) =
      discWeight x (h.dartCoord p.1).1 k (h.dartCoord p.1).2.1 +
        ((p.2.1 : ℝ) + 1) / (h.edgePoints x p.1 + 1 : ℕ) *
          (discWeight x (h.dartCoord p.1).1 k (far (h.dartCoord p.1).2) -
            discWeight x (h.dartCoord p.1).1 k (h.dartCoord p.1).2.1) := by
  rw [← edgeGaps_dart, discLevel_eq_sum]
  simp only [pointSpot, LowDimensionalTopology.Tower.edgePoint, Pi.add_apply, Pi.single_apply, add_mul,
    ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- A corner level at a point of the edge from the corner. -/
theorem cornerLevel_pointSpot (p : Point (h.edgePoints x)) :
    cornerLevel x (h.dartCoord p.1).1 (h.dartCoord p.1).2.1 (h.pointSpot p) = p.2.1 + 1 ∧
      cornerLevel x (h.dartCoord p.1).1 (far (h.dartCoord p.1).2) (h.pointSpot p) =
        h.edgePoints x p.1 - p.2.1 := by
  obtain ⟨h₁, -, -⟩ := ends_ne (h.dartCoord p.1).2
  have hg := h.edgeGaps_dart x p.1
  have hg' := hg
  rw [edgeGaps_comm] at hg'
  have hN : ((h.edgePoints x p.1 : ℝ) + 1) ≠ 0 := by positivity
  constructor <;>
  · simp only [cornerLevel, pointSpot, LowDimensionalTopology.Tower.edgePoint, Pi.add_apply, Pi.single_apply,
      add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, edgeGaps_self, hg, hg']
    push_cast
    field_simp
    ring

/-- The arcs round a corner of a face are those of the discs with its levels. -/
theorem exists_disc_of_corner (hd : IsDiscNumbers x) {t : Fin n} {e b : Fin 4} (hbe : b ≠ e)
    {i : ℕ} (hi : i < arcSum x (t, e) b) :
    ∃ (k : Fin 7) (j : ℕ), j < x (t, k.castLE (by norm_num)) ∧
      ∀ y : Fin 4 → ℝ, y e = 0 → ∑ c, y c = 1 → cornerLevel x t b y = i + 1 →
        discLevel x t k y = j + 1 := by
  have hf := hd.isFlatCoordinates
  by_cases hit : i < triangles x t b
  · exact ⟨⟨b.val, by omega⟩, i, hit, fun y _ _ hy => by simpa [discLevel, b.isLt] using hy⟩
  rw [show arcSum x (t, e) b = triangles x t b +
      ∑ m : Fin 3, if squareMate m e = b then squares x t m else 0 from
    hf.arcSum_eq (t := (t, false)) hbe.symm] at hi
  obtain ⟨l, hl⟩ : ∃ l, squareMate l e = b :=
    (by decide : ∀ a b : Fin 4, b ≠ a → ∃ l, squareMate l a = b) e b hbe
  rw [Finset.sum_eq_single l (fun m _ hm => if_neg fun hm' => hm ?_) (by simp), if_pos hl] at hi
  swap
  · exact (by decide : ∀ (a : Fin 4) (m l : Fin 3), squareMate m a = squareMate l a → m = l)
      e m l (hm'.trans hl.symm)
  have hne : squares x t l ≠ 0 := by omega
  have hlev : ∀ y : Fin 4 → ℝ, y e = 0 → ∑ c, y c = 1 → squareLevel x t l y =
      if IsNearSide l e then cornerLevel x t (squareMate l e) y - triangles x t (squareMate l e)
      else triangles x t (squareMate l e) + squares x t l + 1 -
        cornerLevel x t (squareMate l e) y := fun y he hs =>
    hf.squareLevel_face (t := (t, false)) (fun m hm => hf.squares_eq_zero (t := (t, false)) hne hm)
      he hs
  refine ⟨⟨l.val + 4, by omega⟩, if IsNearSide l e then i - triangles x t b
    else squares x t l - 1 - (i - triangles x t b),
    show _ < squares x t l by split_ifs <;> omega, fun y he hs hy => ?_⟩
  simp only [discLevel, show ¬ l.val + 4 < 4 by omega, dif_neg, not_false_iff, Nat.add_sub_cancel]
  rw [hlev y he hs, hl, hy]
  split_ifs
  · rw [Nat.cast_sub (by omega)]
    ring
  · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring

variable (hx : IsLabelledNumbers v x)
include hx

/-- The two ends of an arc lie on one disc. -/
theorem exists_disc_arc (p : Point (h.edgePoints x)) :
    ∃ (k : Fin 7) (j : ℕ), j < x ((h.dartCoord p.1).1, k.castLE (by norm_num)) ∧
      discLevel x (h.dartCoord p.1).1 k (h.pointSpot p) = j + 1 ∧
      discLevel x (h.dartCoord p.1).1 k (h.pointSpot ((h.numbersPattern hx).arc p)) = j + 1 := by
  obtain ⟨d, i⟩ := p
  have key : ∀ (q : Point (h.edgePoints x)), (h.dartCoord q.1).1 = (h.dartCoord d).1 →
      apex (h.dartCoord q.1).2 = apex (h.dartCoord d).2 →
      h.pointSpot q (apex (h.dartCoord d).2) = 0 ∧ ∑ c, h.pointSpot q c = 1 := fun q _ e =>
    ⟨e ▸ (h.pointSpot_mem q).2, (h.pointSpot_mem q).1.2⟩
  have hnext := h.dartCoord_next
  have h3 := h.next_next_next_simplicialComplex
  have hsum := h.edgePoints_eq x
  obtain ⟨hd₁, hd₂, hd₃⟩ := ends_ne (h.dartCoord d).2
  rcases lt_or_ge i.1 (h.cornerArcs x d) with hi | hi
  · obtain ⟨k, j, hj, hlev⟩ := exists_disc_of_corner hx.numbers hd₂ hi
    obtain ⟨ea, va⟩ := triangleArc_of_lt h3 hsum (p := ⟨d, i⟩) hi
    set q := (h.numbersPattern hx).arc ⟨d, i⟩
    have ec : h.dartCoord q.1 = ((h.dartCoord d).1,
        Simplicial.rot (Simplicial.flip (Simplicial.rot (Simplicial.flip (h.dartCoord d).2)))) := by
      rw [show q.1 = _ from ea, hnext, hnext]
    have et : (h.dartCoord q.1).1 = (h.dartCoord d).1 := by rw [ec]
    have ef : far (h.dartCoord q.1).2 = (h.dartCoord d).2.1 := by rw [ec]; exact (ends_next _).2.1
    refine ⟨k, j, hj, hlev _ (h.pointSpot_mem _).2 (h.pointSpot_mem _).1.2
      (h.cornerLevel_pointSpot _).1, ?_⟩
    obtain ⟨k₁, k₂⟩ := key q et (by rw [ec]; simp only [(apex_rot_flip _).1])
    refine hlev _ k₁ k₂ ?_
    have hc := (h.cornerLevel_pointSpot q).2
    rw [et, ef] at hc
    rw [hc, show q.2.1 = _ from va, show h.edgePoints x q.1 = _ from congrArg (h.edgePoints x) ea]
    have := h.edgePoints_eq x (h.simplicialComplex.next (h.simplicialComplex.next d))
    rw [h3] at this
    rw [Nat.cast_sub (by simp only; omega), Nat.cast_sub (by simp only; omega)]
    push_cast
    ring
  · have hs := hsum d
    have hi' : h.edgePoints x d - 1 - i.1 < h.cornerArcs x (h.simplicialComplex.next d) := by
      have := i.2
      omega
    rw [cornerArcs, hnext, (apex_rot_flip _).1, (ends_next _).1] at hi'
    obtain ⟨k, j, hj, hlev⟩ := exists_disc_of_corner hx.numbers hd₃ hi'
    obtain ⟨ea, va⟩ := triangleArc_of_le h3 hsum (p := ⟨d, i⟩) hi
    set q := (h.numbersPattern hx).arc ⟨d, i⟩
    have ec : h.dartCoord q.1 =
        ((h.dartCoord d).1, Simplicial.rot (Simplicial.flip (h.dartCoord d).2)) := by
      rw [show q.1 = _ from ea, hnext]
    have et : (h.dartCoord q.1).1 = (h.dartCoord d).1 := by rw [ec]
    have ea' : (h.dartCoord q.1).2.1 = far (h.dartCoord d).2 := by rw [ec]; exact (ends_next _).1
    have hcast : ((h.edgePoints x d - 1 - i.1 : ℕ) : ℝ) + 1 = h.edgePoints x d - i.1 := by
      have := i.2
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    refine ⟨k, j, hj, hlev _ (h.pointSpot_mem _).2 (h.pointSpot_mem _).1.2 ?_, ?_⟩
    · rw [hcast]
      exact (h.cornerLevel_pointSpot ⟨d, i⟩).2
    obtain ⟨k₁, k₂⟩ := key q et (by rw [ec]; exact (apex_rot_flip _).1)
    refine hlev _ k₁ k₂ ?_
    have hc := (h.cornerLevel_pointSpot q).1
    rw [et, ea'] at hc
    rw [hc, show q.2.1 = _ from va]

/-- The disc of a point: its type and its number. -/
noncomputable def pointDisc (h : IsStageData v) (hx : IsLabelledNumbers v x)
    (p : Point (h.edgePoints x)) : Fin 7 × ℕ :=
  ((h.exists_disc_arc hx p).choose, (h.exists_disc_arc hx p).choose_spec.choose)

/-- **A point lies on its disc.** -/
theorem discLevel_pointDisc (p : Point (h.edgePoints x)) :
    (h.pointDisc hx p).2 < x ((h.dartCoord p.1).1, (h.pointDisc hx p).1.castLE (by norm_num)) ∧
      discLevel x (h.dartCoord p.1).1 (h.pointDisc hx p).1 (h.pointSpot p) =
        (h.pointDisc hx p).2 + 1 :=
  ⟨(h.exists_disc_arc hx p).choose_spec.choose_spec.1,
    (h.exists_disc_arc hx p).choose_spec.choose_spec.2.1⟩

/-- **A point lies on no other disc.** -/
theorem pointDisc_eq {p : Point (h.edgePoints x)} {k : Fin 7} {j : ℕ}
    (hj : j < x ((h.dartCoord p.1).1, k.castLE (by norm_num)))
    (hk : discLevel x (h.dartCoord p.1).1 k (h.pointSpot p) = j + 1) :
    h.pointDisc hx p = (k, j) := by
  obtain ⟨hj', hk'⟩ := h.discLevel_pointDisc hx p
  obtain ⟨e₁, e₂⟩ := hx.numbers.eq_of_near (y := ⟨_, (h.pointSpot_mem p).1⟩) hj' hj
    (by rw [show ((⟨_, (h.pointSpot_mem p).1⟩ : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) =
      h.pointSpot p from rfl, hk']; norm_num)
    (by rw [show ((⟨_, (h.pointSpot_mem p).1⟩ : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) =
      h.pointSpot p from rfl, hk]; norm_num)
  exact Prod.ext e₁ e₂

/-- An arc keeps the disc and the tetrahedron. -/
theorem pointDisc_arc (p : Point (h.edgePoints x)) :
    (h.dartCoord ((h.numbersPattern hx).arc p).1).1 = (h.dartCoord p.1).1 ∧
      h.pointDisc hx ((h.numbersPattern hx).arc p) = h.pointDisc hx p := by
  have ht : (h.dartCoord ((h.numbersPattern hx).arc p).1).1 = (h.dartCoord p.1).1 :=
    (h.fst_eq_of_cellSetoid
      (cellSetoid_of_sameRegion ((h.numbersPattern hx).sameRegion_arc p))).symm
  refine ⟨ht, ?_⟩
  obtain ⟨k, j, hj, hk, hk'⟩ := h.exists_disc_arc hx p
  rw [h.pointDisc_eq hx hj hk]
  exact h.pointDisc_eq hx (by rwa [ht]) (by rwa [ht])

omit hx in
/-- A point and the same point from the other end of its edge are at one place. -/
theorem pointSpot_flip (d : Fin h.simplicialComplex.size) (i : Fin (h.edgePoints x d))
    (j : Fin (h.edgePoints x (h.simplicialComplex.flip d)))
    (hj : j.1 + i.1 + 1 = h.edgePoints x d) :
    h.pointSpot ⟨h.simplicialComplex.flip d, j⟩ = h.pointSpot ⟨d, i⟩ := by
  obtain ⟨h₁, -, -⟩ := ends_ne (h.dartCoord d).2
  have hg := h.edgeGaps_dart x d
  simp only [pointSpot, h.dartCoord_flip, (ends_flip_rot _).1, (ends_flip_rot _).2.1,
    edgeGaps_comm, hg, LowDimensionalTopology.Tower.edgePoint]
  have e : ((j.1 : ℝ) + 1) = (h.edgePoints x d + 1 : ℕ) - ((i.1 : ℝ) + 1) := by
    have := congrArg (Nat.cast : ℕ → ℝ) hj
    push_cast at this ⊢
    linarith
  rw [e, sub_div, div_self (by positivity), add_comm]
  ring_nf

/-- The other side of a point has its disc. -/
theorem pointDisc_flipPoint (p : Point (h.edgePoints x)) :
    (h.dartCoord ((h.numbersPattern hx).flipPoint p).1).1 = (h.dartCoord p.1).1 ∧
      h.pointDisc hx ((h.numbersPattern hx).flipPoint p) = h.pointDisc hx p := by
  obtain ⟨d, i⟩ := p
  have e₁ := Pattern.fst_flipPoint (h.numbersPattern hx) ⟨d, i⟩
  have e₂ := Pattern.val_flipPoint (h.numbersPattern hx) ⟨d, i⟩
  generalize (h.numbersPattern hx).flipPoint ⟨d, i⟩ = q at e₁ e₂ ⊢
  obtain ⟨d', j⟩ := q
  dsimp only at e₁ e₂
  subst e₁
  have e₃ : j.1 + i.1 + 1 = h.edgePoints x d := by
    have hi := i.2
    omega
  have ht : (h.dartCoord (h.simplicialComplex.flip d)).1 = (h.dartCoord d).1 := by
    rw [h.dartCoord_flip]
  refine ⟨ht, ?_⟩
  obtain ⟨hj, hk⟩ := h.discLevel_pointDisc hx ⟨d, i⟩
  exact h.pointDisc_eq hx (by rwa [ht]) (by rw [ht, h.pointSpot_flip d i j e₃]; exact hk)

/-- An edge meets a disc only where the disc separates its ends, and there once. -/
theorem val_add_eq_of_pointDisc (p : Point (h.edgePoints x)) :
    let k := (h.pointDisc hx p).1
    let t := (h.dartCoord p.1).1
    let a := (h.dartCoord p.1).2.1
    let b := far (h.dartCoord p.1).2
    (a ∈ separatedCorners k ↔ b ∉ separatedCorners k) ∧
      if a ∈ separatedCorners k then ((h.pointDisc hx p).2 : ℝ) = p.2.1 + discWeight x t k a
      else ((h.pointDisc hx p).2 : ℝ) = discWeight x t k a - p.2.1 - 2 := by
  intro k t a b
  obtain ⟨hj, hk⟩ := h.discLevel_pointDisc hx p
  have hs := isLevelSplit_discWeight hx.numbers t k
  have hj' : ((h.pointDisc hx p).2 : ℝ) + 1 ≤ x (t, k.castLE (by norm_num)) := by
    exact_mod_cast Nat.succ_le_of_lt hj
  have hj0 : (0 : ℝ) ≤ (h.pointDisc hx p).2 := Nat.cast_nonneg _
  rw [h.discLevel_pointSpot p k] at hk
  have hr : ((p.2.1 : ℝ) + 1) / (h.edgePoints x p.1 + 1 : ℕ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt p.2.2)
  have hr0 : (0 : ℝ) ≤ ((p.2.1 : ℝ) + 1) / (h.edgePoints x p.1 + 1 : ℕ) := by positivity
  by_cases ha : a ∈ separatedCorners k
  · have hb : b ∉ separatedCorners k := fun hb => by
      nlinarith [hs.nonpos a ha, hs.nonpos b hb]
    refine ⟨iff_of_true ha hb, ?_⟩
    rw [if_pos ha]
    have hw := discWeight_sub_eq_edgeGaps hx.numbers (k := k) (t := t)
      (lt_of_le_of_lt (Nat.zero_le _) hj) ⟨(a, b), ha, hb⟩
    rw [hw, h.edgeGaps_dart x p.1, div_mul_cancel₀ _ (by positivity)] at hk
    linarith
  · have hb : b ∈ separatedCorners k := by
      by_contra hb
      nlinarith [hs.le a ha, hs.le b hb]
    refine ⟨iff_of_false ha (not_not.2 hb), ?_⟩
    rw [if_neg ha]
    have hw := discWeight_sub_eq_edgeGaps hx.numbers (k := k) (t := t)
      (lt_of_le_of_lt (Nat.zero_le _) hj) ⟨(b, a), hb, ha⟩
    simp only at hw
    rw [edgeGaps_comm, h.edgeGaps_dart x p.1] at hw
    rw [show discWeight x t k b - discWeight x t k a = -((h.edgePoints x p.1 + 1 : ℕ) : ℝ) by
      linarith, mul_neg, div_mul_cancel₀ _ (by positivity)] at hk
    linarith

/-- A disc meets an edge once. -/
theorem eq_of_pointDisc_eq {p q : Point (h.edgePoints x)} (hd : p.1 = q.1)
    (hk : h.pointDisc hx p = h.pointDisc hx q) : p = q := by
  obtain ⟨d, i⟩ := p
  obtain ⟨d', j⟩ := q
  dsimp only at hd
  subst hd
  have hp := (h.val_add_eq_of_pointDisc hx ⟨d, i⟩).2
  have hq := (h.val_add_eq_of_pointDisc hx ⟨d, j⟩).2
  rw [← hk] at hq
  refine Point.ext_val rfl (Nat.cast_injective (R := ℝ) ?_)
  split_ifs at hp hq <;> linarith

/-- Points of one disc in one face are on one curve. -/
theorem sameCurve_of_apex_eq {p q : Point (h.edgePoints x)}
    (ht : (h.dartCoord p.1).1 = (h.dartCoord q.1).1)
    (hap : apex (h.dartCoord p.1).2 = apex (h.dartCoord q.1).2)
    (hk : h.pointDisc hx p = h.pointDisc hx q) : (h.numbersPattern hx).SameCurve p q := by
  have hinj : Function.Injective h.dartCoord := (edgeDartEquiv n).injective
  by_cases he : q.1 = p.1
  · exact h.eq_of_pointDisc_eq hx he.symm hk ▸ Pattern.SameCurve.refl _
  suffices e : (h.numbersPattern hx).arc p = q from e ▸ (h.numbersPattern hx).sameCurve_arc p
  set z := (h.numbersPattern hx).arc p
  obtain ⟨htz, hkz⟩ := h.pointDisc_arc hx p
  refine h.eq_of_pointDisc_eq hx ?_ (hkz.trans hk)
  have hz : z.1 ≠ p.1 := (isArcSystem_triangleArc h.next_next_next_simplicialComplex
    (h.edgePoints_eq x) h.next_simplicialComplex_ne).dart_ne p
  have hzap : apex (h.dartCoord p.1).2 = apex (h.dartCoord z.1).2 :=
    (h.apex_dartCoord_of_sameRegion ((h.numbersPattern hx).sameRegion_arc p)).symm
  have neq : ∀ {w : Point (h.edgePoints x)}, w.1 ≠ p.1 →
      (h.dartCoord w.1).1 = (h.dartCoord p.1).1 →
      (h.dartCoord w.1).2 ≠ (h.dartCoord p.1).2 := fun hw e e' => hw (hinj (Prod.ext e e'))
  have sp := (h.val_add_eq_of_pointDisc hx p).1
  have sz := (h.val_add_eq_of_pointDisc hx z).1
  have sq := (h.val_add_eq_of_pointDisc hx q).1
  rw [← hk] at sq
  rw [hkz] at sz
  obtain ⟨n₁, n₂, n₃⟩ := ends_next (h.dartCoord p.1).2
  have tri : ∀ {A B D : Prop}, (A ↔ ¬B) → (B ↔ ¬D) → (D ↔ ¬A) → False := fun {A B D} h₁ h₂ h₃ => by
    by_cases a : A
    · exact h₃.1 (Classical.byContradiction fun d => h₁.1 a (h₂.2 d)) a
    · exact a (h₁.2 fun b => h₂.1 b (h₃.2 a))
  refine hinj (Prod.ext (htz.trans ht) ?_)
  rcases eq_of_apex_eq _ _ hzap with e | e | e
  · exact absurd e (neq hz htz)
  · rcases eq_of_apex_eq _ _ hap with e' | e' | e'
    · exact absurd e' (neq he ht.symm)
    · exact e.trans e'.symm
    · rw [e] at sz
      rw [e'] at sq
      simp only [n₁, n₂, n₃] at sz sq
      exact (tri sp sz sq).elim
  · rcases eq_of_apex_eq _ _ hap with e' | e' | e'
    · exact absurd e' (neq he ht.symm)
    · rw [e] at sz
      rw [e'] at sq
      simp only [n₁, n₂, n₃] at sz sq
      exact (tri sp sq sz).elim
    · exact e.trans e'.symm

/-- **A curve is one flat disc.** -/
theorem sameCurve_numbersPattern_iff (p q : Point (h.edgePoints x)) :
    (h.numbersPattern hx).SameCurve p q ↔
      (h.dartCoord p.1).1 = (h.dartCoord q.1).1 ∧ h.pointDisc hx p = h.pointDisc hx q := by
  let P := h.numbersPattern hx
  constructor
  · intro hs
    induction hs with
    | rel a b e =>
      rcases e with rfl | rfl
      · exact ⟨(h.pointDisc_arc hx a).1.symm, (h.pointDisc_arc hx a).2.symm⟩
      · exact ⟨(h.pointDisc_flipPoint hx a).1.symm, (h.pointDisc_flipPoint hx a).2.symm⟩
    | refl => exact ⟨rfl, rfl⟩
    | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
    | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₁.2.trans ih₂.2⟩
  rintro ⟨ht, hk⟩
  have hcoord : ∀ w, (h.dartCoord (P.flipPoint w).1).2 = Simplicial.flip (h.dartCoord w.1).2 :=
    fun w => by rw [Pattern.fst_flipPoint, h.dartCoord_flip]
  have adj : ∀ a b : Point (h.edgePoints x), (h.dartCoord a.1).1 = (h.dartCoord b.1).1 →
      h.pointDisc hx a = h.pointDisc hx b →
      (apex (h.dartCoord a.1).2 = apex (h.dartCoord b.1).2 ∨
        apex (Simplicial.flip (h.dartCoord a.1).2) = apex (h.dartCoord b.1).2 ∨
        apex (h.dartCoord a.1).2 = apex (Simplicial.flip (h.dartCoord b.1).2) ∨
        apex (Simplicial.flip (h.dartCoord a.1).2) =
          apex (Simplicial.flip (h.dartCoord b.1).2)) → P.SameCurve a b := by
    intro a b ht hk hap
    obtain ⟨fa, fb⟩ := h.pointDisc_flipPoint hx a
    obtain ⟨ga, gb⟩ := h.pointDisc_flipPoint hx b
    rw [← hcoord a, ← hcoord b] at hap
    rcases hap with e | e | e | e
    · exact h.sameCurve_of_apex_eq hx ht e hk
    · exact (P.sameCurve_flipPoint a).trans
        (h.sameCurve_of_apex_eq hx (fa.trans ht) e (fb.trans hk))
    · exact (h.sameCurve_of_apex_eq hx (ht.trans ga.symm) e (hk.trans gb.symm)).trans
        (P.sameCurve_flipPoint b).symm
    · exact (P.sameCurve_flipPoint a).trans
        ((h.sameCurve_of_apex_eq hx (fa.trans (ht.trans ga.symm)) e
          (fb.trans (hk.trans gb.symm))).trans (P.sameCurve_flipPoint b).symm)
  rcases exists_apex_eq (h.dartCoord p.1).2 (h.dartCoord q.1).2 with e | e
  · exact adj p q ht hk e
  obtain ⟨za, zb⟩ := h.pointDisc_arc hx p
  have hz : apex (h.dartCoord (P.arc p).1).2 = apex (h.dartCoord p.1).2 ∧
      (h.dartCoord (P.arc p).1).2 ≠ (h.dartCoord p.1).2 := by
    refine ⟨?_, fun e' => ?_⟩
    · exact h.apex_dartCoord_of_sameRegion (P.sameRegion_arc p)
    · exact (isArcSystem_triangleArc h.next_next_next_simplicialComplex (h.edgePoints_eq x)
        h.next_simplicialComplex_ne).dart_ne p ((edgeDartEquiv n).injective (Prod.ext za e'))
  exact (P.sameCurve_arc p).trans (adj _ _ (za.trans ht) (zb.trans hk) (e _ hz.1 hz.2))

/-- **Every disc has a point on each edge across it.** -/
theorem exists_pointDisc_eq (d : Fin h.simplicialComplex.size) {k : Fin 7} {j : ℕ}
    (hj : j < x ((h.dartCoord d).1, k.castLE (by norm_num)))
    (hsep : (h.dartCoord d).2.1 ∈ separatedCorners k ↔
      far (h.dartCoord d).2 ∉ separatedCorners k) :
    ∃ i, h.pointDisc hx ⟨d, i⟩ = (k, j) := by
  suffices key : ∀ d : Fin h.simplicialComplex.size, ∀ t, (h.dartCoord d).1 = t →
      j < x (t, k.castLE (by norm_num)) → (h.dartCoord d).2.1 ∈ separatedCorners k →
      far (h.dartCoord d).2 ∉ separatedCorners k → ∃ i, h.pointDisc hx ⟨d, i⟩ = (k, j) by
    by_cases ha : (h.dartCoord d).2.1 ∈ separatedCorners k
    · exact key d _ rfl hj ha (hsep.1 ha)
    · obtain ⟨i, hi⟩ := key (h.simplicialComplex.flip d) (h.dartCoord d).1
        (by rw [h.dartCoord_flip]) hj
        (by rw [h.dartCoord_flip, (ends_flip_rot _).1]; exact not_not.1 (mt hsep.2 ha))
        (by rw [h.dartCoord_flip, (ends_flip_rot _).2.1]; exact ha)
      refine ⟨⟨h.edgePoints x d - 1 - i.1, by
        have := i.2; have := h.edgePoints_flip (x := x) d; omega⟩, ?_⟩
      rw [← hi]
      have e : (h.numbersPattern hx).flipPoint ⟨h.simplicialComplex.flip d, i⟩ =
          (⟨d, ⟨h.edgePoints x d - 1 - i.1, by
            have := i.2; have := h.edgePoints_flip (x := x) d; omega⟩⟩ : Point (h.edgePoints x)) :=
        Point.ext_val (by rw [Pattern.fst_flipPoint]; exact h.simplicialComplex.flip_flip d)
          (by rw [Pattern.val_flipPoint]; exact congrArg (· - 1 - i.1) (h.edgePoints_flip d))
      rw [← e]
      exact (h.pointDisc_flipPoint hx _).2
  intro d t ht hj ha hb
  subst ht
  obtain ⟨m, hm⟩ := exists_discWeight_eq_int (x := x) (h.dartCoord d).1 k (h.dartCoord d).2.1
  have hs := isLevelSplit_discWeight hx.numbers (h.dartCoord d).1 k
  have hw : discWeight x (h.dartCoord d).1 k (far (h.dartCoord d).2) -
      discWeight x (h.dartCoord d).1 k (h.dartCoord d).2.1 =
        edgeGaps x (h.dartCoord d).1 (h.dartCoord d).2.1 (far (h.dartCoord d).2) :=
    discWeight_sub_eq_edgeGaps hx.numbers (lt_of_le_of_lt (Nat.zero_le _) hj)
      ⟨((h.dartCoord d).2.1, far (h.dartCoord d).2), ha, hb⟩
  rw [h.edgeGaps_dart x d] at hw
  have hm0 : m ≤ 0 := by exact_mod_cast (hm ▸ hs.nonpos _ ha : (m : ℝ) ≤ 0)
  have hj' : (j : ℝ) + 1 ≤ x ((h.dartCoord d).1, k.castLE (by norm_num)) := by exact_mod_cast hj
  have hlt : (j : ℤ) - m < h.edgePoints x d := by
    have := hs.le _ hb
    push_cast at hw
    rw [hm] at hw
    have : ((j : ℤ) - m : ℝ) < (h.edgePoints x d : ℝ) := by push_cast; linarith
    exact_mod_cast this
  refine ⟨⟨((j : ℤ) - m).toNat, by omega⟩, h.pointDisc_eq hx hj ?_⟩
  rw [h.discLevel_pointSpot]
  simp only
  rw [hw, div_mul_cancel₀ _ (by positivity), hm]
  have : ((((j : ℤ) - m).toNat : ℤ) : ℝ) = (j : ℝ) - m := by
    rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
  push_cast at this
  linarith

omit hx in
/-- The side at every point of a side choice on the discs: whether the dart crosses to the
chosen side. -/
noncomputable def sideSign (h : IsStageData v) (hx : IsLabelledNumbers v x)
    (σ : Fin n → Fin 7 → ℕ → Bool) (p : Point (h.edgePoints x)) : Bool :=
  σ (h.dartCoord p.1).1 (h.pointDisc hx p).1 (h.pointDisc hx p).2 ==
    decide ((h.dartCoord p.1).2.1 ∈ separatedCorners (h.pointDisc hx p).1)

/-- **Glued points are at one place** in the space of weights on the labels. -/
theorem placeMap_pointSpot_gluePoint (p : Point (h.edgePoints x))
    (hp : h.simplicialComplex.kind p.1 = .glued) :
    placeMap v (h.dartCoord ((h.numbersPattern hx).gluePoint p).1).1
        (h.pointSpot ((h.numbersPattern hx).gluePoint p)) =
      placeMap v (h.dartCoord p.1).1 (h.pointSpot p) := by
  set g := (h.numbersPattern hx).gluePoint p
  have e : g.1 = h.simplicialComplex.glue p.1 := Pattern.fst_gluePoint _ _
  have val : g.2.1 = h.edgePoints x p.1 - 1 - p.2.1 :=
    Pattern.val_gluePoint (P := h.numbersPattern hx) hp
  obtain ⟨t, π, h₁, h₂, h₃, -, hπ⟩ := h.exists_dartCoord_glue p.1 hp
  rw [← e] at h₁ h₂ h₃
  have hn : h.edgePoints x g.1 = h.edgePoints x p.1 := by rw [e]; exact h.edgePoints_glue hx _
  have hg := h.edgeGaps_dart x g.1
  rw [h₁, h₂, h₃, hn] at hg
  simp only [pointSpot, placeMap_edgePoint, h.edgeGaps_dart x p.1, h₁, h₂, h₃, hg, val,
    hπ _ (ends_ne _).2.1, hπ _ (ends_ne _).2.2]
  rw [add_comm]
  have hp' := p.2.2
  have hc : ((h.edgePoints x p.1 - 1 - p.2.1 : ℕ) : ℝ) + 1 =
      (h.edgePoints x p.1 + 1 : ℕ) - ((p.2.1 : ℝ) + 1) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hc, sub_div, div_self (by positivity)]
  ring_nf

end IsStageData

end NormalSurfaces.Knottedness
