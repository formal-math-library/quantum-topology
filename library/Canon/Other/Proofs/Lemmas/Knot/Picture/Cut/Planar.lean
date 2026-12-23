import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.RimCode
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.SlotPlanarity

/-!
# Pieces are planar

The pairing by the strands of a piece of the picture of a link in general position is planar. The
outer circle of the region and the rims of its disc holes are drawn as further components; the
diagram of this link is planar and contains the piece.

## Main results

* `Canon.Link.IsPiece.isPlanarPairing`: the planarity of pieces.
-/

noncomputable section

open Set Function Real

namespace Canon

/-- The corners of a cyclic numbering by four. -/
lemma finCast_finRotate_four {n : ℕ} (h : n = 4) (j : Fin n) :
    Fin.cast h (finRotate n j) = Fin.cast h j + 1 := by
  subst h
  simp [finRotate_apply]

/-- The holes that are discs. -/
def PictureHole.IsDisc (H : PictureHole) : Prop := ∃ c r, H = .disc c r

namespace Link

variable {L : Link} {d : ℕ} {k : Fin d → ℕ} {l n : ℕ} {R : PictureRegion d}
  {hole : ∀ i, Fin (k i) → PictureEnd} {rim : Fin l → PictureEnd}
  {circle : Fin n → Set (EuclideanSpace ℝ (Fin 3))}
  {arc : ArcCode.Point k l → ArcCode.Point k l}

/-- The boundary circles of a region: its disc holes, and `none` for its rim. -/
abbrev RegionCircle (R : PictureRegion d) : Type := Option {i // (R.hole i).IsDisc}

namespace IsPiece

variable (h : L.IsPiece R hole rim circle arc)

/-- The circle round a boundary of a region. -/
def circleCentre : RegionCircle R → ℝ × ℝ
  | none => R.centre
  | some i => i.2.choose

/-- The radius of the circle round a boundary of a region. -/
def circleRadius : RegionCircle R → ℝ
  | none => R.radius
  | some i => i.2.choose_spec.choose

/-- The number of ends on a boundary circle of a region. -/
def circleSize (k : Fin d → ℕ) (l : ℕ) : RegionCircle R → ℕ
  | none => l
  | some i => k i.1

/-- The ends on a boundary circle of a region. -/
def circleEnds (hole : ∀ i, Fin (k i) → PictureEnd) (rim : Fin l → PictureEnd) :
    ∀ a : RegionCircle R, Fin (circleSize k l a) → PictureEnd
  | none => rim
  | some i => hole i.1

lemma hole_eq (i : {i // (R.hole i).IsDisc}) :
    R.hole i.1 = .disc (circleCentre (some i)) (circleRadius (some i)) :=
  i.2.choose_spec.choose_spec

lemma mem_carrier (i : {i // (R.hole i).IsDisc}) {P : ℝ × ℝ}
    (hP : (P.1 - (circleCentre (some i)).1) ^ 2 + (P.2 - (circleCentre (some i)).2) ^ 2 =
      circleRadius (some i) ^ 2) : P ∈ (R.hole i.1).carrier := by
  rw [hole_eq i]
  exact hP.le

open Classical in
/-- The boundary circles of the region of a piece as rims over the link. -/
def rimData : L.RimData (RegionCircle R) where
  centre := circleCentre
  radius := circleRadius
  size := circleSize k l
  ends := circleEnds hole rim
  height := 1 + ∑ a, ∑ j, |(circleEnds hole rim a j).1 2|
  radius_pos
    | none => h.proper.radius_pos
    | some i => h.proper.hole_radius_pos i.1 _ _ (hole_eq i)
  isRimList
    | none => h.isRimList
    | some i => by
      have := h.isHoleList i.1
      rw [hole_eq i] at this
      exact this
  apart a b P ha hb := by
    rcases a with _ | i <;> rcases b with _ | j
    · rfl
    · exact absurd (h.proper.subset j.1 (mem_carrier j hb)) (not_lt.2 ha.ge)
    · exact absurd (h.proper.subset i.1 (mem_carrier i ha)) (not_lt.2 hb.ge)
    · refine congrArg some (Subtype.ext ?_)
      by_contra hne
      exact Set.disjoint_left.1 (h.proper.disjoint hne) (mem_carrier i ha) (mem_carrier j hb)
  height_lt a j := by
    refine lt_of_le_of_lt (le_abs_self _) ((Finset.single_le_sum
      (f := fun j => |(circleEnds hole rim a j).1 2|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans_lt ?_)
    have := Finset.single_le_sum (f := fun a => ∑ j, |(circleEnds hole rim a j).1 2|)
      (fun a _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ a)
    linarith

include h

/-- The ends of a piece are on the link. -/
lemma exists_curve_eq (x : ArcCode.Point k l) : ∃ i s, L.curve i s = (setsOff hole rim x).1 := by
  rcases x with ⟨i, j⟩ | o
  · have hl := h.isHoleList i
    cases hH : R.hole i with
    | disc c r =>
      rw [hH] at hl
      obtain ⟨i', s, hs, -⟩ := hl.1 j
      exact ⟨i', s, hs⟩
    | crossing P =>
      rw [hH] at hl
      obtain ⟨hk, u, w, positive, -, -, -, -, -, -, he⟩ := hl
      have h' := he j
      generalize Fin.cast hk j = s at h'
      show ∃ i' t, L.curve i' t = (hole i j).1
      rw [h']
      fin_cases s <;> exact ⟨_, _, rfl⟩
  · obtain ⟨i', s, hs, -⟩ := h.isRimList.1 o
    exact ⟨i', s, hs⟩

/-- Over a point on a boundary circle lies one end. -/
lemma eq_of_point_eq {x y : ArcCode.Point k l}
    (hx : Sum.elim (fun z => (R.hole z.1).IsDisc) (fun _ => True) x)
    (hxy : (setsOff hole rim y).1 = (setsOff hole rim x).1) : y = x := by
  rcases x with ⟨i, a⟩ | o <;> rcases y with ⟨i', a'⟩ | o' <;>
    simp only [setsOff, Sum.elim_inl, Sum.elim_inr] at hxy
  · obtain rfl : i' = i := by
      by_contra hne
      refine Set.disjoint_left.1 (h.proper.disjoint hne) ((h.isHoleList i').shadow_mem a') ?_
      rw [hxy]
      exact (h.isHoleList i).shadow_mem a
    obtain ⟨c, r, hH⟩ := hx
    have hl := h.isHoleList i'
    rw [hH] at hl
    obtain rfl : a' = a := IsRimList.injective_shadow hl (h.proper.hole_radius_pos i' c r hH)
      (by simp only [hxy])
    rfl
  · refine absurd (h.proper.subset i ((h.isHoleList i).shadow_mem a)) ?_
    rw [← hxy]
    exact h.isRimList.notMem_openRoundDisc o'
  · refine absurd (h.proper.subset i' ((h.isHoleList i').shadow_mem a')) ?_
    rw [hxy]
    exact h.isRimList.notMem_openRoundDisc o
  · obtain rfl : o' = o :=
      h.isRimList.injective_shadow h.proper.radius_pos (by simp only [hxy])
    rfl

open Classical in
/-- The pairing of a piece of a link in general position is planar. -/
theorem isPlanarPairing (hL : L.IsGeneric) : ArcCode.IsPlanarPairing k l arc := by
  classical
  let C := h.rimData
  have hgen := C.isGeneric hL
  obtain ⟨D, hD⟩ := hgen.exists_isProjectionOf
  obtain ⟨V⟩ := hD.nonempty_visits
  choose σ hσ using C.exists_seams V
  have hσF : ∀ a j, C.link.curve (V.strand (σ a j, false)).1 (V.strand (σ a j, false)).2 =
      (C.ends a j).1 := fun a j => (hσ a j).2.1
  -- the crossings in holes
  have hcrossEx : ∀ i, ¬ (R.hole i).IsDisc → ∃ (hk : k i = 4) (c : Fin D.numCrossings), ∀ j,
      C.link.curve (V.slotParam (c, Fin.cast hk j)).1 (V.slotParam (c, Fin.cast hk j)).2 =
          (hole i j).1 ∧ D.isOutgoing (c, Fin.cast hk j) = (hole i j).2 := fun i hi => by
    have hl := h.isHoleList i
    cases hH : R.hole i with
    | disc c r => exact absurd ⟨c, r, hH⟩ hi
    | crossing P =>
      rw [hH] at hl
      exact C.exists_crossing V hl
  choose hfour cr hcr using hcrossEx
  let φ : ArcCode.Point k l → Fin D.numCrossings × Fin 4 := Sum.elim
    (fun y => if hy : (R.hole y.1).IsDisc then
        (σ (some ⟨y.1, hy⟩) y.2, if (hole y.1 y.2).2 then 2 else 0)
      else (cr y.1 hy, Fin.cast (hfour y.1 hy) y.2))
    fun o => (σ none o, if (rim o).2 then 0 else 2)
  have hφ : ∀ x, C.link.curve (V.slotParam (φ x)).1 (V.slotParam (φ x)).2 =
      (setsOff hole rim x).1 ∧ D.isOutgoing (φ x) = (setsOff hole rim x).2 := by
    rintro (⟨i, j⟩ | o)
    · by_cases hy : (R.hole i).IsDisc
      · simp only [φ, Sum.elim_inl, dif_pos hy, setsOff]
        cases hf : (hole i j).2 <;>
          exact ⟨hσF (some ⟨i, hy⟩) j, rfl⟩
      · simp only [φ, Sum.elim_inl, dif_neg hy, setsOff]
        exact hcr i hy j
    · simp only [φ, Sum.elim_inr, setsOff]
      cases hf : (rim o).2 <;> exact ⟨hσF none o, rfl⟩
  have hne : ∀ x, arc x ≠ x := fun x e => by
    have := h.arc_flag x
    rw [e] at this
    simp at this
  refine ArcCode.isPlanarPairing_of_slots hD.isPlanar h.arc_arc hne φ
    (fun x y e => h.setsOff_injective (Prod.ext ?_ ?_)) (fun i => (R.hole i).IsDisc)
    ?_ ?_ ?_ ?_ ?_
  · rw [← (hφ x).1, ← (hφ y).1, e]
  · rw [← (hφ x).2, ← (hφ y).2, e]
  · -- a seam serves one end
    intro x hx y hyx
    refine h.eq_of_point_eq hx ?_
    obtain ⟨a, j, hj, hlow⟩ : ∃ a j, (φ x).1 = σ a j ∧ (C.ends a j).1 = (setsOff hole rim x).1 := by
      rcases x with ⟨i, j⟩ | o
      · exact ⟨some ⟨i, hx⟩, j, by simp [φ, show (R.hole i).IsDisc from hx], rfl⟩
      · exact ⟨none, o, rfl, rfl⟩
    have hy := (hφ y).1
    simp only [LinkDiagram.Visits.slotParam, hyx.trans hj] at hy
    cases hb : LinkDiagram.isUpper (φ y) <;> rw [hb] at hy
    · rw [← hy, hσF a j, hlow]
    · obtain ⟨i', s', hs'⟩ := h.exists_curve_eq y
      rw [(hσ a j).1, ← hs', C.curve_rim] at hy
      exact absurd hy (C.rimCurve_ne_curve a _ i' s')
  · -- strands are edges
    suffices key : ∀ x, (setsOff hole rim x).2 = true → D.edge (φ x) = φ (arc x) by
      intro x
      cases hx : (setsOff hole rim x).2 with
      | true => exact key x hx
      | false =>
        have := key (arc x) (by rw [h.arc_flag, hx]; rfl)
        rw [h.arc_arc] at this
        rw [← this, D.edge_edge]
    intro x hx
    refine C.edge_eq_of_runsThrough V (h.runsThrough x hx) h.simple ?_ (hφ x).1
      ((hφ x).2.trans hx) (hφ _).1 (by rw [(hφ _).2, h.arc_flag, hx]; rfl)
    rintro (_ | a) P hP hc
    · exact absurd hP.1 (not_lt.2 hc.ge)
    · exact hP.2 (mem_iUnion.2 ⟨a.1, mem_carrier a hc⟩)
  · -- the edges along the circles
    have hside' : ∀ a j, D.edge (σ a j, if (C.ends a j).2 then 3 else 1) =
        (σ a (finRotate _ j), if (C.ends a (finRotate _ j)).2 then 1 else 3) := fun a j =>
      (hσ a j).2.2.2
    rintro (⟨i, j⟩ | o) hx
    · have hx' : (R.hole i).IsDisc := hx
      have e := hside' (some ⟨i, hx'⟩) j
      have e₁ : ((φ (.inl ⟨i, j⟩)).1, (φ (.inl ⟨i, j⟩)).2 + 1) =
          (σ (some ⟨i, hx'⟩) j, if (hole i j).2 then (3 : Fin 4) else 1) := by
        simp only [φ, Sum.elim_inl, dif_pos hx']
        cases (hole i j).2 <;> rfl
      have e₂ : ∀ j', ((φ (.inl ⟨i, j'⟩)).1, (φ (.inl ⟨i, j'⟩)).2 + 3) =
          (σ (some ⟨i, hx'⟩) j', if (hole i j').2 then (1 : Fin 4) else 3) := fun j' => by
        simp only [φ, Sum.elim_inl, dif_pos hx']
        cases (hole i j').2 <;> rfl
      exact (congrArg D.edge e₁).trans (e.trans (e₂ _).symm)
    · have e := congrArg D.edge (hside' none ((finRotate l).symm o))
      rw [D.edge_edge] at e
      have e₁ : ∀ o', ((φ (.inr o')).1, (φ (.inr o')).2 + 1) =
          (σ none o', if (rim o').2 then (1 : Fin 4) else 3) := fun o' => by
        simp only [φ, Sum.elim_inr]
        cases (rim o').2 <;> rfl
      have e₂ : ∀ o', ((φ (.inr o')).1, (φ (.inr o')).2 + 3) =
          (σ none o', if (rim o').2 then (3 : Fin 4) else 1) := fun o' => by
        simp only [φ, Sum.elim_inr]
        cases (rim o').2 <;> rfl
      refine (congrArg D.edge (e₁ o)).trans (Eq.trans ?_ (e₂ ((finRotate l).symm o)).symm)
      refine Eq.trans (congrArg D.edge ?_) e.symm
      show (σ none o, _) = (σ none (finRotate l ((finRotate l).symm o)),
        if (rim (finRotate l ((finRotate l).symm o))).2 then (1 : Fin 4) else 3)
      rw [Equiv.apply_symm_apply]
  · intro i hi j
    show φ (.inl ⟨i, finRotate _ j⟩) = _
    simp only [φ, Sum.elim_inl, dif_neg hi, UnorientedDiagram.turn]
    rw [finCast_finRotate_four]
  · intro i hi j j'
    simp only [φ, Sum.elim_inl, dif_neg hi]

end IsPiece

end Link

end Canon
