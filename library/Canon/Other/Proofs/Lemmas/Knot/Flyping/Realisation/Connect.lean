import Canon.Other.Proofs.Lemmas.Knot.Flyping.Realisation.Cut

/-!
# The triangles over one region are connected

Outside the box all squares lie in one region. Moving the squares into the box keeps their
regions and the steps between neighbours, so the triangles of the cut surfaces over one region
are joined through common edges.

## Main definitions

* `Canon.UnorientedDiagram.Layout.cutRegion`: the cut triangles over the region of a square.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.isConnected_cutRegion`.
-/

noncomputable section

namespace Canon.UnorientedDiagram.Layout

open Finset TriangleSurface
open scoped Fin.NatCast

variable {D : UnorientedDiagram} (P : D.Layout)

open Classical in
/-- The cut triangles over the region of a square. -/
def cutRegion (s : ℤ × ℤ) : Finset (Finset (Spot D × Fin 4)) :=
  ((cells D).filter fun a => P.SameRegion a.1 s).image P.cutTriangle ∪
    (univ.filter fun k : Fin D.numCrossings × Fin 4 =>
      P.SameRegion (squareAt (P.crossingPoint k.1) k.2) s).image P.cutWall

/-- A square moved into the box. -/
def intoBox (D : UnorientedDiagram) (s : ℤ × ℤ) : ℤ × ℤ :=
  (max (-4) (min s.1 (boxEnd D - 1)), max (-4) (min s.2 (boxEnd D - 1)))

variable {P}

/-- The cut triangles over the region of a square. -/
theorem mem_cutRegion {s : ℤ × ℤ} {x : Finset (Spot D × Fin 4)} : x ∈ P.cutRegion s ↔
    (∃ a ∈ cells D, P.SameRegion a.1 s ∧ P.cutTriangle a = x) ∨
      ∃ k : Fin D.numCrossings × Fin 4,
        P.SameRegion (squareAt (P.crossingPoint k.1) k.2) s ∧ P.cutWall k = x := by
  classical simp [cutRegion, and_assoc]

/-- The moved square is in the box. -/
theorem intoBox_mem (s : ℤ × ℤ) : intoBox D s ∈ box D := by
  have : (0 : ℤ) ≤ boxEnd D := by unfold boxEnd; positivity
  simp [intoBox, box]
  omega

/-- A square of the box stays. -/
theorem intoBox_of_mem {s : ℤ × ℤ} (hs : s ∈ box D) : intoBox D s = s := by
  simp [box] at hs
  simp [intoBox, Prod.ext_iff]
  omega

/-- The region at a lattice point of a quadrant is that of the quadrant it names. -/
theorem sameRegion_tag (v : ℤ × ℤ) (q : Fin 4) :
    P.SameRegion (squareAt v q) (squareAt v (P.tag v q)) := by
  by_cases h : ∃ d, P.IsSide v d
  · simp only [tag]
    split_ifs with h0 h1 h2 h3
    · exact .refl _
    · have := sameRegion_arc (P := P) v q 1 fun j hj => by
        obtain rfl : j = 0 := by omega
        simpa using h0
      rwa [show ((1 : ℕ) : Fin 4) = 1 from rfl] at this
    · have := sameRegion_arc (P := P) v q 2 fun j hj => by
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
        · simpa using h0
        · exact h1
      rwa [show ((2 : ℕ) : Fin 4) = 2 from rfl] at this
    · have := sameRegion_arc (P := P) v q 3 fun j hj => by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
        · simpa using h0
        · exact h1
        · exact h2
      rwa [show ((3 : ℕ) : Fin 4) = 3 from rfl] at this
    · exfalso
      obtain ⟨d, hd⟩ := h
      rcases (show d = q ∨ d = q - 1 ∨ d = q - 2 ∨ d = q - 3 by omega) with e | e | e | e <;>
        subst e <;> contradiction
  · have h0 : ∀ d, ¬P.IsSide v d := fun d hd => h ⟨d, hd⟩
    have := sameRegion_arc (P := P) v q (q : ℕ) fun j _ => h0 _
    rw [Fin.cast_val_eq_self, sub_self] at this
    simpa [tag, h0] using this

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- Along a line outside the drawing the squares are in one region. -/
private theorem sameRegion_line (c : ℤ) (hc : c + 1 ≤ -3 ∨ 20 * (D.numCrossings : ℤ) + 1 ≤ c) :
    ∀ a b : ℤ, P.SameRegion (a, c) (b, c) ∧ P.SameRegion (c, a) (c, b) := by
  have h1 : ∀ a : ℤ, P.SameRegion (a, c) (a + 1, c) := fun a =>
    .rel _ _ ⟨(a + 1, c), 1, fun h => by
      have := hP.isSide_bounds h
      have := hP.isSide_bounds ((isSide_add _ _).2 h)
      simp [axisVector] at *; omega, by simp [squareAt], by simp [squareAt]⟩
  have h2 : ∀ a : ℤ, P.SameRegion (c, a) (c, a + 1) := fun a =>
    SameRegion.symm (.rel (c, a + 1) (c, a) ⟨(c, a + 1), 0, fun h => by
      have := hP.isSide_bounds h
      have := hP.isSide_bounds ((isSide_add _ _).2 h)
      simp [axisVector] at *; omega, by simp [squareAt], by simp [squareAt]⟩)
  suffices h : ∀ a : ℤ, P.SameRegion (0, c) (a, c) ∧ P.SameRegion (c, 0) (c, a) from fun a b =>
    ⟨(h a).1.symm.trans (h b).1, (h a).2.symm.trans (h b).2⟩
  intro a
  induction a using Int.induction_on with
  | zero => exact ⟨.refl _, .refl _⟩
  | succ i ih => exact ⟨ih.1.trans (h1 i), ih.2.trans (h2 i)⟩
  | pred i ih =>
    refine ⟨ih.1.trans (SameRegion.symm ?_), ih.2.trans (SameRegion.symm ?_)⟩
    · simpa using h1 (-i - 1)
    · simpa using h2 (-i - 1)

/-- **Outside the box all squares lie in one region.** -/
theorem sameRegion_outside {s t : ℤ × ℤ} (hs : s ∉ box D) (ht : t ∉ box D) :
    P.SameRegion s t := by
  suffices h : ∀ u, u ∉ box D → P.SameRegion u (-5, -5) from (h s hs).trans (h t ht).symm
  rintro ⟨x, y⟩ hu
  simp [box, boxEnd] at hu
  by_cases hx : x < -4 ∨ 20 * (D.numCrossings : ℤ) + 4 ≤ x
  · exact ((sameRegion_line hP x (by omega) y (-5)).2).trans
      (sameRegion_line hP (-5) (by omega) x (-5)).1
  · exact ((sameRegion_line hP y (by omega) x (-5)).1).trans
      (sameRegion_line hP (-5) (by omega) y (-5)).2

/-- Neighbours move to one square or to neighbours. -/
private theorem intoBox_beside {a b : ℤ × ℤ} (h : P.Beside a b) :
    intoBox D a = intoBox D b ∨ P.Beside (intoBox D a) (intoBox D b) := by
  obtain ⟨v, d, hs, rfl, rfl⟩ := h
  by_cases e : intoBox D (squareAt v d) = intoBox D (squareAt v (d - 1))
  · exact .inl e
  refine .inr ⟨cornerPoint (intoBox D (squareAt v d)) d, d, fun hd => ?_,
    (squareAt_cornerPoint _ _).symm, ?_⟩
  · have hv : cornerPoint (intoBox D (squareAt v d)) d ≠ v := fun e' => hs (e' ▸ hd)
    have := hP.isSide_bounds hd
    have := hP.isSide_bounds ((isSide_add _ _).2 hd)
    fin_cases d <;>
      simp [intoBox, boxEnd, squareAt, cornerPoint, axisVector, Prod.ext_iff] at * <;> omega
  · fin_cases d <;> simp [intoBox, squareAt, cornerPoint, Prod.ext_iff] at e ⊢ <;> omega

omit hP in
/-- A triangle of a cell over a region is one of its cut triangles. -/
private theorem cutTriangle_mem {a : (ℤ × ℤ) × Fin 4} (ha : a ∈ cells D) {s : ℤ × ℤ}
    (h : P.SameRegion a.1 s) : P.cutTriangle a ∈ P.cutRegion s :=
  mem_cutRegion.2 (.inl ⟨a, ha, h, rfl⟩)

/-- Cells on the two sides of a side that is not drawn share an edge. -/
private theorem adj_across {s : ℤ × ℤ} {a : (ℤ × ℤ) × Fin 4} (ha : a ∈ cells D)
    (h : P.SameRegion a.1 s) (hs : ¬P.IsSide (cornerPoint a.1 a.2) a.2) :
    Relation.ReflTransGen (Adj (P.cutRegion s) fun _ => True) (P.cutTriangle a)
      (P.cutTriangle (squareAt (cornerPoint a.1 a.2) (a.2 - 1), a.2 + 2)) := by
  obtain ⟨t, j⟩ := a
  set v := cornerPoint t j with hv
  set t' := squareAt v (j - 1) with ht'
  have hw : cornerPoint t (j + 1) = v + axisVector j := cornerPoint_add_one t j
  have hv' : cornerPoint t' (j + 2) = v + axisVector j := by
    rw [ht', ← (squareAt_add v j).2, cornerPoint_squareAt]
  have hv'' : cornerPoint t' (j + 2 + 1) = v := by
    rw [cornerPoint_add_one, hv', axisVector_add_two, add_neg_cancel_right]
  have ha' : (t', j + 2) ∈ cells D := by
    rw [mem_cells, hv', show j + 2 - 1 = j + 1 by omega, (squareAt_add v j).1, hv,
      squareAt_cornerPoint]
    exact (mem_cells.1 ha).symm
  have hoff : ∀ (u : ℤ × ℤ) (d : Fin 4), ¬P.IsSide u d → ∀ c, u ≠ P.crossingPoint c :=
    fun u d h c e => h (e ▸ hP.isSide_crossingPoint c d)
  have hs' : ¬P.IsSide (v + axisVector j) (j + 2) := (isSide_add v j).not.2 hs
  have e1 : P.secondCorner (t', j + 2) = P.firstCorner (t, j) := by
    simp only [firstCorner, secondCorner, cutCorner, ← hv, hv'', spotAt_of_forall_ne (hoff v j hs)]
    rw [show j + 2 + 1 = j - 1 by omega, tag_sub_one hs]
  have e2 : P.firstCorner (t', j + 2) = P.secondCorner (t, j) := by
    simp only [firstCorner, secondCorner, cutCorner, hw, hv',
      spotAt_of_forall_ne (hoff _ _ hs')]
    rw [← tag_sub_one hs', show j + 2 - 1 = j + 1 by omega]
  have hr : P.SameRegion t' s := SameRegion.trans
    (SameRegion.symm (.rel _ _ ⟨v, j, hs, (squareAt_cornerPoint t j).symm, rfl⟩)) h
  refine .single ⟨cutTriangle_mem ha h, cutTriangle_mem ha' hr,
    {P.firstCorner (t, j), P.secondCorner (t, j)}, mem_edges.2 ⟨card_pair (corners_ne _).2.2, _,
      cutTriangle_mem ha h, by simp [cutTriangle]⟩, trivial, by simp [cutTriangle],
    by simp [cutTriangle, insert_subset_iff, e1, e2]⟩

/-- The triangles of one square of the box are joined. -/
private theorem adj_square {s t : ℤ × ℤ} (ht : t ∈ box D) (h : P.SameRegion t s) (i j : Fin 4) :
    Relation.ReflTransGen (Adj (P.cutRegion s) fun _ => True) (P.cutTriangle (t, i))
      (P.cutTriangle (t, j)) := by
  have hcell : ∀ l : Fin 4, (t, l) ∈ cells D := fun l => mem_cells.2 (.inl ht)
  have hnext : ∀ l : Fin 4, Relation.ReflTransGen (Adj (P.cutRegion s) fun _ => True)
      (P.cutTriangle (t, l)) (P.cutTriangle (t, l + 1)) := fun l => by
    by_cases hc : ∃ c, cornerPoint t (l + 1) = P.crossingPoint c
    · obtain ⟨c, hc⟩ := hc
      have hsq : squareAt (P.crossingPoint c) (l + 1) = t := by rw [← hc, squareAt_cornerPoint]
      have hw : P.cutWall (c, l + 1) ∈ P.cutRegion s :=
        mem_cutRegion.2 (.inr ⟨(c, l + 1), by simpa [hsq] using h, rfl⟩)
      have key : ∀ b q d, cornerPoint t q = P.crossingPoint c → q = l + 1 →
          P.cutCorner (cornerPoint t q) q d ∈ P.cutTriangle (t, b) →
          Adj (P.cutRegion s) (fun _ => True) (P.cutTriangle (t, b)) (P.cutWall (c, l + 1)) := by
        intro b q d hq hql hm
        refine ⟨cutTriangle_mem (hcell b) h, hw,
          {cutHub D t, P.cutCorner (cornerPoint t q) q d}, mem_edges.2
          ⟨card_pair (cutHub_ne_cutCorner _ _ _ _), _, cutTriangle_mem (hcell b) h,
            insert_subset (by simp [cutTriangle]) (singleton_subset_iff.2 hm)⟩, trivial,
          insert_subset (by simp [cutTriangle]) (singleton_subset_iff.2 hm), ?_⟩
        rw [hq, hql]
        simp only [cutWall, cutCorner, hP.tag_crossingPoint, hP.spotAt_crossingPoint, hsq,
          insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton]
        split_ifs <;> simp
      exact .trans (.single (key l (l + 1) (l + 2) hc rfl (by simp [cutTriangle, secondCorner])))
        (.single (adj_symm (key (l + 1) (l + 1) (l + 1) hc rfl
          (by simp [cutTriangle, firstCorner]))))
    · replace hc : ∀ c, cornerPoint t (l + 1) ≠ P.crossingPoint c := fun c h => hc ⟨c, h⟩
      have hsame : P.firstCorner (t, l + 1) = P.secondCorner (t, l) := by
        simp only [secondCorner, firstCorner, cutCorner, spotAt_of_forall_ne hc]
      exact .single ⟨cutTriangle_mem (hcell l) h, cutTriangle_mem (hcell _) h,
        {cutHub D t, P.secondCorner (t, l)}, mem_edges.2 ⟨card_pair (corners_ne (P := P) (t, l)).2.1, _,
          cutTriangle_mem (hcell l) h, by simp [cutTriangle]⟩, trivial,
        by simp [cutTriangle], by simp [cutTriangle, insert_subset_iff, hsame]⟩
  have hk : ∀ k : Fin 4, Relation.ReflTransGen (Adj (P.cutRegion s) fun _ => True)
      (P.cutTriangle (t, i)) (P.cutTriangle (t, i + k)) := fun k => by
    have h1 := hnext i
    have h2 := hnext (i + 1)
    have h3 := hnext (i + 2)
    rw [show i + 1 + 1 = i + 2 by omega] at h2
    rw [show i + 2 + 1 = i + 3 by omega] at h3
    fin_cases k
    exacts [by simpa using Relation.ReflTransGen.refl, h1, h1.trans h2, (h1.trans h2).trans h3]
  simpa using hk (j - i)

/-- Squares of one region, moved into the box, have joined triangles. -/
private theorem adj_intoBox {s a b : ℤ × ℤ} (hab : P.SameRegion a b) :
    P.SameRegion (intoBox D a) (intoBox D b) ∧ (P.SameRegion (intoBox D a) s →
      Relation.ReflTransGen (Adj (P.cutRegion s) fun _ => True)
        (P.cutTriangle (intoBox D a, 0)) (P.cutTriangle (intoBox D b, 0))) := by
  induction hab with
  | rel a b h =>
    rcases intoBox_beside hP h with e | e
    · rw [e]
      exact ⟨.refl _, fun _ => .refl⟩
    refine ⟨.rel _ _ e, fun h' => ?_⟩
    obtain ⟨v, d, hs, ea, eb⟩ := e
    have ha : (intoBox D a, d) ∈ cells D := mem_cells.2 (.inl (intoBox_mem a))
    have hv : cornerPoint (intoBox D a) d = v := by rw [ea, cornerPoint_squareAt]
    have := adj_across hP ha h' (by rw [hv]; exact hs)
    rw [hv, ← eb] at this
    refine ((adj_square hP (intoBox_mem a) h' 0 d).trans this).trans
      (adj_square hP (intoBox_mem b) ?_ _ 0)
    exact (SameRegion.symm (.rel _ _ ⟨v, d, hs, ea, eb⟩)).trans h'
  | refl a => exact ⟨.refl _, fun _ => .refl⟩
  | symm a b _ ih =>
    exact ⟨ih.1.symm, fun h => reflTransGen_adj_symm (ih.2 (ih.1.trans h))⟩
  | trans a b c _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun h => (ih.2 h).trans (ih'.2 (ih.1.symm.trans h))⟩

/-- Every region meets the box. -/
theorem exists_mem_box (s : ℤ × ℤ) : ∃ t ∈ box D, P.SameRegion s t := by
  by_cases hs : s ∈ box D
  · exact ⟨s, hs, .refl _⟩
  have hbe : (4 : ℤ) ≤ boxEnd D := by simp [boxEnd]
  have hout : ((-5, -4) : ℤ × ℤ) ∉ box D := by simp [box]
  refine ⟨(-4, -4), by simp [box]; omega, (hP.sameRegion_outside hs hout).trans
    (.rel _ _ ⟨(-4, -4), 1, fun h => ?_, by simp [squareAt], by simp [squareAt]⟩)⟩
  have := hP.isSide_bounds h
  simp at this

/-- **The cut triangles over one region are connected.** -/
theorem isConnected_cutRegion (s : ℤ × ℤ) : TriangleSurface.IsConnected (P.cutRegion s) := by
  obtain ⟨t, ht, hst⟩ := hP.exists_mem_box s
  have hbase : P.cutTriangle (t, 0) ∈ P.cutRegion s :=
    cutTriangle_mem (mem_cells.2 (.inl ht)) hst.symm
  have hbox : ∀ u ∈ box D, P.SameRegion u s → ∀ i : Fin 4,
      Relation.ReflTransGen (Adj (P.cutRegion s) fun _ => True) (P.cutTriangle (u, i))
        (P.cutTriangle (t, 0)) := fun u hu hus i => by
    obtain ⟨-, h⟩ := adj_intoBox hP (s := s) (hus.trans hst)
    rw [intoBox_of_mem hu, intoBox_of_mem ht] at h
    exact (adj_square hP hu hus i 0).trans (h hus)
  have hall : ∀ x ∈ P.cutRegion s, Relation.ReflTransGen (Adj (P.cutRegion s) fun _ => True) x
      (P.cutTriangle (t, 0)) := by
    intro x hx
    rcases mem_cutRegion.1 hx with ⟨⟨u, j⟩, ha, hus, rfl⟩ | ⟨⟨c, q⟩, hks, rfl⟩
    · by_cases hu : u ∈ box D
      · exact hbox u hu hus j
      have hnb := (mem_cells.1 ha).resolve_left hu
      have hno : ¬P.IsSide (cornerPoint u j) j :=
        ((hP.border_point (a := (u, j)) hu ha (.inl rfl)).1 j)
      refine (adj_across hP ha hus hno).trans (hbox _ hnb ?_ _)
      exact (SameRegion.symm (.rel _ _ ⟨_, j, hno, (squareAt_cornerPoint u j).symm, rfl⟩)).trans hus
    · set u := squareAt (P.crossingPoint c) q with hu
      have hmem : u ∈ box D := hP.squareAt_crossingPoint_mem c q
      have hc : cornerPoint u q = P.crossingPoint c := cornerPoint_squareAt _ _
      refine .head ⟨mem_cutRegion.2 (.inr ⟨(c, q), hks, rfl⟩),
        cutTriangle_mem (a := (u, q)) (mem_cells.2 (.inl hmem)) hks,
        {cutHub D u, P.firstCorner (u, q)}, mem_edges.2 ⟨card_pair (corners_ne (P := P) (u, q)).1, _,
          cutTriangle_mem (a := (u, q)) (mem_cells.2 (.inl hmem)) hks, by simp [cutTriangle]⟩,
        trivial, ?_, by simp [cutTriangle]⟩ (hbox u hmem hks q)
      simp only [cutWall, firstCorner, cutCorner, hc, hP.tag_crossingPoint,
        hP.spotAt_crossingPoint, ← hu, insert_subset_iff, singleton_subset_iff, mem_insert,
        mem_singleton]
      split_ifs <;> simp
  exact ⟨⟨_, hbase⟩, fun x hx y hy => (hall x hx).trans (reflTransGen_adj_symm (hall y hy))⟩

end IsValid

end Canon.UnorientedDiagram.Layout
