import Canon.Other.Proofs.Lemmas.Complexity.ExteriorProgram.Check
import Canon.Other.Proofs.Lemmas.Complexity.NormalDisc.Admissible
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.Tube

/-!
# The listed exterior is the grid exterior

With a bound on the coordinates of a lattice polygon, the lists computed for it list the tetrahedra
of its grid exterior and the meridians.

## Main results

* `Canon.Complexity.ExteriorList.lists_tets`, `listsLoops_meridians`.
-/

namespace Canon.Complexity.ExteriorList

open NormalDisc LatticePolygon GridPoint

variable (L : List (ℤ × ℤ × ℤ)) (M : ℕ)

theorem toPoint_injective : Function.Injective toPoint := fun _ _ h => h

theorem exists_toPoint (p : GridPoint) : ∃ v, toPoint v = p :=
  ⟨((ofLex p).1, ofLex (ofLex p).2), rfl⟩

/-- The periodic points agree. -/
theorem toPoint_pointAt (k : ℕ) : toPoint (pointAt L k) = point L k := by
  simp only [pointAt, toPoint, point, List.getD_eq_getElem?_getD]
  rfl

/-- The cells of the tube agree. -/
theorem toPoint_cellAt (k : ℕ) : toPoint (cellAt L k) = tubeCell L k := by
  rw [tubeCell, ← toPoint_pointAt, ← toPoint_pointAt]
  ext i
  fin_cases i <;> simp [cellAt, coord, toPoint, ofCoord]

/-- The searched radius is the radius. -/
theorem radiusBelow_eq (hM : radius L ≤ M) : radiusBelow L M = radius L := by
  have key : ∀ m : ℕ, (L.any fun v => decide ((m : ℤ) < |v.1|) || decide ((m : ℤ) < |v.2.1|) ||
      decide ((m : ℤ) < |v.2.2|)) = decide (m < radius L) := fun m => by
    clear hM
    unfold radius
    induction L with
    | nil => simp
    | cons v l ih =>
      rw [List.any_cons, ih, List.foldr_cons, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq, lt_max_iff, Int.abs_eq_natAbs, Nat.cast_lt]
      tauto
  simp only [radiusBelow, key]
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hM
  rw [he, List.range_add, List.filter_append,
    List.filter_eq_self.2 fun i hi => by simpa using List.mem_range.1 hi,
    List.filter_eq_nil_iff.2 fun i hi => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi; simp,
    List.append_nil, List.length_range]

/-- The cells off the tube. -/
theorem mem_outside (hM : radius L ≤ M) {v : ℤ × ℤ × ℤ} :
    v ∈ outside L M ↔ toPoint v ∈ exteriorCells L := by
  simp only [exteriorCells, Finset.mem_sdiff, mem_boxCells, tubeCells, Finset.mem_image,
    Finset.mem_range, outside, List.mem_filter, Bool.not_eq_true', List.any_eq_false,
    decide_eq_true_eq, tube, List.mem_map, List.mem_range, ← toPoint_cellAt,
    toPoint_injective.eq_iff]
  refine and_congr ?_ ⟨fun h ⟨k, hk, e⟩ => h _ ⟨k, hk, rfl⟩ e, fun h t ⟨k, hk, e⟩ e' =>
    h ⟨k, hk, e.trans e'⟩⟩
  simp only [box, interval, radiusBelow_eq L M hM, List.mem_flatMap, List.mem_map,
    List.mem_range, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, abs_le]
  obtain ⟨a, b, c⟩ := v
  simp only [Prod.mk.injEq]
  have hiff : ∀ x : ℤ, (∃ m : ℕ, m < 6 * radius L + 5 ∧
      (m : ℤ) - ((3 * radius L + 2 : ℕ) : ℤ) = x) ↔
      (-(3 * (radius L : ℤ) + 2) ≤ x ∧ x ≤ 3 * (radius L : ℤ) + 2) := fun x => by
    refine ⟨fun ⟨m, hm, e⟩ => by push_cast at e; omega, fun h =>
      ⟨(x + (3 * radius L + 2)).toNat, by omega, by push_cast; omega⟩⟩
  constructor
  · rintro ⟨x, hx, y, hy, z, hz, rfl, rfl, rfl⟩
    exact ⟨(hiff x).1 hx, (hiff y).1 hy, (hiff z).1 hz⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨a, (hiff a).2 h₁, b, (hiff b).2 h₂, c, (hiff c).2 h₃, rfl, rfl, rfl⟩

/-- The cells are listed once. -/
theorem nodup_outside : (outside L M).Nodup := by
  refine List.Nodup.filter _ ?_
  have hI : (interval L M).Nodup :=
    List.nodup_range.map fun a b e => by simpa using e
  refine List.nodup_flatMap.2 ⟨fun x _ => List.nodup_flatMap.2 ⟨fun y _ =>
    hI.map fun a b e => by simpa using e, hI.imp fun {y y'} hy => ?_⟩, hI.imp fun {x x'} hx => ?_⟩
  · intro t ht ht'
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 ht
    obtain ⟨z', -, e⟩ := List.mem_map.1 ht'
    simp only [Prod.mk.injEq] at e
    exact hy e.2.1.symm
  · intro t ht ht'
    simp only [List.mem_flatMap, List.mem_map] at ht ht'
    obtain ⟨y, -, z, -, rfl⟩ := ht
    obtain ⟨y', -, z', -, e⟩ := ht'
    simp only [Prod.mk.injEq] at e
    exact hx e.1.symm

/-- The set of a mapped list is the image of its set. -/
theorem toFinset_map_eq {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) (l : List α) :
    (l.map f).toFinset = l.toFinset.image f := by
  ext; simp

/-- Raising is taking a corner. -/
theorem raise_eq_corner (c : ℤ × ℤ × ℤ) (S : Finset (Fin 3)) :
    raise c (if (0 : Fin 3) ∈ S then 1 else 0) (if (1 : Fin 3) ∈ S then 1 else 0)
      (if (2 : Fin 3) ∈ S then 1 else 0) = corner (toPoint c) S := by
  ext i
  obtain ⟨a, b, d⟩ := c
  fin_cases i <;> simp [raise, toPoint, coord, corner, ofCoord]

/-- The six tetrahedra of a cell are its Kuhn tetrahedra. -/
theorem kuhnTets_spec (c : ℤ × ℤ × ℤ) :
    ((kuhnTets c).map tetSet).Nodup ∧
      ((kuhnTets c).map tetSet).toFinset = Finset.univ.image (kuhnTet (toPoint c)) := by
  let chains : List (Finset (Finset (Fin 3))) :=
    [{∅, {0}, {0, 1}, {0, 1, 2}}, {∅, {0}, {0, 2}, {0, 1, 2}}, {∅, {1}, {0, 1}, {0, 1, 2}},
      {∅, {1}, {1, 2}, {0, 1, 2}}, {∅, {2}, {0, 2}, {0, 1, 2}}, {∅, {2}, {1, 2}, {0, 1, 2}}]
  have e : (kuhnTets c).map tetSet = chains.map fun C => C.image (corner (toPoint c)) := by
    simp only [kuhnTets, chains, List.map_cons, List.map_nil, tetSet, vertices,
      List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.image_insert,
      Finset.image_singleton, ← raise_eq_corner]
    simp
  have h₁ : chains.Nodup := by decide
  have h₂ : chains.toFinset = Finset.univ.image fun σ : Equiv.Perm (Fin 3) =>
      Finset.univ.image (leadingAxes σ) := by decide
  have hinj : Function.Injective fun C : Finset (Finset (Fin 3)) => C.image (corner (toPoint c)) :=
    Finset.image_injective (corner_injective _)
  refine ⟨by rw [e]; exact h₁.map hinj, ?_⟩
  rw [e, toFinset_map_eq, h₂, Finset.image_image]
  exact Finset.image_congr fun σ _ => Finset.image_image ..

/-- The vertices of a listed tetrahedron increase, from the cell. -/
theorem of_mem_kuhnTets {c : ℤ × ℤ × ℤ} {q : Tet GridPoint} (hq : q ∈ kuhnTets c) :
    (q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2) ∧ q.1 = toPoint c := by
  obtain ⟨a, b, d⟩ := c
  simp only [kuhnTets, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [raise, toPoint, Prod.Lex.toLex_lt_toLex]

/-- The tetrahedra computed from a polygon list those of its exterior. -/
theorem lists_tets (hM : radius L ≤ M) : Lists (exterior L) (tets L M) := by
  have hinc : ∀ q ∈ tets L M, q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 := fun q hq => by
    obtain ⟨c, -, hq⟩ := List.mem_flatMap.1 hq
    exact (of_mem_kuhnTets hq).1
  refine ⟨hinc, ?_, fun s => ?_⟩
  · refine List.nodup_flatMap.2 ⟨fun c _ => (kuhnTets_spec c).1.of_map _,
      (nodup_outside L M).imp fun {c c'} hne => fun q hq hq' => hne ?_⟩
    exact toPoint_injective ((of_mem_kuhnTets hq).2.symm.trans (of_mem_kuhnTets hq').2)
  · rw [exterior, mem_kuhnComplex]
    constructor
    · rintro ⟨p, hp, σ, rfl⟩
      obtain ⟨c, rfl⟩ := exists_toPoint p
      have : kuhnTet (toPoint c) σ ∈ ((kuhnTets c).map tetSet).toFinset :=
        (kuhnTets_spec c).2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ σ)
      obtain ⟨q, hq, e⟩ := List.mem_map.1 (List.mem_toFinset.1 this)
      exact ⟨q, List.mem_flatMap.2 ⟨c, (mem_outside L M hM).2 hp, hq⟩, e⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨c, hc, hq⟩ := List.mem_flatMap.1 hq
      have : tetSet q ∈ Finset.univ.image (kuhnTet (toPoint c)) :=
        (kuhnTets_spec c).2 ▸ List.mem_toFinset.2 (List.mem_map_of_mem hq)
      obtain ⟨σ, -, e⟩ := Finset.mem_image.1 this
      exact ⟨_, (mem_outside L M hM).1 hc, σ, e⟩

variable {L} (h : IsLatticePolygon L)
include h

/-- The rims computed from a polygon list its meridians. -/
theorem listsLoops_meridians :
    ListsLoops (LatticePolygon.meridians L) (ExteriorList.meridians L) := by
  have key : ∀ k, (∀ e ∈ meridian L k, e.Nodup ∧ e.length = 2) ∧
      ((meridian L k).map List.toFinset).Nodup ∧
      ((meridian L k).map List.toFinset).toFinset = LatticePolygon.meridian L k := by
    intro k
    obtain ⟨i, s, hs, hd⟩ := h.exists_axis (3 * k + 1)
    obtain ⟨j, t, ht, hp⟩ := h.exists_direction k
    set c := middleCell L k
    have hji : j = i ∧ t = s := by
      have := hd j
      rw [tubeCell_succ, show (3 * k + 1) / 3 = k by omega, hp j, if_pos rfl] at this
      have hs' : s ≠ 0 := fun e => by simp [e] at hs
      have ht' : t ≠ 0 := fun e => by simp [e] at ht
      split_ifs at this with e
      · exact ⟨e, by linarith⟩
      · exact absurd (by linarith) ht'
    obtain ⟨rfl, rfl⟩ := hji
    have hstep : ∀ l, coord (point L (k + 1)) l ≠ coord (point L k) l ↔ l = j := fun l => by
      have := hp l
      have ht' : t ≠ 0 := fun e => by simp [e] at ht
      rw [direction] at this
      split_ifs at this with e
      · exact iff_of_true (fun e' => ht' (by rw [← this, e', sub_self])) e
      · exact iff_of_false (fun hne => hne (sub_eq_zero.1 this)) e
    have hmin : min (tubeCell L (3 * k + 1)) (tubeCell L (3 * k + 2)) = toPoint c := by
      have hab : ∀ l, coord (tubeCell L (3 * k + 2)) l =
          coord (tubeCell L (3 * k + 1)) l + if l = j then t else 0 := hd
      ext l
      have h₁ := hab 0
      have h₂ := hab 1
      have h₃ := hab 2
      have hc : coord (toPoint c) l = least (coord (tubeCell L (3 * k + 1)) l)
          (coord (tubeCell L (3 * k + 2)) l) := by
        rw [← toPoint_cellAt, ← toPoint_cellAt]
        fin_cases l <;> rfl
      rw [hc, least, Bool.cond_eq_ite]
      simp only [decide_eq_true_eq]
      rcases abs_eq (zero_le_one' ℤ) |>.1 hs with rfl | rfl
      · have hle : tubeCell L (3 * k + 1) ≤ tubeCell L (3 * k + 2) := by
          rw [← toPoint_cellAt, ← toPoint_cellAt] at h₁ h₂ h₃ ⊢
          simp only [toPoint, Prod.Lex.toLex_le_toLex]
          fin_cases j <;> simp [coord, toPoint] at h₁ h₂ h₃ <;> omega
        rw [min_eq_left hle]
        have := hab l
        split_ifs at this ⊢ <;> omega
      · have hle : tubeCell L (3 * k + 2) ≤ tubeCell L (3 * k + 1) := by
          rw [← toPoint_cellAt, ← toPoint_cellAt] at h₁ h₂ h₃ ⊢
          simp only [toPoint, Prod.Lex.toLex_le_toLex]
          fin_cases j <;> simp [coord, toPoint] at h₁ h₂ h₃ <;> omega
        rw [min_eq_right hle]
        have := hab l
        split_ifs at this ⊢ <;> omega
    have hmer : LatticePolygon.meridian L k = squareRim (toPoint c) j := by
      rw [LatticePolygon.meridian, hmin, show Finset.univ.filter (fun l : Fin 3 =>
        coord (point L (k + 1)) l ≠ coord (point L k) l) = {j} by ext l; simp [hstep],
        Finset.singleton_biUnion]
    have hrim : ∀ (T : List (Finset (Fin 3) × Finset (Fin 3))) (A : List (List GridPoint)),
        A = (T.map fun p => [corner (toPoint c) p.1, corner (toPoint c) p.2]) →
        (T.map fun p => ({p.1, p.2} : Finset (Finset (Fin 3)))).Nodup →
        (∀ p ∈ T, p.1 ≠ p.2) →
        (T.map fun p => ({p.1, p.2} : Finset (Finset (Fin 3)))).toFinset =
          ({j}ᶜ : Finset (Fin 3)).biUnion (fun l =>
            (({l}ᶜ : Finset (Fin 3)).powerset.filter (j ∈ ·)).image fun S => {S, insert l S}) →
        (∀ e ∈ A, e.Nodup ∧ e.length = 2) ∧ (A.map List.toFinset).Nodup ∧
          (A.map List.toFinset).toFinset = LatticePolygon.meridian L k := by
      rintro T A rfl hT hne hTS
      have e : ((T.map fun p => [corner (toPoint c) p.1, corner (toPoint c) p.2]).map
          List.toFinset) = (T.map fun p => ({p.1, p.2} : Finset (Finset (Fin 3)))).map
            (Finset.image (corner (toPoint c))) := by
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun p _ => by simp [Finset.image_insert]
      refine ⟨fun e he => ?_, e ▸ hT.map (Finset.image_injective (corner_injective _)), ?_⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
        simp [(corner_injective (toPoint c)).ne (hne p hp)]
      · rw [e, toFinset_map_eq, hTS, Finset.biUnion_image, hmer, squareRim]
        exact Finset.biUnion_congr rfl fun l _ => by
          rw [Finset.image_image]
          exact Finset.image_congr fun S _ => by simp [Finset.image_insert]
    have hpt : ∀ l : Fin 3, coord (point L (k + 1)) l = coord (point L k) l ↔ l ≠ j :=
      fun l => ⟨fun e h => (hstep l).2 h e, fun h => not_not.1 fun e => h ((hstep l).1 e)⟩
    have hx := hpt 0
    have hy := hpt 1
    rw [← toPoint_pointAt, ← toPoint_pointAt] at hx hy
    simp only [coord, toPoint, Matrix.cons_val_zero, Matrix.cons_val_one, ofLex_toLex] at hx hy
    fin_cases j
    · refine hrim [({0}, {0, 1}), ({0}, {0, 2}), ({0, 1}, {0, 1, 2}), ({0, 2}, {0, 1, 2})] _
        ?_ (by decide) (by decide) (by decide)
      simp only [meridian, show ¬(pointAt L (k + 1)).1 = (pointAt L k).1 from fun e => hx.1 e rfl,
        decide_false, Bool.not_false, cond_true, List.map_cons, List.map_nil, ← raise_eq_corner]
      simp [c]
    · refine hrim [({1}, {0, 1}), ({1}, {1, 2}), ({0, 1}, {0, 1, 2}), ({1, 2}, {0, 1, 2})] _
        ?_ (by decide) (by decide) (by decide)
      simp only [meridian, show (pointAt L (k + 1)).1 = (pointAt L k).1 from hx.2 (by decide),
        show ¬(pointAt L (k + 1)).2.1 = (pointAt L k).2.1 from fun e => hy.1 e rfl,
        decide_true, decide_false, Bool.not_true, Bool.not_false, cond_true, cond_false,
        List.map_cons, List.map_nil, ← raise_eq_corner]
      simp [c]
    · refine hrim [({2}, {0, 2}), ({2}, {1, 2}), ({0, 2}, {0, 1, 2}), ({1, 2}, {0, 1, 2})] _
        ?_ (by decide) (by decide) (by decide)
      simp only [meridian, show (pointAt L (k + 1)).1 = (pointAt L k).1 from hx.2 (by decide),
        show (pointAt L (k + 1)).2.1 = (pointAt L k).2.1 from hy.2 (by decide),
        decide_true, Bool.not_true, cond_false, List.map_cons, List.map_nil, ← raise_eq_corner]
      simp [c]
  refine ⟨fun A hA => ?_, fun A hA => ?_, fun μ => ?_⟩
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hA
    exact (key k).1
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hA
    exact (key k).2.1
  · simp only [LatticePolygon.meridians, Finset.mem_image, Finset.mem_range,
      ExteriorList.meridians, List.mem_map, List.mem_range, exists_exists_and_eq_and,
      fun k => (key k).2.2]

end Canon.Complexity.ExteriorList
