import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.Meridian
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.Placed

/-!
# Triangles and edges between the tube and the exterior

A boundary triangle of the exterior lies on the square between a cell of the exterior and a cell
off it, and only these two cells have all three of its vertices. An edge of the exterior on the
square between the middle cells of a step is a side of the meridian, and on either of these cells
only one boundary triangle is at it.

## Main results

* `Canon.LatticePolygon.exists_square`: the two cells at a boundary triangle.
* `Canon.GridPoint.eq_or_eq_of_inCell`: they are the only cells with its vertices.
* `Canon.IsLatticePolygon.mem_meridian`: edges on a middle square are sides of the meridian.
* `Canon.IsLatticePolygon.triangle_unique`.
-/

open Finset

namespace Canon.GridPoint

/-- There are three axes. -/
theorem axis_eq : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → ∀ m, m = a ∨ m = b ∨ m = c := by
  decide

/-- An axis other than two given ones. -/
theorem exists_axis_ne : ∀ a b : Fin 3, ∃ m, m ≠ a ∧ m ≠ b := by decide

/-- Cells with a common vertex are next to each other. -/
theorem InCell.abs_sub_le {a x z : GridPoint} (hx : InCell a x) (hz : InCell a z) (i : Fin 3) :
    |coord z i - coord x i| ≤ 1 := by
  have := hx i
  have := hz i
  rw [abs_le]
  omega

/-- Three vertices of a tetrahedron on the square between two cells take both values in each
coordinate along the square. -/
theorem exists_both_values {F : Finset GridPoint} (hF : F.card = 3)
    {c x : GridPoint} (hc : ∀ a ∈ F, InCell a c) (hx : ∀ a ∈ F, InCell a x) {l : Fin 3}
    (hl : |coord x l - coord c l| = 1) (hne : ∀ m, m ≠ l → coord x m = coord c m) {j : Fin 3}
    (hj : j ≠ l) :
    (∃ a ∈ F, coord a j = coord c j) ∧ ∃ a ∈ F, coord a j = coord c j + 1 := by
  by_contra hnot
  -- otherwise only one coordinate of the three points varies
  obtain ⟨m, hm⟩ := exists_axis_ne j l
  have hconst : ∀ a ∈ F, ∀ b ∈ F, coord a m = coord b m → a = b := fun a ha b hb e => by
    refine GridPoint.ext fun i => ?_
    rcases (axis_eq m j l hm.1 hm.2 hj i) with rfl | rfl | rfl
    · exact e
    · have h₁ := hc a ha i
      have h₂ := hc b hb i
      by_contra hab
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · omega
      · exact hnot ⟨⟨a, ha, h₁⟩, b, hb, h₂⟩
      · exact hnot ⟨⟨b, hb, h₂⟩, a, ha, h₁⟩
      · omega
    · have := hc a ha i
      have := hc b hb i
      have := hx a ha i
      have := hx b hb i
      rcases (abs_eq zero_le_one).1 hl with e | e <;> omega
  have hsub : F.image (fun a => coord a m) ⊆ {coord c m, coord c m + 1} := fun z hz => by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hz
    simpa using hc a ha m
  have := (card_image_of_injOn fun a ha b hb => hconst a ha b hb).symm.trans_le
    ((card_le_card hsub).trans card_le_two)
  omega

/-- Only the two cells at a square have all the vertices of a triangle on it. -/
theorem eq_or_eq_of_inCell {F : Finset GridPoint} (hF : F.card = 3)
    {c x z : GridPoint} (hc : ∀ a ∈ F, InCell a c) (hx : ∀ a ∈ F, InCell a x) {l : Fin 3}
    (hl : |coord x l - coord c l| = 1) (hne : ∀ m, m ≠ l → coord x m = coord c m)
    (hz : ∀ a ∈ F, InCell a z) : z = c ∨ z = x := by
  have heq : ∀ m, m ≠ l → coord z m = coord c m := fun m hm => by
    obtain ⟨⟨a, ha, hav⟩, b, hb, hbv⟩ := exists_both_values hF hc hx hl hne hm
    have := hz a ha m
    have := hz b hb m
    omega
  obtain ⟨a, ha⟩ := card_pos.1 (show 0 < F.card by omega)
  have := hz a ha l
  have := hc a ha l
  have := hx a ha l
  have hl' : coord z l = coord c l ∨ coord z l = coord x l := by
    rcases (abs_eq zero_le_one).1 hl with e | e <;> omega
  refine hl'.imp (fun e => GridPoint.ext fun m => ?_) fun e => GridPoint.ext fun m => ?_ <;>
    rcases eq_or_ne m l with rfl | hm
  exacts [e, heq m hm, e, (heq m hm).trans (hne m hm).symm]

end Canon.GridPoint

namespace Canon.LatticePolygon

open GridPoint

variable {L : List (ℤ × ℤ × ℤ)}

/-- A boundary triangle of the exterior lies on the square between a cell of the exterior and one
off it. -/
theorem exists_square {F : Finset GridPoint} (h : (exterior L).IsBoundaryTriangle F) :
    F.card = 3 ∧ IsGridFace coord F ∧ ∃ c ∈ exteriorCells L, ∃ x ∉ exteriorCells L, ∃ l,
      |coord x l - coord c l| = 1 ∧ (∀ m, m ≠ l → coord x m = coord c m) ∧
        ∀ a ∈ F, InCell a c ∧ InCell a x := by
  obtain ⟨c, hc, σ, k, rfl⟩ := exists_face_of_mem_triangles h.1
  have hx := (isBoundaryTriangle_face_iff hc σ k).1 h
  refine ⟨card_face c σ k, fun a ha b hb => isGridFace_kuhnTet c σ a (face_subset c σ k ha) b
    (face_subset c σ k hb), c, hc, _, hx, ?_⟩
  obtain ⟨l, hl, hne⟩ : ∃ l, |acrossShift σ k l| = 1 ∧ ∀ m, m ≠ l → acrossShift σ k m = 0 := by
    by_contra hnot
    refine hx ?_
    have e : acrossCell c σ k = c := GridPoint.ext fun m => by
      fin_cases k
      · exact absurd ⟨σ 0, by simp [acrossShift], fun m hm => by simp [acrossShift, hm]⟩ hnot
      · simp [acrossCell, acrossShift]
      · simp [acrossCell, acrossShift]
      · exact absurd ⟨σ 2, by simp [acrossShift], fun m hm => by simp [acrossShift, hm]⟩ hnot
    rwa [e]
  refine ⟨l, by simpa [acrossCell] using hl, fun m hm => by simp [acrossCell, hne m hm],
    fun a ha => ⟨inCell_of_mem_kuhnTet (face_subset c σ k ha), ?_⟩⟩
  rw [face_subset_across] at ha
  exact inCell_of_mem_kuhnTet (face_subset _ _ _ ha)

end Canon.LatticePolygon

namespace Canon.IsLatticePolygon

open GridPoint LatticePolygon

variable {L : List (ℤ × ℤ × ℤ)}

/-- The coordinates of the two middle cells of a step. -/
theorem coord_middle (k : ℕ) (i : Fin 3) :
    coord (tubeCell L (3 * k + 1)) i = 3 * coord (point L k) i + direction L k i ∧
      coord (tubeCell L (3 * k + 2)) i = 3 * coord (point L k) i + 2 * direction L k i := by
  rw [coord_tubeCell, coord_tubeCell, show (3 * k + 1) / 3 = k by omega,
    show (3 * k + 1) % 3 = 1 by omega, show (3 * k + 2) / 3 = k by omega,
    show (3 * k + 2) % 3 = 2 by omega]
  simp

variable (h : IsLatticePolygon L)
include h

/-- A vertex on a tube cell and in a cell off the exterior makes that cell one of the tube. -/
theorem mem_tubeCells_of_inCell {a : ℕ} {v x : GridPoint} (ha : InCell v (tubeCell L a))
    (hx : InCell v x) (hQ : x ∉ exteriorCells L) : x ∈ tubeCells L := by
  by_contra hT
  exact hQ (mem_sdiff.2 ⟨h.mem_boxCells_of_near (a := a) (InCell.abs_sub_le ha hx), hT⟩)

/-- The vertices of a meridian side are on both middle cells. -/
theorem inCell_of_mem_meridian {k : ℕ} {e : Finset GridPoint} (he : e ∈ meridian L k)
    {a : GridPoint} (ha : a ∈ e) :
    InCell a (tubeCell L (3 * k + 1)) ∧ InCell a (tubeCell L (3 * k + 2)) := by
  simp only [meridian, squareRim, mem_biUnion, mem_filter, mem_univ, true_and, mem_compl,
    mem_singleton, mem_image, mem_powerset] at he
  obtain ⟨i, hi, j, -, S, ⟨-, hiS⟩, rfl⟩ := he
  have hi' : direction L k i ≠ 0 := fun e => hi (by
    simp only [direction] at e; omega)
  obtain ⟨i₀, s, hs, hd⟩ := h.exists_direction k
  obtain rfl : i = i₀ := by
    by_contra hne
    exact hi' (by rw [hd, if_neg hne])
  set A := tubeCell L (3 * k + 1)
  set B := tubeCell L (3 * k + 2)
  have hAB : ∀ m, coord B m = coord A m + if m = i then s else 0 := fun m => by
    rw [(coord_middle k m).1, (coord_middle k m).2, hd]
    ring
  have key : ∀ S : Finset (Fin 3), i ∈ S → InCell (corner (min A B) S) A ∧
      InCell (corner (min A B) S) B := by
    intro S hS
    rcases (abs_eq zero_le_one).1 hs with rfl | rfl
    · rw [min_eq_left (le_of_coord_le fun m => by rw [hAB]; split_ifs <;> omega)]
      refine ⟨fun m => ?_, fun m => ?_⟩ <;> rcases eq_or_ne m i with rfl | hm <;>
        simp [*] <;> by_cases hmS : m ∈ S <;> simp [hmS]
    · rw [min_eq_right (le_of_coord_le fun m => by rw [hAB]; split_ifs <;> omega)]
      refine ⟨fun m => ?_, fun m => ?_⟩ <;> rcases eq_or_ne m i with rfl | hm <;>
        simp [*] <;> by_cases hmS : m ∈ S <;> simp [hmS]
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl
  exacts [key S hiS, key _ (mem_insert_of_mem hiS)]

/-- A meridian side is constant in all but one coordinate off the step. -/
theorem exists_meridian_side {k : ℕ} {p q z : GridPoint} (hpq : p ≠ q)
    (hle : ∀ i, coord p i ≤ coord q i) (hpA : InCell p (tubeCell L (3 * k + 1)))
    (hqA : InCell q (tubeCell L (3 * k + 1))) (hpB : InCell p (tubeCell L (3 * k + 2)))
    (hqB : InCell q (tubeCell L (3 * k + 2))) (hpz : InCell p z) (hqz : InCell q z)
    (hz : z ∈ exteriorCells L) :
    ∃ j, direction L k j = 0 ∧ coord p j + 1 = coord q j ∧
      coord p j = coord (tubeCell L (3 * k + 1)) j ∧ ∀ m, m ≠ j → coord q m = coord p m := by
  obtain ⟨i, s, hs, hd⟩ := h.exists_direction k
  have hs' := (abs_eq zero_le_one).1 hs
  have cA := fun m => (coord_middle (L := L) k m).1
  have cB := fun m => (coord_middle (L := L) k m).2
  have hi : coord q i = coord p i := by
    have := cA i; have := cB i; have := hd i
    have := hpA i; have := hpB i; have := hqA i; have := hqB i
    simp only [if_true] at *
    omega
  obtain ⟨j, hj⟩ : ∃ j, coord q j ≠ coord p j := by
    by_contra hc
    push Not at hc
    exact hpq (GridPoint.ext fun m => (hc m).symm)
  have hji : j ≠ i := fun e => hj (e ▸ hi)
  have hup : ∀ m, coord q m ≠ coord p m →
      coord p m + 1 = coord q m ∧ coord p m = coord (tubeCell L (3 * k + 1)) m ∧
        coord z m = coord (tubeCell L (3 * k + 1)) m := fun m hm => by
    have := hle m; have := hpA m; have := hqA m; have := hpz m; have := hqz m
    omega
  refine ⟨j, by rw [hd, if_neg hji], (hup j hj).1, (hup j hj).2.1, fun m hmj => ?_⟩
  by_contra hm
  -- otherwise `z` would be a middle cell
  have hmi : m ≠ i := fun e => hm (e ▸ hi)
  refine (mem_sdiff.1 hz).2 ?_
  have hzA : coord z i = coord (tubeCell L (3 * k + 1)) i ∨
      coord z i = coord (tubeCell L (3 * k + 2)) i := by
    have := cA i; have := cB i; have := hd i
    have := hpA i; have := hpB i; have := hpz i
    simp only [if_true] at *
    omega
  have hall : ∀ l, l ≠ i → coord z l = coord (tubeCell L (3 * k + 1)) l ∧
      coord (tubeCell L (3 * k + 2)) l = coord (tubeCell L (3 * k + 1)) l := fun l hl => by
    have hl' : l = j ∨ l = m := (axis_eq i j m hji.symm hmi.symm hmj.symm l).resolve_left hl
    refine ⟨?_, ?_⟩
    · rcases hl' with rfl | rfl
      exacts [(hup _ hj).2.2, (hup _ hm).2.2]
    · rw [cA, cB, hd, if_neg hl]; ring
  rcases hzA with e | e
  · convert tubeCell_mem L (a := 3 * k + 1) h.length_pos
    exact GridPoint.ext fun l => by
      rcases eq_or_ne l i with rfl | hl
      exacts [e, (hall l hl).1]
  · convert tubeCell_mem L (a := 3 * k + 2) h.length_pos
    exact GridPoint.ext fun l => by
      rcases eq_or_ne l i with rfl | hl
      exacts [e, (hall l hl).1.trans (hall l hl).2.symm]

/-- An edge of a cell of the exterior on both middle cells of a step is a side of its meridian. -/
theorem mem_meridian {k : ℕ} {p q z : GridPoint} (hpq : p ≠ q)
    (hle : ∀ i, coord p i ≤ coord q i) (hpA : InCell p (tubeCell L (3 * k + 1)))
    (hqA : InCell q (tubeCell L (3 * k + 1))) (hpB : InCell p (tubeCell L (3 * k + 2)))
    (hqB : InCell q (tubeCell L (3 * k + 2))) (hpz : InCell p z) (hqz : InCell q z)
    (hz : z ∈ exteriorCells L) : ({p, q} : Finset GridPoint) ∈ meridian L k := by
  obtain ⟨j, hj0, hj, hjA, hne⟩ := h.exists_meridian_side hpq hle hpA hqA hpB hqB hpz hqz hz
  obtain ⟨i, s, hs, hd⟩ := h.exists_direction k
  have hs' := (abs_eq zero_le_one).1 hs
  have cA := fun m => (coord_middle (L := L) k m).1
  have cB := fun m => (coord_middle (L := L) k m).2
  have hji : j ≠ i := fun e => by rw [e, hd, if_pos rfl] at hj0; omega
  have hc : ∀ m, coord (min (tubeCell L (3 * k + 1)) (tubeCell L (3 * k + 2))) m =
      if m = i then coord p m - 1 else coord (tubeCell L (3 * k + 1)) m := by
    have hp := hpA i; have hp' := hpB i
    rw [cA, hd, if_pos rfl] at hp
    rw [cB, hd, if_pos rfl] at hp'
    intro m
    rcases hs' with rfl | rfl
    · rw [min_eq_left (le_of_coord_le fun l => by rw [cA, cB, hd]; split_ifs <;> omega)]
      split_ifs with hm
      · subst hm; rw [cA, hd, if_pos rfl]; omega
      · rfl
    · rw [min_eq_right (le_of_coord_le fun l => by rw [cA, cB, hd]; split_ifs <;> omega)]
      split_ifs with hm
      · subst hm; rw [cB, hd, if_pos rfl]; omega
      · rw [cB, cA, hd, if_neg hm]; ring
  simp only [meridian, squareRim, mem_biUnion, mem_filter, mem_univ, true_and, mem_compl,
    mem_singleton, mem_image, mem_powerset]
  refine ⟨i, fun e => ?_, j, hji,
    univ.filter fun m => m = i ∨ coord p m = coord (tubeCell L (3 * k + 1)) m + 1,
    ⟨fun m hm => ?_, by simp⟩, ?_⟩
  · have := hd i
    simp only [direction, if_true] at this
    omega
  · rw [mem_compl, mem_singleton]
    rintro rfl
    simp only [mem_filter, mem_univ, true_and] at hm
    rcases hm with e | e
    exacts [hji e, by omega]
  · have hpm := fun m => hpA m
    congr 1
    · refine GridPoint.ext fun m => ?_
      rw [coord_corner, hc]
      simp only [mem_filter, mem_univ, true_and]
      have := hpm m
      split_ifs <;> simp_all
    · congr 1
      refine GridPoint.ext fun m => ?_
      rw [coord_corner, hc]
      simp only [mem_insert, mem_filter, mem_univ, true_and]
      have := hpm m
      rcases eq_or_ne m j with rfl | hmj
      · simp [hji]; omega
      · rw [hne m hmj]
        simp only [hmj, false_or]
        split_ifs <;> simp_all

/-- Of the cells of the tube only the middle two of its step have the vertices of a meridian
side. -/
theorem eq_middle {k a : ℕ} {p : GridPoint} (hpA : InCell p (tubeCell L (3 * k + 1)))
    (hpB : InCell p (tubeCell L (3 * k + 2))) (hpa : InCell p (tubeCell L a)) :
    tubeCell L a = tubeCell L (3 * k + 1) ∨ tubeCell L a = tubeCell L (3 * k + 2) := by
  obtain ⟨i, s, hs, hd⟩ := h.exists_direction k
  have hs' := (abs_eq zero_le_one).1 hs
  have c₀ : coord (tubeCell L (3 * k)) i = 3 * coord (point L k) i := by
    rw [coord_tubeCell, show 3 * k / 3 = k by omega, show 3 * k % 3 = 0 by omega]; simp
  have c₃ : coord (tubeCell L (3 * k + 3)) i = 3 * coord (point L k) i + 3 * s := by
    rw [tubeCell_succ L (3 * k + 2), (coord_middle k i).2, show (3 * k + 2) / 3 = k by omega, hd,
      if_pos rfl]; ring
  have hA := hpA i; have hB := hpB i; have ha := hpa i
  rw [(coord_middle k i).1, hd, if_pos rfl] at hA
  rw [(coord_middle k i).2, hd, if_pos rfl] at hB
  have bad₀ : tubeCell L a ≠ tubeCell L (3 * k) := fun e => by rw [e, c₀] at ha; omega
  have bad₃ : tubeCell L a ≠ tubeCell L (3 * k + 3) := fun e => by rw [e, c₃] at ha; omega
  have n₁ := h.modEq_of_near (InCell.abs_sub_le hpA hpa)
  have n₂ := h.modEq_of_near (InCell.abs_sub_le hpB hpa)
  have c : ∀ {b b'}, b ≡ b' [MOD 3 * L.length] → tubeCell L b = tubeCell L b' :=
    fun e => tubeCell_congr L e
  rcases n₁ with e | e | e | e | e
  · exact .inl (c e)
  · exact .inr (c e)
  · exact absurd (c (Nat.ModEq.add_right_cancel' 1 e)).symm bad₀
  · exact absurd (c e) bad₃
  · rcases n₂ with e' | e' | e' | e' | e'
    · exact .inr (c e')
    · exact absurd (c e') bad₃
    · exact .inl (c (Nat.ModEq.add_right_cancel' 1 e').symm)
    · exfalso
      -- two ahead and three back: the chain would have length five
      have h5 : 5 ≡ 0 [MOD 3 * L.length] := Nat.ModEq.add_left_cancel' (3 * k + 1) <| by
        have := (e'.add_right 2).symm.trans
          (show a + 2 ≡ 3 * k + 1 [MOD 3 * L.length] from e.symm)
        simpa [Nat.add_assoc] using this
      have := Nat.le_of_dvd (by omega) (Nat.modEq_zero_iff_dvd.1 h5)
      have := h.four_le
      omega
    · exact absurd (c (Nat.ModEq.add_right_cancel' 2 e')).symm bad₀

/-- On a middle cell only one triangle towards the exterior is at a meridian side. -/
theorem triangle_unique {k : ℕ} {p q Z : GridPoint}
    (hZ : Z = tubeCell L (3 * k + 1) ∨ Z = tubeCell L (3 * k + 2)) (hpq : p ≠ q)
    (hle : ∀ i, coord p i ≤ coord q i) (hpA : InCell p (tubeCell L (3 * k + 1)))
    (hqA : InCell q (tubeCell L (3 * k + 1))) (hpB : InCell p (tubeCell L (3 * k + 2)))
    (hqB : InCell q (tubeCell L (3 * k + 2))) {F F' : Finset GridPoint} {c c' : GridPoint}
    {l l' : Fin 3} (hc : c ∈ exteriorCells L) (hc' : c' ∈ exteriorCells L)
    (hl : |coord Z l - coord c l| = 1) (hne : ∀ m, m ≠ l → coord Z m = coord c m)
    (hl' : |coord Z l' - coord c' l'| = 1) (hne' : ∀ m, m ≠ l' → coord Z m = coord c' m)
    (h3 : F.card = 3) (h3' : F'.card = 3) (hgf : IsGridFace coord F)
    (hgf' : IsGridFace coord F') (hF : ∀ a ∈ F, InCell a c ∧ InCell a Z)
    (hF' : ∀ a ∈ F', InCell a c' ∧ InCell a Z) (hp : p ∈ F) (hq : q ∈ F) (hp' : p ∈ F')
    (hq' : q ∈ F') : F = F' := by
  obtain ⟨i, s, hs, hd⟩ := h.exists_direction k
  have hs' := (abs_eq zero_le_one).1 hs
  have cA := fun m => (coord_middle (L := L) k m).1
  have cB := fun m => (coord_middle (L := L) k m).2
  obtain ⟨j, hj0, hjp, -, hjne⟩ :=
    h.exists_meridian_side hpq hle hpA hqA hpB hqB (hF p hp).1 (hF q hq).1 hc
  have hji : j ≠ i := fun e => by rw [e, hd, if_pos rfl] at hj0; omega
  -- the square of `F` is across a coordinate off the step and off the side
  have axis : ∀ {c : GridPoint} {l : Fin 3}, c ∈ exteriorCells L → |coord Z l - coord c l| = 1 →
      (∀ m, m ≠ l → coord Z m = coord c m) → InCell p c → InCell q c → InCell p Z → InCell q Z →
      l ≠ i ∧ l ≠ j := by
    intro c l hc hl hne hpc hqc hpZ hqZ
    refine ⟨?_, ?_⟩
    · rintro rfl
      have c₀ : ∀ m, coord (tubeCell L (3 * k)) m = 3 * coord (point L k) m := fun m => by
        rw [coord_tubeCell, show 3 * k / 3 = k by omega, show 3 * k % 3 = 0 by omega]; simp
      have c₃ : ∀ m, coord (tubeCell L (3 * k + 3)) m =
          3 * coord (point L k) m + 3 * direction L k m := fun m => by
        rw [tubeCell_succ L (3 * k + 2), cB, show (3 * k + 2) / 3 = k by omega]; ring
      refine (mem_sdiff.1 hc).2 ?_
      have hl1 := (abs_eq zero_le_one).1 hl
      obtain ⟨b, hb⟩ : ∃ b, ∀ m, coord (tubeCell L b) m = coord c m := by
        have hrest : ∀ m, m ≠ l → coord c m = 3 * coord (point L k) m := fun m hm => by
          rw [← hne m hm]
          rcases hZ with rfl | rfl
          · rw [cA, hd, if_neg hm]; ring
          · rw [cB, hd, if_neg hm]; ring
        rcases hZ with rfl | rfl
        · rw [cA, hd, if_pos rfl] at hl1
          by_cases hcl : coord c l = 3 * coord (point L k) l
          · exact ⟨3 * k, fun m => by
              rcases eq_or_ne m l with rfl | hm
              exacts [(c₀ m).trans hcl.symm, (c₀ m).trans (hrest m hm).symm]⟩
          · exact ⟨3 * k + 2, fun m => by
              rcases eq_or_ne m l with rfl | hm
              · rw [cB, hd, if_pos rfl]; omega
              · rw [cB, hd, if_neg hm, hrest m hm]; ring⟩
        · rw [cB, hd, if_pos rfl] at hl1
          by_cases hcl : coord c l = 3 * coord (point L k) l + 3 * s
          · exact ⟨3 * k + 3, fun m => by
              rcases eq_or_ne m l with rfl | hm
              · rw [c₃, hd, if_pos rfl, hcl]
              · rw [c₃, hd, if_neg hm, hrest m hm]; ring⟩
          · exact ⟨3 * k + 1, fun m => by
              rcases eq_or_ne m l with rfl | hm
              · rw [cA, hd, if_pos rfl]; omega
              · rw [cA, hd, if_neg hm, hrest m hm]; ring⟩
      exact GridPoint.ext hb ▸ tubeCell_mem L h.length_pos
    · rintro rfl
      have := hpc l; have := hqc l; have := hpZ l; have := hqZ l
      rcases (abs_eq zero_le_one).1 hl with e | e <;> omega
  obtain ⟨hli, hlj⟩ := axis hc hl hne (hF p hp).1 (hF q hq).1 (hF p hp).2 (hF q hq).2
  obtain ⟨hli', hlj'⟩ := axis hc' hl' hne' (hF' p hp').1 (hF' q hq').1 (hF' p hp').2 (hF' q hq').2
  obtain rfl : l' = l :=
    ((axis_eq i j l hji.symm hli.symm hlj.symm l').resolve_left hli').resolve_left hlj'
  have hcc : c' = c := GridPoint.ext fun m => by
    rcases eq_or_ne m l' with rfl | hm
    · have := (hF p hp).1 m; have := (hF p hp).2 m; have := (hF' p hp').1 m
      rcases (abs_eq zero_le_one).1 hl with e | e <;>
        rcases (abs_eq zero_le_one).1 hl' with e' | e' <;> omega
    · exact (hne' m hm).symm.trans (hne m hm)
  -- the third vertex is determined
  have third : ∀ {G : Finset GridPoint}, G.card = 3 → IsGridFace coord G →
      (∀ a ∈ G, InCell a c ∧ InCell a Z) → p ∈ G → q ∈ G → ∃ r, r ∉ ({p, q} : Finset GridPoint) ∧
        G = {p, q, r} ∧ coord r l' = coord p l' ∧ coord r i ≠ coord p i ∧
        coord r j = if coord p i < coord r i then coord q j else coord p j := by
    intro G hG hgG hGc hpG hqG
    obtain ⟨⟨a, ha, hav⟩, b, hb, hbv⟩ := exists_both_values hG (fun a ha => (hGc a ha).1)
      (fun a ha => (hGc a ha).2) hl hne (Ne.symm hli)
    obtain ⟨r, hr, hri⟩ : ∃ r ∈ G, coord r i ≠ coord p i := by
      by_cases hpa : coord a i = coord p i
      · exact ⟨b, hb, by omega⟩
      · exact ⟨a, ha, hpa⟩
    have hqi : coord q i = coord p i := hjne i hji.symm
    have hrn : r ∉ ({p, q} : Finset GridPoint) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun e => hri (e ▸ rfl), fun e => hri (e ▸ hqi)⟩
    refine ⟨r, hrn, (eq_of_subset_of_card_le (by simp [insert_subset_iff, hpG, hqG, hr]) ?_).symm,
      ?_, hri, ?_⟩
    · simp only [mem_insert, mem_singleton, not_or] at hrn
      rw [hG, card_insert_of_notMem (by simp [hpq, Ne.symm hrn.1]), card_pair (Ne.symm hrn.2)]
    · have := (hGc p hpG).1 l'; have := (hGc p hpG).2 l'
      have := (hGc r hr).1 l'; have := (hGc r hr).2 l'
      rcases (abs_eq zero_le_one).1 hl with e | e <;> omega
    · have rp := (hgG r hr p hpG).1
      have rq := (hgG r hr q hqG).1
      have := (hGc r hr).1 j; have := (hGc p hpG).1 j; have := (hGc q hqG).1 j
      split_ifs with hlt
      · rcases rq with e | e
        · have : coord r i ≤ coord q i := e i
          omega
        · have : coord q j ≤ coord r j := e j
          omega
      · rcases rp with e | e
        · have : coord r j ≤ coord p j := e j
          omega
        · have : coord p i ≤ coord r i := e i
          omega
  obtain ⟨r, -, rfl, hr₁, hr₂, hr₃⟩ := third h3 hgf hF hp hq
  obtain ⟨r', -, rfl, hr₁', hr₂', hr₃'⟩ := third h3' hgf' (hcc ▸ hF') hp' hq'
  have hi' : coord r i = coord r' i := by
    have := (hF r (by simp)).1 i; have := (hF' r' (by simp)).1 i; have := (hF p hp).1 i
    have hm : coord c' i = coord c i := by rw [hcc]
    omega
  suffices r = r' by rw [this]
  refine GridPoint.ext fun m => ?_
  rcases (axis_eq i j l' hji.symm hli.symm hlj.symm m) with rfl | rfl | rfl
  exacts [hi', by rw [hr₃, hr₃', hi'], hr₁.trans hr₁'.symm]

end Canon.IsLatticePolygon
