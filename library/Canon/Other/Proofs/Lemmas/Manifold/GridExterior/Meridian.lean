import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Good
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.Tube

/-!
# Meridians of the tube

Let an edge function mod 2 be even on every rim of the exterior. Then it is even on each square
between the tube and the exterior, as this is two triangles, and on the six faces of a cell its
totals add up to zero. So it has one total on all the squares between successive cells of the
tube, and in particular on all the meridians, which consist of boundary edges.

## Main results

* `Canon.IsLatticePolygon.sum_sharedRim`: one total on all the squares across the tube.
* `Canon.IsLatticePolygon.hasEqualParity_meridians`.
-/

-- the instances on nested products of the vertices need a longer search
set_option synthInstance.maxSize 500

namespace Canon

open Finset Equiv

namespace GridPoint

/-- The sides of the upper or lower face of a cell across an axis, by sets of raised axes. -/
private def rimAxes (i : Fin 3) (up : Bool) : Finset (Finset (Finset (Fin 3))) :=
  ({i}ᶜ : Finset (Fin 3)).biUnion fun j =>
    (({j}ᶜ : Finset (Fin 3)).powerset.filter (i ∈ ·)).image fun S =>
      if up then {S, insert j S} else {S.erase i, (insert j S).erase i}

/-- The neighbouring cell of a cell across one of its faces. -/
def neighbour (c : GridPoint) (i : Fin 3) (up : Bool) : GridPoint :=
  ofCoord (Function.update (coord c) i (coord c i + if up then 1 else -1))

/-- The coordinates of a neighbouring cell. -/
@[simp]
theorem coord_neighbour (c : GridPoint) (i : Fin 3) (up : Bool) (l : Fin 3) :
    coord (neighbour c i up) l = coord c l + if l = i then (if up then 1 else -1) else 0 := by
  rcases eq_or_ne l i with rfl | h <;> simp [neighbour, *]

/-- The sides of the square between two cells. -/
def sharedRim (c c' : GridPoint) : Finset (Finset GridPoint) :=
  univ.filter (fun i => coord c' i ≠ coord c i) |>.biUnion (squareRim (min c c'))

/-- The square between two cells does not depend on their order. -/
theorem sharedRim_comm (c c' : GridPoint) : sharedRim c c' = sharedRim c' c := by
  simp only [sharedRim, min_comm c c', ne_comm (a := coord c' _)]

/-- The square between a cell and a neighbour, by corners of the cell. -/
private theorem sharedRim_neighbour (c : GridPoint) (i : Fin 3) (up : Bool) :
    sharedRim c (neighbour c i up) = (rimAxes i up).image (Finset.image (corner c)) := by
  have hf : univ.filter (fun l => coord (neighbour c i up) l ≠ coord c l) = {i} := by
    ext l
    rcases eq_or_ne l i with rfl | h <;> cases up <;> simp [*]
  rw [sharedRim, hf, singleton_biUnion, squareRim, rimAxes, biUnion_image]
  cases up
  · have hle : neighbour c i false ≤ c := le_of_coord_le fun l => by
      simp only [coord_neighbour, Bool.false_eq_true, if_false]
      split_ifs <;> omega
    have hcorner : ∀ S : Finset (Fin 3), i ∈ S →
        corner (neighbour c i false) S = corner c (S.erase i) := fun S hS =>
      GridPoint.ext fun l => by rcases eq_or_ne l i with rfl | h <;> simp [*]
    rw [min_eq_right hle]
    refine biUnion_congr rfl fun j hj => ?_
    rw [image_image]
    refine image_congr fun S hS => ?_
    simp only [coe_filter, Set.mem_ofPred_eq] at hS
    simp [image_insert, hcorner S hS.2, hcorner _ (mem_insert_of_mem hS.2)]
  · have hle : c ≤ neighbour c i true := le_of_coord_le fun l => by
      simp only [coord_neighbour, if_true]
      split_ifs <;> omega
    rw [min_eq_left hle]
    refine biUnion_congr rfl fun j hj => ?_
    rw [image_image]
    exact image_congr fun S _ => by simp [image_insert]

/-- Each edge of a cell is a side of two of its faces. -/
private theorem rimAxes_count : ∀ e : Finset (Finset (Fin 3)),
    ∑ p : Fin 3 × Bool, (if e ∈ rimAxes p.1 p.2 then (1 : ZMod 2) else 0) = 0 := by
  decide +kernel

/-- The two orders of the axes that begin or end with an axis, as the square is upper or lower. -/
private def squareOrders (i : Fin 3) (up : Bool) : Perm (Fin 3) × Perm (Fin 3) :=
  if up then (swap 0 i, swap 0 i * swap 1 2) else (swap 2 i, swap 2 i * swap 0 1)

/-- The rim of a face, by sets of raised axes. -/
private def faceRim (σ : Perm (Fin 3)) (k : Fin 4) : Finset (Finset (Finset (Fin 3))) :=
  ((univ.erase k).image (leadingAxes σ)).powersetCard 2

/-- A square is the sum of the rims of its two triangles. -/
private theorem rimAxes_eq : ∀ i up, ∀ e : Finset (Finset (Fin 3)),
    (if e ∈ faceRim (squareOrders i up).1 (if up then 0 else 3) then (1 : ZMod 2) else 0) +
      (if e ∈ faceRim (squareOrders i up).2 (if up then 0 else 3) then 1 else 0) =
        if e ∈ rimAxes i up then 1 else 0 := by
  decide +kernel

/-- A total over a set of edges of a cell. -/
private theorem sum_eq_sum_mul (g : Finset (Finset (Fin 3)) → ZMod 2)
    (A : Finset (Finset (Finset (Fin 3)))) :
    ∑ e ∈ A, g e = ∑ e, g e * if e ∈ A then 1 else 0 := by
  simp

/-- Totals over images under the corners of a cell. -/
private theorem sum_image_corner (c : GridPoint) (n : Finset GridPoint → ZMod 2)
    (A : Finset (Finset (Finset (Fin 3)))) :
    ∑ e ∈ A.image (Finset.image (corner c)), n e = ∑ e ∈ A, n (e.image (corner c)) :=
  sum_image fun _ _ _ _ e => Finset.image_injective (corner_injective c) e

/-- The totals on the six faces of a cell add up to zero. -/
theorem sum_sharedRim_cell (c : GridPoint) (n : Finset GridPoint → ZMod 2) :
    ∑ p : Fin 3 × Bool, ∑ e ∈ sharedRim c (neighbour c p.1 p.2), n e = 0 := by
  simp only [sharedRim_neighbour, sum_image_corner]
  rw [sum_congr rfl fun p _ => sum_eq_sum_mul _ _, sum_comm]
  exact sum_eq_zero fun e _ => by rw [← mul_sum, rimAxes_count, mul_zero]

/-- A square of a cell of the set or of a cell across it is even. -/
theorem sum_sharedRim_eq_zero {Q : Finset GridPoint} {n : Finset GridPoint → ZMod 2}
    (hn : ∀ F ∈ (kuhnComplex Q).triangles, ∑ e ∈ F.powersetCard 2, n e = 0) {c : GridPoint}
    {i : Fin 3} {up : Bool} (h : c ∈ Q ∨ neighbour c i up ∈ Q) :
    ∑ e ∈ sharedRim c (neighbour c i up), n e = 0 := by
  have hacr : ∀ σ : Perm (Fin 3), (if up then σ 0 else σ 2) = i →
      acrossCell c σ (if up then 0 else 3) = neighbour c i up := fun σ hσ =>
        GridPoint.ext fun l => by
    cases up <;> simp_all [acrossCell, acrossShift, Pi.single_apply]
  have tri : ∀ σ : Perm (Fin 3), (if up then σ 0 else σ 2) = i →
      ∑ e ∈ faceRim σ (if up then 0 else 3), n (e.image (corner c)) = 0 := fun σ hσ => by
    have hF : face c σ (if up then 0 else 3) ∈ (kuhnComplex Q).triangles := by
      rcases h with h | h
      · exact face_mem_triangles h _ _
      · rw [face_subset_across]
        exact face_mem_triangles (hacr σ hσ ▸ h) _ _
    have := hn _ hF
    rw [face, show (univ.erase (if up then 0 else 3 : Fin 4)).image
        (fun j => corner c (leadingAxes σ j)) =
          ((univ.erase (if up then 0 else 3 : Fin 4)).image (leadingAxes σ)).map
            ⟨corner c, corner_injective c⟩ by rw [map_eq_image, image_image]; rfl,
      powersetCard_map, sum_map] at this
    refine Eq.trans (sum_congr rfl fun e _ => congrArg n ?_) this
    exact (map_eq_image ⟨corner c, corner_injective c⟩ e).symm
  have t₁ := tri (squareOrders i up).1 (by cases up <;> simp [squareOrders])
  have t₂ := tri (squareOrders i up).2 (by
    cases up <;> simp [squareOrders, Equiv.swap_apply_of_ne_of_ne])
  rw [sharedRim_neighbour, sum_image_corner, sum_eq_sum_mul]
  simp only [← rimAxes_eq, mul_add, sum_add_distrib]
  rw [← sum_eq_sum_mul, ← sum_eq_sum_mul, t₁, t₂, add_zero]

end GridPoint

namespace IsLatticePolygon

open GridPoint LatticePolygon

variable {L : List (ℤ × ℤ × ℤ)}

/-- A meridian is the square between the two middle cells of its step. -/
theorem _root_.Canon.LatticePolygon.meridian_eq (k : ℕ) :
    meridian L k = sharedRim (tubeCell L (3 * k + 1)) (tubeCell L (3 * k + 2)) := by
  rw [meridian, sharedRim]
  congr 1
  ext l
  simp only [mem_filter, mem_univ, true_and]
  rw [tubeCell_succ L (3 * k + 1), show (3 * k + 1) / 3 = k by omega]
  simp only [direction]
  omega

variable (h : IsLatticePolygon L)

include h

/-- Successive cells of the tube are neighbours. -/
theorem exists_neighbour (a : ℕ) :
    ∃ i up, neighbour (tubeCell L a) i up = tubeCell L (a + 1) := by
  obtain ⟨i, s, hs, hd⟩ := h.exists_axis a
  refine ⟨i, decide (s = 1), GridPoint.ext fun l => ?_⟩
  rw [coord_neighbour, hd]
  rcases (abs_eq zero_le_one).1 hs with rfl | rfl <;> simp

/-- A neighbour off the tube of a cell of the tube is in the exterior. -/
theorem neighbour_mem_exteriorCells {a : ℕ} {i : Fin 3} {up : Bool}
    (hT : neighbour (tubeCell L a) i up ∉ tubeCells L) :
    neighbour (tubeCell L a) i up ∈ exteriorCells L :=
  mem_sdiff.2 ⟨h.mem_boxCells_of_near (a := a) fun l => by
    simp only [coord_neighbour]; split_ifs <;> simp, hT⟩

/-- A neighbour of a cell in the tube is the one before or the one after. -/
theorem eq_of_neighbour_mem {a : ℕ} {i : Fin 3} {up : Bool}
    (hT : neighbour (tubeCell L (a + 1)) i up ∈ tubeCells L) :
    neighbour (tubeCell L (a + 1)) i up = tubeCell L a ∨
      neighbour (tubeCell L (a + 1)) i up = tubeCell L (a + 2) := by
  obtain ⟨b, -, hb⟩ := mem_image.1 hT
  rcases h.modEq_of_adjacent (a := a + 1) (b := b) (i := i)
    (by rw [hb, coord_neighbour]; cases up <;> simp)
    (fun l hl => by simp [hb, hl]) with e | e
  · exact .inr (hb.symm.trans (tubeCell_congr L e))
  · exact .inl (hb.symm.trans (tubeCell_congr L (Nat.ModEq.add_right_cancel' 1 e.symm)))

/-- An edge function that is even on the rims of the exterior has one total on all the squares
between successive cells of the tube. -/
theorem sum_sharedRim {n : Finset GridPoint → ZMod 2}
    (hn : ∀ F ∈ (exterior L).triangles, ∑ e ∈ F.powersetCard 2, n e = 0) (a : ℕ) :
    ∑ e ∈ sharedRim (tubeCell L a) (tubeCell L (a + 1)), n e =
      ∑ e ∈ sharedRim (tubeCell L 0) (tubeCell L 1), n e := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [← ih]
    obtain ⟨i, u, hu⟩ := h.exists_neighbour (a + 1)
    obtain ⟨j, w, hw⟩ : ∃ j w, neighbour (tubeCell L (a + 1)) j w = tubeCell L a := by
      obtain ⟨j, w, hw⟩ := h.exists_neighbour a
      refine ⟨j, !w, GridPoint.ext fun l => ?_⟩
      rw [← hw]
      simp only [coord_neighbour]
      cases w <;> split_ifs <;> simp_all
    have hne : ((i, u) : Fin 3 × Bool) ≠ (j, w) := fun e => by
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      exact h.tubeCell_add_two_ne a (hu.symm.trans hw)
    have key := sum_sharedRim_cell (tubeCell L (a + 1)) n
    rw [Finset.sum_eq_add (i, u) (j, w) hne (fun p _ hp => ?_) (by simp) (by simp)] at key
    · simp only [hu, hw] at key
      rw [sharedRim_comm (tubeCell L a), CharTwo.add_eq_zero.1 key]
    · by_cases hT : neighbour (tubeCell L (a + 1)) p.1 p.2 ∈ tubeCells L
      · exfalso
        have inj : ∀ q : Fin 3 × Bool, neighbour (tubeCell L (a + 1)) p.1 p.2 =
            neighbour (tubeCell L (a + 1)) q.1 q.2 → p = q := fun q e => by
          have e' := fun l => congrArg (coord · l) e
          have h₁ := e' p.1
          simp only [coord_neighbour] at h₁
          split_ifs at h₁ <;> first | exact Prod.ext (by assumption) (by simp_all) | simp at h₁
        rcases h.eq_of_neighbour_mem hT with e | e
        · exact hp.2 (inj (j, w) (e.trans hw.symm))
        · exact hp.1 (inj (i, u) (e.trans hu.symm))
      · exact sum_sharedRim_eq_zero hn (.inr (h.neighbour_mem_exteriorCells hT))

/-- The meridians are made of boundary edges and every edge function that is even on the rims of
the exterior has one total on them. -/
theorem hasEqualParity_meridians : (exterior L).HasEqualParity (meridians L) := by
  have edge : ∀ μ ∈ meridians L, ∀ e ∈ μ,
      e ∈ (exterior L).edges ∧ (exterior L).IsBoundaryEdge e := by
    intro μ hμ e he
    obtain ⟨k, -, rfl⟩ := mem_image.1 hμ
    rw [meridian_eq] at he
    obtain ⟨i, up, hn⟩ := h.exists_neighbour (3 * k + 1)
    rw [← hn, sharedRim_neighbour, mem_image] at he
    obtain ⟨p, hp, rfl⟩ := he
    obtain ⟨A, B, l, rfl, hsub, hAB, hl⟩ :
        ∃ A B l, ({A, B} : Finset (Finset (Fin 3))) = p ∧ A ⊆ B ∧ A ≠ B ∧
          (l ≠ i ∧ (l ∈ A ↔ l ∈ B)) := by
      exact (by decide +kernel : ∀ i up, ∀ q ∈ rimAxes i up, ∃ A B l,
        ({A, B} : Finset (Finset (Fin 3))) = q ∧ A ⊆ B ∧ A ≠ B ∧
          (l ≠ i ∧ (l ∈ A ↔ l ∈ B))) i up p hp
    set c := tubeCell L (3 * k + 1) with hc
    set x := neighbour c l (decide (l ∈ A)) with hx
    have hxT : x ∉ tubeCells L := fun hT => by
      have hd : ∀ m, direction L k m = coord (tubeCell L (3 * k + 2)) m - coord c m := fun m => by
        rw [hc, tubeCell_succ L (3 * k + 1), show (3 * k + 1) / 3 = k by omega]
        ring
      have hl0 : direction L k l = 0 := by
        rw [hd, ← hn]
        simp [hl.1]
      rcases h.eq_of_neighbour_mem (a := 3 * k) hT with e | e <;>
        have e' := congrArg (coord · l) e <;>
        simp only [coord_neighbour] at e'
      · rw [tubeCell_succ L (3 * k), show 3 * k / 3 = k by omega, hl0] at e'
        split_ifs at e' <;> simp_all
      · rw [show 3 * k + 2 = 3 * k + 1 + 1 from rfl, tubeCell_succ L (3 * k + 1),
          show (3 * k + 1) / 3 = k by omega, hl0] at e'
        split_ifs at e' <;> simp_all
    have hQ := h.neighbour_mem_exteriorCells hxT
    have inX : ∀ S, (l ∈ S ↔ l ∈ A) → InCell (corner c S) x := fun S hS m => by
      simp only [hx, coord_neighbour, coord_corner]
      rcases eq_or_ne m l with rfl | hm
      · by_cases hm : m ∈ A <;> simp [hm, hS]
      · rw [if_neg hm, add_zero]
        split_ifs <;> simp
    obtain ⟨τ, ha, hb⟩ := exists_kuhnTet_of_inCell (inX A Iff.rfl) (inX B hl.2.symm)
      (coord_corner_le c hsub)
    have hne : corner c A ≠ corner c B := fun e => hAB (corner_injective c e)
    rw [image_insert, image_singleton]
    refine ⟨(exterior L).mem_edges.2 ⟨_, mem_kuhnComplex.2 ⟨x, hQ, τ, rfl⟩,
      by simp [insert_subset_iff, ha, hb], card_pair hne⟩, ?_⟩
    exact isBoundaryEdge_of_inCell (x := c) ha hb hQ
      (fun m => by simp only [coord_corner]; split_ifs <;> simp)
      (fun m => by simp only [coord_corner]; split_ifs <;> simp)
      (fun hcQ => (mem_sdiff.1 hcQ).2 (tubeCell_mem L h.length_pos))
  refine ⟨fun μ hμ e he => (edge μ hμ e he).1, fun μ hμ e he => ?_, fun n hn μ hμ μ' hμ' => ?_⟩
  · obtain ⟨F, hF, hFb⟩ := (edge μ hμ e he).2
    exact ⟨F, hF, hFb.2⟩
  · obtain ⟨k, -, rfl⟩ := mem_image.1 hμ
    obtain ⟨k', -, rfl⟩ := mem_image.1 hμ'
    rw [meridian_eq, meridian_eq]
    exact (h.sum_sharedRim hn (3 * k + 1)).trans (h.sum_sharedRim hn (3 * k' + 1)).symm

end IsLatticePolygon

end Canon
