import Canon.Lemmas.YangLeeNet.Commute
import Canon.Lemmas.YangLeeNet.Symmetry
import Canon.Lemmas.SharedLemmas.Switch.YangLee.Torus

/-!
# The loops of a honeycomb torus commute

On a torus with at least three cells in both directions two faces either share exactly one side
or do not touch, so all loops commute.
-/

namespace SharedLemmas.GoldenNet

open YangLeeNet

variable {a b : ℕ}

/-- In `ZMod n` for `n ≥ 3`, neither `1` nor `1 + 1` is zero. -/
theorem one_two_ne_zero {n : ℕ} (hn : 3 ≤ n) :
    (1 : ZMod n) ≠ 0 ∧ (1 : ZMod n) + 1 ≠ 0 := by
  have h : ∀ m : ℕ, 0 < m → m < 3 → (m : ZMod n) ≠ 0 := fun m h0 h3 hm =>
    absurd (Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff m n).1 hm)) (by omega)
  have h1 := h 1 (by omega) (by omega)
  have h2 := h 2 (by omega) (by omega)
  refine ⟨by simpa using h1, ?_⟩
  rw [one_add_one_eq_two]
  simpa using h2

/-- Two faces with a common side, or a leg of one a side of the other, are equal or adjacent. -/
theorem sub_of_faceSide_eq {f g : ZMod a × ZMod b} {x y : Fin 6}
    (h : faceSide f x = faceSide g y ∨ faceLeg f x = faceSide g y ∨ faceLeg g x = faceSide f y) :
    g = f ∨ g = (f.1 - 1, f.2 + 1) ∨ g = (f.1, f.2 + 1) ∨ g = (f.1 + 1, f.2) ∨
      g = (f.1 + 1, f.2 - 1) ∨ g = (f.1, f.2 - 1) ∨ g = (f.1 - 1, f.2) := by
  obtain ⟨i, j⟩ := f
  obtain ⟨i', j'⟩ := g
  fin_cases x <;> fin_cases y <;> simp [faceSide, faceLeg, Prod.ext_iff] at h ⊢ <;> grind

variable {K : Type*} [CommRing K] (p : Param K)

/-- The loop of a face commutes with that of the neighbour across one of the first three
sides. -/
theorem loop_face_comm_of_adjacent (ha : 3 ≤ a) (hb : 3 ≤ b) (i : ZMod a) (j : ZMod b)
    (k : Fin 3) (φ : (TorusEdge a b → Bool) → K) :
    let g : ZMod a × ZMod b := ![(i - 1, j + 1), (i, j + 1), (i + 1, j)] k
    let F := face (a := a) (b := b) (by omega) (by omega)
    (F (i, j)).loop p ((F g).loop p φ) = (F g).loop p ((F (i, j)).loop p φ) := by
  intro g F
  obtain ⟨ha1, ha2⟩ := one_two_ne_zero ha
  obtain ⟨hb1, hb2⟩ := one_two_ne_zero hb
  have hA : (2 : ZMod a) = 1 + 1 := one_add_one_eq_two.symm
  have key : ∀ (k k' : Fin 6), ((F (i, j)).shift k).side 0 = ((F g).shift k').side 0 →
      (∀ x y, ((F (i, j)).shift k).side x = ((F g).shift k').side y → x = 0 ∧ y = 0) →
      ((F (i, j)).shift k).leg 5 = ((F g).shift k').side 1 →
      ((F (i, j)).shift k).leg 0 = ((F g).shift k').side 5 →
      ((F g).shift k').leg 5 = ((F (i, j)).shift k).side 1 →
      ((F g).shift k').leg 0 = ((F (i, j)).shift k).side 5 →
      (∀ x y, x ≠ 0 → x ≠ 5 → ((F (i, j)).shift k).leg x ≠ ((F g).shift k').side y) →
      (∀ x y, x ≠ 0 → x ≠ 5 → ((F g).shift k').leg x ≠ ((F (i, j)).shift k).side y) →
      (F (i, j)).loop p ((F g).loop p φ) = (F g).loop p ((F (i, j)).loop p φ) := by
    intro k k' h0 hs h1 h2 h3 h4 h5 h6
    have := Hexagon.loop_comm_of_adjacent p h0 hs h1 h2 h3 h4 h5 h6 φ
    simpa only [Hexagon.loop_shift] using this
  fin_cases k
  · refine key 0 3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [F, g, face, Hexagon.shift, faceSide, faceLeg, Fin.forall_fin_succ, Prod.ext_iff,
        sub_eq_add_neg, add_assoc, hA, eq_neg_iff_add_eq_zero, neg_eq_iff_add_eq_zero, ha1, hb1,
        ha2, hb2]
  · refine key 1 4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [F, g, face, Hexagon.shift, faceSide, faceLeg, Fin.forall_fin_succ, Prod.ext_iff,
        sub_eq_add_neg, add_assoc, hA, eq_neg_iff_add_eq_zero, neg_eq_iff_add_eq_zero, ha1, hb1,
        ha2, hb2]
  · refine key 2 5 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [F, g, face, Hexagon.shift, faceSide, faceLeg, Fin.forall_fin_succ, Prod.ext_iff,
        sub_eq_add_neg, add_assoc, hA, eq_neg_iff_add_eq_zero, neg_eq_iff_add_eq_zero, ha1, hb1,
        ha2, hb2]

/-- On a torus with at least three cells in both directions the loops of any two faces
commute. -/
theorem loop_face_comm (ha : 3 ≤ a) (hb : 3 ≤ b) (f g : ZMod a × ZMod b)
    (φ : (TorusEdge a b → Bool) → K) :
    (face (by omega) (by omega) f).loop p ((face (by omega) (by omega) g).loop p φ) =
      (face (by omega) (by omega) g).loop p ((face (by omega) (by omega) f).loop p φ) := by
  obtain ⟨i, j⟩ := f
  obtain ⟨i', j'⟩ := g
  by_cases h : ∃ x y, faceSide (i, j) x = faceSide (i', j') y ∨
      faceLeg (i, j) x = faceSide (i', j') y ∨ faceLeg (i', j') x = faceSide (i, j) y
  · obtain ⟨x, y, h⟩ := h
    have key := fun i j k => loop_face_comm_of_adjacent p ha hb i j k φ
    rcases sub_of_faceSide_eq h with e | e | e | e | e | e | e <;> rw [e]
    · exact key i j 0
    · exact key i j 1
    · exact key i j 2
    · simpa using (key (i + 1) (j - 1) 0).symm
    · simpa using (key i (j - 1) 1).symm
    · simpa using (key (i - 1) j 2).symm
  · push Not at h
    exact Hexagon.loop_comm_of_disjoint p (fun x y => (h x y).1) (fun x y => (h x y).2.1)
      (fun x y => (h x y).2.2) φ

end SharedLemmas.GoldenNet
