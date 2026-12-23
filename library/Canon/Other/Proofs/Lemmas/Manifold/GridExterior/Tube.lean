import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.Basic
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.Cochain
import Mathlib.Data.List.GetD

/-!
# The tube of a lattice polygon

The cells of the tube form one closed chain of cells, each across a square from the next, and
cells of it that touch along an edge are at most two steps apart with the cell between them a
common neighbour. So the exterior is a pseudo-manifold, oriented and exact.

## Main results

* `Canon.LatticePolygon.tubeCell_succ`: the chain.
* `Canon.IsLatticePolygon.modEq_of_near`: cells of the tube touch only near in the chain.
* `Canon.IsLatticePolygon.isPseudoManifold_exterior`.
-/

namespace Canon

open Finset GridPoint LatticePolygon

namespace LatticePolygon

variable (L : List (ℤ × ℤ × ℤ))

/-- The direction of the step that begins at the `k`-th point. -/
def direction (k : ℕ) (i : Fin 3) : ℤ := coord (point L (k + 1)) i - coord (point L k) i

/-- The points repeat with the length of the polygon. -/
theorem point_congr {a b : ℕ} (h : a ≡ b [MOD L.length]) : point L a = point L b := by
  rw [point, point, h]

/-- The coordinates of a cell of the tube. -/
theorem coord_tubeCell (k : ℕ) (i : Fin 3) :
    coord (tubeCell L k) i = 3 * coord (point L (k / 3)) i + (k % 3 : ℕ) * direction L (k / 3) i := by
  simp [tubeCell, direction]

/-- Each cell of the tube is a step in the direction of its piece from the one before. -/
theorem tubeCell_succ (k : ℕ) (i : Fin 3) :
    coord (tubeCell L (k + 1)) i = coord (tubeCell L k) i + direction L (k / 3) i := by
  rw [coord_tubeCell, coord_tubeCell]
  rcases Nat.lt_or_ge (k % 3) 2 with h | h
  · rw [show (k + 1) / 3 = k / 3 by omega, show (k + 1) % 3 = k % 3 + 1 by omega]
    push_cast
    ring
  · rw [show (k + 1) / 3 = k / 3 + 1 by omega, show (k + 1) % 3 = 0 by omega,
      show k % 3 = 2 by omega]
    simp only [direction]
    push_cast
    ring

/-- The cells of the tube repeat with thrice the length of the polygon. -/
theorem tubeCell_congr {a b : ℕ} (h : a ≡ b [MOD 3 * L.length]) : tubeCell L a = tubeCell L b := by
  have h3 : a % 3 = b % 3 := h.of_dvd (dvd_mul_right 3 _)
  have hq : a / 3 ≡ b / 3 [MOD L.length] := by
    refine Nat.ModEq.mul_left_cancel' (c := 3) (by omega) ?_
    refine Nat.ModEq.add_right_cancel' (b % 3) ?_
    rw [Nat.div_add_mod b 3, ← h3, Nat.div_add_mod a 3]
    exact h
  refine GridPoint.ext fun i => ?_
  rw [coord_tubeCell, coord_tubeCell, h3, point_congr L hq, direction, direction,
    point_congr L hq, point_congr L (hq.add_right 1)]

/-- Every cell of the chain is in the tube. -/
theorem tubeCell_mem {a : ℕ} (hL : 0 < L.length) : tubeCell L a ∈ tubeCells L :=
  mem_image.2 ⟨a % (3 * L.length), mem_range.2 (Nat.mod_lt _ (by omega)),
    tubeCell_congr L (Nat.mod_modEq _ _)⟩

/-- The bound is one. -/
theorem abs_coord_le_radius {k : ℕ} (i : Fin 3) : |coord (point L k) i| ≤ radius L := by
  have key : ∀ (M : List (ℤ × ℤ × ℤ)), ∀ v ∈ M, max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs) ≤
      radius M := by
    intro M
    induction M with
    | nil => simp
    | cons w M ih =>
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact le_max_right _ _
      · exact (ih v hv).trans (le_max_left _ _)
  obtain ⟨v, hv⟩ : ∃ v, v = L.getD (k % L.length) 0 := ⟨_, rfl⟩
  have hmax : max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs) ≤ radius L := by
    by_cases h : k % L.length < L.length
    · exact key L v (by rw [hv, List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)
    · rw [hv, List.getD_eq_default _ _ (not_lt.1 h)]
      simp
  simp only [point, ← hv]
  fin_cases i <;> simp [coord, abs_le] <;> omega

/-- The box is the product of three intervals. -/
theorem mem_boxCells {c : GridPoint} :
    c ∈ boxCells L ↔ ∀ i, |coord c i| ≤ 3 * (radius L : ℤ) + 2 := by
  simp only [boxCells, mem_image, mem_product, mem_range, Prod.exists]
  constructor
  · rintro ⟨x, y, z, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ⟨d, hd, rfl⟩⟩, rfl⟩ i
    rw [abs_le]
    fin_cases i <;> simp [coord] <;> omega
  · intro h
    have h0 := abs_le.1 (h 0)
    have h1 := abs_le.1 (h 1)
    have h2 := abs_le.1 (h 2)
    refine ⟨coord c 0, coord c 1, coord c 2,
      ⟨⟨(coord c 0 + (3 * radius L + 2)).toNat, by omega, by omega⟩,
        ⟨(coord c 1 + (3 * radius L + 2)).toNat, by omega, by omega⟩,
        ⟨(coord c 2 + (3 * radius L + 2)).toNat, by omega, by omega⟩⟩, ofCoord_coord c⟩

end LatticePolygon

namespace IsLatticePolygon

variable {L : List (ℤ × ℤ × ℤ)} (h : IsLatticePolygon L)

include h

/-- A lattice polygon has points. -/
theorem length_pos : 0 < L.length := by have := h.four_le; omega

/-- Each step is a unit vector. -/
theorem exists_direction (k : ℕ) :
    ∃ i : Fin 3, ∃ s : ℤ, |s| = 1 ∧ ∀ l, direction L k l = if l = i then s else 0 := by
  have e := h.step (k % L.length) (Nat.mod_lt _ h.length_pos)
  rw [Nat.mod_add_mod] at e
  obtain ⟨u, hu⟩ : ∃ u, u = direction L k := ⟨_, rfl⟩
  have hs : |u 0| + |u 1| + |u 2| = 1 := by
    rw [hu]; simpa [direction, point, coord] using e
  rw [← hu]
  have := abs_nonneg (u 0)
  have := abs_nonneg (u 1)
  have := abs_nonneg (u 2)
  have zero : ∀ {z : ℤ}, |z| = 0 → z = 0 := fun hz => abs_eq_zero.1 hz
  rcases (by omega : |u 0| = 1 ∧ |u 1| = 0 ∧ |u 2| = 0 ∨ |u 0| = 0 ∧ |u 1| = 1 ∧ |u 2| = 0 ∨
      |u 0| = 0 ∧ |u 1| = 0 ∧ |u 2| = 1) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact ⟨0, u 0, a, fun l => by fin_cases l <;> simp [zero b, zero c]⟩
  · exact ⟨1, u 1, b, fun l => by fin_cases l <;> simp [zero a, zero c]⟩
  · exact ⟨2, u 2, c, fun l => by fin_cases l <;> simp [zero a, zero b]⟩

/-- The coordinates of a step are at most one in absolute value. -/
theorem abs_direction_le (k : ℕ) (i : Fin 3) : |direction L k i| ≤ 1 := by
  obtain ⟨j, s, hs, hd⟩ := h.exists_direction k
  rw [hd]
  split_ifs <;> simp [hs]

/-- Points that agree stand at the same place in the polygon. -/
theorem modEq_of_point_eq {a b : ℕ} (e : point L a = point L b) : a ≡ b [MOD L.length] := by
  have ha := Nat.mod_lt a h.length_pos
  have hb := Nat.mod_lt b h.length_pos
  have e' : L.getD (a % L.length) 0 = L.getD (b % L.length) 0 := by
    have h0 := congrArg (coord · 0) e
    have h1 := congrArg (coord · 1) e
    have h2 := congrArg (coord · 2) e
    simp [point, coord] at h0 h1 h2
    exact Prod.ext h0 (Prod.ext h1 h2)
  rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at e'
  exact h.nodup.getElem_inj_iff.1 e'

/-- No two successive steps go back and forth. -/
theorem not_modEq_add_two (a : ℕ) : ¬ a + 2 ≡ a [MOD L.length] := fun e => by
  have h2 : 2 ≡ 0 [MOD L.length] := Nat.ModEq.add_left_cancel' a e
  have := Nat.le_of_dvd two_pos (Nat.modEq_zero_iff_dvd.1 h2)
  have := h.four_le
  omega

/-- Cells of the tube that touch are at most two steps apart. -/
theorem modEq_of_near {a b : ℕ}
    (hab : ∀ i, |coord (tubeCell L b) i - coord (tubeCell L a) i| ≤ 1) :
    b ≡ a [MOD 3 * L.length] ∨ b ≡ a + 1 [MOD 3 * L.length] ∨ a ≡ b + 1 [MOD 3 * L.length] ∨
      b ≡ a + 2 [MOD 3 * L.length] ∨ a ≡ b + 2 [MOD 3 * L.length] := by
  -- the point nearest to a cell and the point towards which the cell lies from it
  have near : ∀ a, ∃ ν μ,
      (∀ i, coord (tubeCell L a) i =
          3 * coord (point L ν) i + (coord (point L μ) i - coord (point L ν) i)) ∧
        ν = (a + 1) / 3 ∧
        (a % 3 = 0 ∧ μ = ν ∨ a % 3 = 1 ∧ μ = ν + 1 ∨ a % 3 = 2 ∧ μ + 1 = ν) := by
    intro a
    refine ⟨(a + 1) / 3, if a % 3 = 1 then a / 3 + 1 else a / 3, fun i => ?_, rfl, ?_⟩
    · rw [coord_tubeCell, direction]
      rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with r | r | r
      · rw [r, if_neg (by omega), show (a + 1) / 3 = a / 3 by omega]
        simp
      · rw [r, if_pos rfl, show (a + 1) / 3 = a / 3 by omega]
        simp
      · rw [r, if_neg (by omega), show (a + 1) / 3 = a / 3 + 1 by omega]
        push_cast
        ring
    · split_ifs <;> omega
  obtain ⟨ν, μ, hA, hν, hμ⟩ := near a
  obtain ⟨ν', μ', hB, hν', hμ'⟩ := near b
  have unit : ∀ {ν μ : ℕ} {r : ℕ}, (r = 0 ∧ μ = ν ∨ r = 1 ∧ μ = ν + 1 ∨ r = 2 ∧ μ + 1 = ν) →
      (∀ i, |coord (point L μ) i - coord (point L ν) i| ≤ 1) ∧
      ∀ i j, coord (point L μ) i ≠ coord (point L ν) i →
        coord (point L μ) j ≠ coord (point L ν) j → i = j := by
    intro ν μ r hr
    rcases hr with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · simp
    · obtain ⟨q, s, -, hd⟩ := h.exists_direction ν
      refine ⟨fun i => h.abs_direction_le ν i, fun i j hi hj => ?_⟩
      have := hd i
      have := hd j
      simp only [direction] at *
      split_ifs at * <;> omega
    · obtain ⟨q, s, -, hd⟩ := h.exists_direction μ
      refine ⟨fun i => by rw [abs_sub_comm]; exact h.abs_direction_le μ i, fun i j hi hj => ?_⟩
      have := hd i
      have := hd j
      simp only [direction] at *
      split_ifs at * <;> omega
  obtain ⟨uA, oneA⟩ := unit hμ
  obtain ⟨uB, oneB⟩ := unit hμ'
  have key : ∀ i, coord (point L ν') i = coord (point L ν) i ∨
      (coord (point L μ) i ≠ coord (point L ν) i ∧ coord (point L ν') i = coord (point L μ) i ∧
        coord (point L μ') i = coord (point L ν) i) := fun i => by
    have h₁ := abs_le.1 (hab i)
    have h₂ := abs_le.1 (uA i)
    have h₃ := abs_le.1 (uB i)
    rw [hA, hB] at h₁
    omega
  by_cases same : point L ν' = point L ν
  · have e := (h.modEq_of_point_eq same).mul_left' 3
    have ea : a + 1 = 3 * ν + (a + 1) % 3 := by omega
    have eb : b + 1 = 3 * ν' + (b + 1) % 3 := by omega
    have eb' : b + 1 ≡ 3 * ν + (b + 1) % 3 [MOD 3 * L.length] :=
      (congrArg (· % (3 * L.length)) eb).trans (e.add_right _)
    have step : ∀ m, 3 * ν + (b + 1) % 3 = a + 1 + m → b ≡ a + m [MOD 3 * L.length] := fun m hm =>
      Nat.ModEq.add_right_cancel' 1 (eb'.trans (by rw [hm, Nat.add_right_comm]))
    have step' : ∀ m, 3 * ν + (b + 1) % 3 + m = a + 1 → a ≡ b + m [MOD 3 * L.length] := fun m hm =>
      Nat.ModEq.add_right_cancel' 1 (by
        rw [Nat.add_right_comm b]
        exact hm ▸ (eb'.add_right m).symm)
    rcases (by omega : (b + 1) % 3 = (a + 1) % 3 ∨ (b + 1) % 3 = (a + 1) % 3 + 1 ∨
        (b + 1) % 3 + 1 = (a + 1) % 3 ∨ (b + 1) % 3 = (a + 1) % 3 + 2 ∨
        (b + 1) % 3 + 2 = (a + 1) % 3) with q | q | q | q | q
    exacts [.inl (step 0 (by omega)), .inr (.inl (step 1 (by omega))),
      .inr (.inr (.inl (step' 1 (by omega)))), .inr (.inr (.inr (.inl (step 2 (by omega))))),
      .inr (.inr (.inr (.inr (step' 2 (by omega)))))]
  -- otherwise the two cells lie on one step from either end
  obtain ⟨i₀, hi₀⟩ : ∃ i, coord (point L ν') i ≠ coord (point L ν) i := by
    by_contra hc
    push Not at hc
    exact same (GridPoint.ext hc)
  obtain ⟨n₀, n₁, n₂⟩ := (key i₀).resolve_left hi₀
  have hn₀ : coord (point L μ') i₀ ≠ coord (point L ν') i₀ := by rw [n₁, n₂]; exact n₀.symm
  have others : ∀ i, i ≠ i₀ → coord (point L ν') i = coord (point L ν) i ∧
      coord (point L μ) i = coord (point L ν) i ∧ coord (point L μ') i = coord (point L ν') i := by
    intro i hi
    refine ⟨(key i).resolve_right fun k => hi (oneA i i₀ k.1 n₀), ?_, ?_⟩
    · by_contra k; exact hi (oneA i i₀ k n₀)
    · by_contra k; exact hi (oneB i i₀ k hn₀)
  have e₁ : ν' ≡ μ [MOD L.length] := h.modEq_of_point_eq <| GridPoint.ext fun i => by
    rcases eq_or_ne i i₀ with rfl | hi
    exacts [n₁, by rw [(others i hi).1, (others i hi).2.1]]
  have e₂ : μ' ≡ ν [MOD L.length] := h.modEq_of_point_eq <| GridPoint.ext fun i => by
    rcases eq_or_ne i i₀ with rfl | hi
    exacts [n₂, by rw [(others i hi).2.2, (others i hi).1]]
  rcases hμ with ⟨-, rfl⟩ | ⟨ra, rfl⟩ | ⟨ra, rfl⟩
  · exact absurd rfl n₀
  · rcases hμ' with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨rb, rfl⟩
    · exact absurd rfl hn₀
    · exact absurd ((e₁.symm.add_right 1).trans e₂) (h.not_modEq_add_two ν)
    · refine .inr (.inl ?_)
      rw [show b = 3 * μ' + 2 by omega, show a + 1 = 3 * ν + 2 by omega]
      exact (e₂.mul_left' 3).add_right 2
  · rcases hμ' with ⟨-, rfl⟩ | ⟨rb, rfl⟩ | ⟨-, rfl⟩
    · exact absurd rfl hn₀
    · refine .inr (.inr (.inl ?_))
      rw [show a = 3 * μ + 2 by omega, show b + 1 = 3 * ν' + 2 by omega]
      exact (e₁.symm.mul_left' 3).add_right 2
    · exact absurd ((e₂.add_right 1).symm.trans e₁) (h.not_modEq_add_two μ)


/-- Two steps along the tube do not come back. -/
theorem tubeCell_add_two_ne (a : ℕ) : tubeCell L (a + 2) ≠ tubeCell L a := fun e => by
  have h₁ : ∀ i, direction L ((a + 1) / 3) i = -direction L (a / 3) i := fun i => by
    have := congrArg (coord · i) e
    simp only [tubeCell_succ L (a + 1), tubeCell_succ L a] at this
    linarith
  obtain ⟨q, s, hs, hd⟩ := h.exists_direction (a / 3)
  rcases (by omega : (a + 1) / 3 = a / 3 ∨ (a + 1) / 3 = a / 3 + 1) with r | r
  · have := h₁ q
    rw [r, hd, if_pos rfl] at this
    rw [show s = 0 by omega] at hs
    simp at hs
  · refine h.not_modEq_add_two (a / 3) (h.modEq_of_point_eq (GridPoint.ext fun i => ?_))
    have := h₁ i
    rw [r] at this
    simp only [direction] at this
    linarith

/-- Neighbouring cells of the tube differ by a unit vector. -/
theorem exists_axis (a : ℕ) : ∃ i : Fin 3, ∃ s : ℤ, |s| = 1 ∧
    ∀ l, coord (tubeCell L (a + 1)) l = coord (tubeCell L a) l + if l = i then s else 0 := by
  obtain ⟨i, s, hs, hd⟩ := h.exists_direction (a / 3)
  exact ⟨i, s, hs, fun l => by rw [tubeCell_succ, hd]⟩

/-- Cells of the tube across a square are neighbours in the chain. -/
theorem modEq_of_adjacent {a b : ℕ} {i : Fin 3}
    (hi : |coord (tubeCell L b) i - coord (tubeCell L a) i| = 1)
    (hne : ∀ l, l ≠ i → coord (tubeCell L b) l = coord (tubeCell L a) l) :
    b ≡ a + 1 [MOD 3 * L.length] ∨ a ≡ b + 1 [MOD 3 * L.length] := by
  have two : ∀ {a b : ℕ}, b ≡ a + 2 [MOD 3 * L.length] → ∀ i,
      |coord (tubeCell L b) i - coord (tubeCell L a) i| = 1 →
      (∀ l, l ≠ i → coord (tubeCell L b) l = coord (tubeCell L a) l) → False := by
    intro a b e i hi hne
    rw [tubeCell_congr L e] at hi hne
    obtain ⟨p, s, hs, hp⟩ := h.exists_axis a
    obtain ⟨q, t, ht, hq⟩ := h.exists_axis (a + 1)
    have hs' := (abs_eq zero_le_one).1 hs
    have ht' := (abs_eq zero_le_one).1 ht
    simp only [show a + 2 = a + 1 + 1 from rfl, hq, hp] at hi hne
    have hi' := (abs_eq zero_le_one).1 hi
    by_cases e₁ : p = i <;> by_cases e₂ : q = i
    · subst e₁ e₂
      simp at hi'
      omega
    · have := hne q e₂
      rw [if_pos rfl, if_neg (by rintro rfl; exact e₂ e₁)] at this
      omega
    · have := hne p e₁
      rw [if_pos rfl, if_neg (by rintro rfl; exact e₁ e₂)] at this
      omega
    · rw [if_neg (Ne.symm e₂), if_neg (Ne.symm e₁)] at hi'
      omega
  rcases h.modEq_of_near (a := a) (b := b) fun l => by
    rcases eq_or_ne l i with rfl | hl
    exacts [hi.le, by simp [hne l hl]] with e | e | e | e | e
  · simp [tubeCell_congr L e] at hi
  · exact .inl e
  · exact .inr e
  · exact (two e i hi hne).elim
  · exact (two e i (by rwa [abs_sub_comm]) fun l hl => (hne l hl).symm).elim

/-- The tube keeps one cell away from the sides of the box. -/
theorem mem_boxCells_of_near {a : ℕ} {c : GridPoint}
    (hc : ∀ i, |coord c i - coord (tubeCell L a) i| ≤ 1) : c ∈ boxCells L := by
  refine (mem_boxCells L).2 fun i => ?_
  have h₁ := abs_le.1 (hc i)
  have h₂ := abs_le.1 (abs_coord_le_radius L (k := a / 3) i)
  have h₃ := abs_le.1 (abs_coord_le_radius L (k := a / 3 + 1) i)
  have h₄ := abs_le.1 (h.abs_direction_le (a / 3) i)
  rw [coord_tubeCell] at h₁
  simp only [direction] at h₁ h₄
  rw [abs_le]
  rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with r | r | r <;>
    rw [r] at h₁ <;> push_cast at h₁ <;> omega

/-- Two cells of the tube that differ by one on two axes have a common neighbour in it. -/
theorem exists_between {a b : ℕ} {i j : Fin 3} (hij : i ≠ j)
    (hi : |coord (tubeCell L b) i - coord (tubeCell L a) i| = 1)
    (hj : |coord (tubeCell L b) j - coord (tubeCell L a) j| = 1)
    (hrest : ∀ l, l ≠ i → l ≠ j → coord (tubeCell L b) l = coord (tubeCell L a) l) :
    ofCoord (Function.update (coord (tubeCell L a)) i (coord (tubeCell L b) i)) ∈ tubeCells L ∨
      ofCoord (Function.update (coord (tubeCell L a)) j (coord (tubeCell L b) j)) ∈ tubeCells L := by
  obtain ⟨u, hu⟩ : ∃ u, u = coord (tubeCell L a) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = coord (tubeCell L b) := ⟨_, rfl⟩
  rw [← hu, ← hw] at hi hj ⊢
  simp only [← hu, ← hw] at hrest
  have ne_i : u i ≠ w i := fun e => by simp [e] at hi
  have ne_j : u j ≠ w j := fun e => by simp [e] at hj
  -- a cell one step from each of the two is one of the two corners
  have mid : ∀ m r r', (∀ l, l ≠ r → coord (tubeCell L m) l = u l) →
      (∀ l, l ≠ r' → coord (tubeCell L m) l = w l) →
      ofCoord (Function.update u i (w i)) ∈ tubeCells L ∨
        ofCoord (Function.update u j (w j)) ∈ tubeCells L := by
    intro m r r' hr hr'
    have corner : ∀ p, r = p → r' ≠ p →
        ofCoord (Function.update u p (w p)) ∈ tubeCells L := fun p e e' => by
      refine Eq.subst ?_ (tubeCell_mem L (a := m) h.length_pos)
      refine GridPoint.ext fun l => ?_
      rcases eq_or_ne l p with rfl | hl
      · simpa using hr' l e'.symm
      · simpa [hl] using hr l (e ▸ hl)
    by_cases e₁ : r = i
    · refine .inl (corner i e₁ fun e' => ne_j ?_)
      rw [← hr j (e₁ ▸ hij.symm), hr' j (e' ▸ hij.symm)]
    by_cases e₂ : r = j
    · refine .inr (corner j e₂ fun e' => ne_i ?_)
      rw [← hr i (e₂ ▸ hij), hr' i (e' ▸ hij)]
    refine absurd (?_ : i = j) hij
    by_contra
    by_cases e' : r' = i
    · exact ne_j (by rw [← hr j (Ne.symm e₂), hr' j (e' ▸ hij.symm)])
    · exact ne_i (by rw [← hr i (Ne.symm e₁), hr' i (Ne.symm e')])
  rcases h.modEq_of_near (a := a) (b := b) fun l => by
    rw [← hu, ← hw]
    rcases eq_or_ne l i with rfl | h₁
    · exact hi.le
    rcases eq_or_ne l j with rfl | h₂
    · exact hj.le
    · simp [hrest l h₁ h₂] with e | e | e | e | e
  · exact absurd (by rw [hu, hw, tubeCell_congr L e]) ne_i
  · obtain ⟨r, _, -, hr⟩ := h.exists_axis a
    rw [← tubeCell_congr L e] at hr
    exact mid b r i (fun l hl => by rw [hr, if_neg hl, add_zero, hu]) fun l _ => by rw [hw]
  · obtain ⟨r, _, -, hr⟩ := h.exists_axis b
    rw [← tubeCell_congr L e] at hr
    exact mid a i r (fun l _ => by rw [hu]) fun l hl => by rw [hr, if_neg hl, add_zero, hw]
  · obtain ⟨r, _, -, hr⟩ := h.exists_axis a
    obtain ⟨r', _, -, hr'⟩ := h.exists_axis (a + 1)
    rw [← tubeCell_congr L e] at hr'
    exact mid (a + 1) r r' (fun l hl => by rw [hr, if_neg hl, add_zero, hu])
      fun l hl => by rw [hw, hr', if_neg hl, add_zero]
  · obtain ⟨r, _, -, hr⟩ := h.exists_axis b
    obtain ⟨r', _, -, hr'⟩ := h.exists_axis (b + 1)
    rw [← tubeCell_congr L e] at hr'
    exact mid (b + 1) r' r (fun l hl => by rw [hu, hr', if_neg hl, add_zero])
      fun l hl => by rw [hr, if_neg hl, add_zero, hw]

/-- The cells of the exterior have no pinch. -/
theorem hasNoPinch_exterior : HasNoPinch (exteriorCells L) := by
  intro c hc c' hc' i j hij hi hj hrest
  simp only [exteriorCells, mem_sdiff] at hc hc' ⊢
  have box : ∀ p, ofCoord (Function.update (coord c) p (coord c' p)) ∈ boxCells L := fun p => by
    refine (mem_boxCells L).2 fun l => ?_
    by_cases hl : l = p
    · subst hl; simpa using (mem_boxCells L).1 hc'.1 l
    · simpa [hl] using (mem_boxCells L).1 hc.1 l
  by_contra hno
  simp only [not_or, not_and, not_not] at hno
  obtain ⟨a, -, ea⟩ := mem_image.1 (hno.1 (box i))
  obtain ⟨b, -, eb⟩ := mem_image.1 (hno.2 (box j))
  rcases h.exists_between (a := a) (b := b) hij
    (by simpa [ea, eb, hij, abs_sub_comm] using hi)
    (by simpa [ea, eb, hij.symm] using hj)
    (fun l h₁ h₂ => by simp [ea, eb, h₁, h₂]) with k | k
  · refine hc.2 (Eq.subst ?_ k)
    rw [ea, eb]
    refine GridPoint.ext fun l => ?_
    rcases eq_or_ne l i with rfl | hl <;> simp [*]
  · refine hc'.2 (Eq.subst ?_ k)
    rw [ea, eb]
    refine GridPoint.ext fun l => ?_
    rcases eq_or_ne l j with rfl | hl
    · simp
    · rcases eq_or_ne l i with rfl | hl'
      · simp [hl]
      · simp [hl, hl', hrest l hl' hl]

/-- The exterior is a pseudo-manifold. -/
theorem isPseudoManifold_exterior : (exterior L).IsPseudoManifold :=
  isPseudoManifold_kuhnComplex h.hasNoPinch_exterior

end IsLatticePolygon

end Canon
