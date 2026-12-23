import Canon.Other.Proofs.Lemmas.Knot.DiagramLayout.Lift
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.Arms
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.Basic
import Mathlib.Data.List.GetD

/-!
# The lattice polygon of a valid layout

The list of integer points of a valid layout of a knot code is a lattice polygon, and it subdivides
the polygon over the plane curve at `u = 0`. So it has the type of the polygon at `u = 1`.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.isLatticePolygon_latticePolygon`.
* `Canon.UnorientedDiagram.Layout.IsValid.exists_isEmbedded_latticePolygon`: the type.
-/

noncomputable section

namespace Canon.UnorientedDiagram.Layout

/-- At most one coordinate differs. -/
def IsAxial (a b : ℤ × ℤ × ℤ) : Prop :=
  a.1 = b.1 ∧ a.2.1 = b.2.1 ∨ a.1 = b.1 ∧ a.2.2 = b.2.2 ∨ a.2.1 = b.2.1 ∧ a.2.2 = b.2.2

/-- The entries of a list of blocks. -/
private theorem getD_flatMap_range {α : Type*} (f : ℕ → List α) (d : α) {m k l : ℕ} (hk : k < m)
    (hl : l < (f k).length) :
    ((List.range m).flatMap f).getD (((List.range k).flatMap f).length + l) d =
      (f k).getD l d ∧
    ((List.range k).flatMap f).length + l < ((List.range m).flatMap f).length := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hk) with rfl | hk'
    · rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact ⟨rfl, by omega⟩
    · obtain ⟨h1, h2⟩ := ih hk'
      rw [List.getD_append _ _ _ _ h2, h1]
      exact ⟨rfl, by omega⟩

/-- A position in a list of blocks is a place in one block. -/
private theorem exists_block {α : Type*} (f : ℕ → List α) {m k : ℕ}
    (hk : k < ((List.range m).flatMap f).length) :
    ∃ j < m, ∃ l < (f j).length, k = ((List.range j).flatMap f).length + l := by
  induction m with
  | zero => simp at hk
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append] at hk
    by_cases h : k < ((List.range m).flatMap f).length
    · obtain ⟨j, hj, hl⟩ := ih h
      exact ⟨j, by omega, hl⟩
    · exact ⟨m, m.lt_succ_self, k - ((List.range m).flatMap f).length, by omega, by omega⟩

/-- The entries of a straight run. -/
private theorem getD_latticeSegment (a b : ℤ × ℤ × ℤ) {l : ℕ}
    (hl : l < (latticeSegment a b).length) :
    (latticeSegment a b).getD l 0 = (a.1 + l * (b.1 - a.1).sign,
      a.2.1 + l * (b.2.1 - a.2.1).sign, a.2.2 + l * (b.2.2 - a.2.2).sign) := by
  rw [List.getD_eq_getElem _ _ hl]
  simp [latticeSegment]

/-- The steps of a run along an axis add up to it. -/
private theorem IsAxial.add_length {a b : ℤ × ℤ × ℤ} (h : IsAxial a b) :
    b = (a.1 + (latticeSegment a b).length * (b.1 - a.1).sign,
      a.2.1 + (latticeSegment a b).length * (b.2.1 - a.2.1).sign,
      a.2.2 + (latticeSegment a b).length * (b.2.2 - a.2.2).sign) := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [IsAxial] at h
  simp only [latticeSegment, List.length_map, List.length_range, Prod.mk.injEq]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [sub_self, Int.natAbs_zero, Int.sign_zero, mul_zero, add_zero, zero_add, true_and,
      and_true] <;>
    (rw [mul_comm, Int.sign_mul_natAbs]; ring)

/-- Each step of a run along an axis has length one. -/
private theorem IsAxial.abs_sign {a b : ℤ × ℤ × ℤ} (h : IsAxial a b) (hne : a ≠ b) :
    |(b.1 - a.1).sign| + |(b.2.1 - a.2.1).sign| + |(b.2.2 - a.2.2).sign| = 1 := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [IsAxial] at h
  have key : ∀ x y : ℤ, x ≠ y → |(y - x).sign| = 1 := fun x y hxy => by
    rcases Int.sign_trichotomy (y - x) with e | e | e
    · simp [e]
    · exact absurd (Int.sign_eq_zero_iff_zero.1 e) (by omega)
    · simp [e]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [sub_self, Int.sign_zero, abs_zero, add_zero, zero_add] <;>
    exact key _ _ fun e => hne (by rw [e])

variable {D : UnorientedDiagram} {P : D.Layout}

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- The corners of a passage and the first of the next follow one another along the axes. -/
theorem isAxial_corner (x₀ : Fin D.numCrossings × Fin 4) (k : ℕ) :
    IsAxial (P.corner x₀ k) (P.corner x₀ (k + 1)) := by
  set x := visit x₀ (k / 8)
  have hg := P.crossingSide_le x
  obtain ⟨hd, -, -, h3, h4⟩ := hP.crossing_spec x
  have hd' : (P.direction x).1 = 0 ∨ (P.direction x).2 = 0 := by
    rw [hd]; generalize x.2 - P.first x.1 = j; fin_cases j <;> simp [axisVector]
  obtain ⟨c1, c2, c3, c4⟩ := P.passageCorner_axis x
  have key : ∀ r < 8, IsAxial (P.passageVertex x r) (P.passageVertex x (r + 1)) := fun r hr => by
    simp only [IsAxial, passageVertex, h3]
    rcases (show r < P.crossingSide x ∨ r = P.crossingSide x ∨ r = P.crossingSide x + 1 ∨
      r = P.crossingSide x + 2 ∨ r = P.crossingSide x + 3 ∨ r = P.crossingSide x + 4 ∨
      P.crossingSide x + 4 < r by omega) with e | e | e | e | e | e | e
    · rw [if_pos e.le, if_pos (by omega : r + 1 ≤ P.crossingSide x)]
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      · exact .inr (.inl ⟨c1.symm, rfl⟩)
      · exact .inr (.inr ⟨c2.symm, rfl⟩)
    all_goals try subst e
    · simp only [le_refl, if_true, show ¬P.crossingSide x + 1 ≤ P.crossingSide x by omega, if_false]
      rcases hd' with e | e <;> simp [e]
    · simp
    · simp only [show ¬P.crossingSide x + 2 ≤ P.crossingSide x by omega,
        show ¬P.crossingSide x + 2 + 1 ≤ P.crossingSide x by omega,
        show P.crossingSide x + 2 + 1 = P.crossingSide x + 3 by omega, if_false,
        show P.crossingSide x + 2 ≠ P.crossingSide x + 1 by omega,
        show P.crossingSide x + 3 ≠ P.crossingSide x + 1 by omega,
        show P.crossingSide x + 3 ≠ P.crossingSide x + 2 by omega, if_true]
      rcases hd' with e | e <;> simp [e]
    · simp
    · simp only [show ¬P.crossingSide x + 4 ≤ P.crossingSide x by omega,
        show ¬P.crossingSide x + 4 + 1 ≤ P.crossingSide x by omega,
        show P.crossingSide x + 4 ≠ P.crossingSide x + 1 by omega,
        show P.crossingSide x + 4 ≠ P.crossingSide x + 2 by omega,
        show P.crossingSide x + 4 ≠ P.crossingSide x + 3 by omega,
        show P.crossingSide x + 4 + 1 ≠ P.crossingSide x + 1 by omega,
        show P.crossingSide x + 4 + 1 ≠ P.crossingSide x + 2 by omega,
        show P.crossingSide x + 4 + 1 ≠ P.crossingSide x + 3 by omega,
        show P.crossingSide x + 4 + 1 ≠ P.crossingSide x + 4 by omega, if_false, if_true,
        show P.crossingSide x + 4 + 1 - 4 = P.crossingSide x + 1 by omega, h4]
      rcases hd' with e | e <;> simp [e]
    · simp only [show ¬r ≤ P.crossingSide x by omega, show ¬r + 1 ≤ P.crossingSide x by omega,
        show r ≠ P.crossingSide x + 1 by omega, show r ≠ P.crossingSide x + 2 by omega,
        show r ≠ P.crossingSide x + 3 by omega, show r ≠ P.crossingSide x + 4 by omega,
        show r + 1 ≠ P.crossingSide x + 1 by omega, show r + 1 ≠ P.crossingSide x + 2 by omega,
        show r + 1 ≠ P.crossingSide x + 3 by omega, show r + 1 ≠ P.crossingSide x + 4 by omega,
        if_false]
      rcases (show r = 5 ∨ r = 6 ∨ r = 7 by omega) with rfl | rfl | rfl
      · exact .inr (.inr ⟨c2.symm, trivial⟩)
      · exact .inr (.inl ⟨c3.symm, trivial⟩)
      · exact .inr (.inr ⟨c4.symm, trivial⟩)
  have e : P.corner x₀ k = P.passageVertex x (k % 8) := rfl
  rw [e, corner]
  rcases (show k % 8 < 7 ∨ k % 8 = 7 by omega) with h | h
  · rw [show (k + 1) / 8 = k / 8 by omega, show (k + 1) % 8 = k % 8 + 1 by omega]
    exact key _ (Nat.mod_lt _ (by norm_num))
  · rw [show (k + 1) / 8 = k / 8 + 1 by omega, show (k + 1) % 8 = 0 by omega, h, visit_succ]
    have := key 7 (by norm_num)
    rwa [show P.passageVertex (D.edge (D.opposite x)) 0 = P.passageVertex x 8 by
      simp [passageVertex, passageCorner, hP.top_edge,
        show ¬8 ≤ P.crossingSide x by omega, show 8 ≠ P.crossingSide x + 1 by omega,
        show 8 ≠ P.crossingSide x + 2 by omega, show 8 ≠ P.crossingSide x + 3 by omega,
        show 8 ≠ P.crossingSide x + 4 by omega]]

omit hP in
/-- The points of the list in a knot code with crossings. -/
private theorem latticePolygon_eq (hn : 0 < D.numCrossings) :
    P.latticePolygon = (List.range (16 * D.numCrossings)).flatMap fun k =>
      latticeSegment (P.corner (⟨0, hn⟩, 0) k) (P.corner (⟨0, hn⟩, 0) (k + 1)) :=
  dif_pos hn

/-- The points of the polygon as a lattice polygon, and its edges as runs of equal steps. -/
theorem latticePolygon_spec (hk : D.IsKnotDiagram) (hn : 0 < D.numCrossings) :
    let p := fun k => GridExterior.latticePoint
      (GridPoint.coord (LatticePolygon.point P.latticePolygon k))
    ∃ σ : ℕ → ℕ, σ 0 = 0 ∧ σ (16 * D.numCrossings) = P.latticePolygon.length ∧
      (∀ j < 16 * D.numCrossings, σ j < σ (j + 1)) ∧
      (∀ j < 16 * D.numCrossings, ∀ l ≤ σ (j + 1) - σ j, p (σ j + l) =
        P.liftVertex (⟨0, hn⟩, 0) 0 j + ((l : ℝ) / (σ (j + 1) - σ j : ℕ)) •
          (P.liftVertex (⟨0, hn⟩, 0) 0 (j + 1) - P.liftVertex (⟨0, hn⟩, 0) 0 j)) ∧
      ∀ k < P.latticePolygon.length,
        let v := fun k => P.latticePolygon.getD (k % P.latticePolygon.length) 0
        |(v (k + 1)).1 - (v k).1| + |(v (k + 1)).2.1 - (v k).2.1| +
          |(v (k + 1)).2.2 - (v k).2.2| = 1 := by
  intro p
  set x₀ : Fin D.numCrossings × Fin 4 := (⟨0, hn⟩, 0)
  set c := P.corner x₀ with hcdef
  set f := fun k => latticeSegment (c k) (c (k + 1))
  set m := 16 * D.numCrossings with hm
  have hL : P.latticePolygon = (List.range m).flatMap f := latticePolygon_eq hn
  set σ := fun k => ((List.range k).flatMap f).length
  have hstep : ∀ j, σ (j + 1) = σ j + (f j).length := fun j => by
    simp [σ, List.range_succ]
  have hax : ∀ j, IsAxial (c j) (c (j + 1)) := hP.isAxial_corner x₀
  have hemb := hP.isEmbedded_liftVertex (x₀ := x₀) (u := 0) hk (by simp)
  have hne : ∀ j < m, c j ≠ c (j + 1) := fun j hj e => by
    obtain ⟨-, h⟩ := hemb.injective j hj j hj 0 (by simp) (1 / 2) (by norm_num) (by
      rw [hP.liftVertex_zero j, hP.liftVertex_zero (j + 1), ← hcdef, e]; simp)
    norm_num at h
  have hpos : ∀ j < m, 0 < (f j).length := fun j hj => by
    refine Nat.pos_of_ne_zero fun h => hne j hj ?_
    have := (hax j).add_length
    rw [show (latticeSegment (c j) (c (j + 1))).length = 0 from h] at this
    simpa using this.symm
  have hm0 : 0 < m := by omega
  have hlt : ∀ j < m, ∀ l < (f j).length, σ j + l < σ m := fun j hj l hl =>
    (getD_flatMap_range f 0 hj hl).2
  set N := P.latticePolygon.length with hN
  have hNm : σ m = N := by rw [hN, hL]
  set v := fun k => P.latticePolygon.getD (k % N) 0 with hv
  have hin : ∀ j < m, ∀ l < (f j).length, v (σ j + l) =
      ((c j).1 + l * ((c (j + 1)).1 - (c j).1).sign,
        (c j).2.1 + l * ((c (j + 1)).2.1 - (c j).2.1).sign,
        (c j).2.2 + l * ((c (j + 1)).2.2 - (c j).2.2).sign) := fun j hj l hl => by
    rw [hv]
    dsimp only
    rw [Nat.mod_eq_of_lt (hNm ▸ hlt j hj l hl), hL]
    exact (getD_flatMap_range f 0 hj hl).1.trans (getD_latticeSegment _ _ hl)
  have hclosed : c m = c 0 := by
    simp only [hcdef, corner, show m / 8 = 2 * D.numCrossings by omega, show m % 8 = 0 by omega,
      hk.visit_two_mul, Nat.zero_div, Nat.zero_mod]
    rfl
  have hat : ∀ j ≤ m, v (σ j) = c j := fun j hj => by
    rcases eq_or_lt_of_le hj with rfl | hj
    · have h0 := hin 0 hm0 0 (hpos 0 hm0)
      rw [hclosed]
      simp only [hv, hNm, Nat.mod_self]
      simpa [hv, σ] using h0
    · simpa using hin j hj 0 (hpos j hj)
  have hrun : ∀ j < m, ∀ l ≤ (f j).length, v (σ j + l) =
      ((c j).1 + l * ((c (j + 1)).1 - (c j).1).sign,
        (c j).2.1 + l * ((c (j + 1)).2.1 - (c j).2.1).sign,
        (c j).2.2 + l * ((c (j + 1)).2.2 - (c j).2.2).sign) := fun j hj l hl => by
    rcases eq_or_lt_of_le hl with rfl | hl
    · rw [← hstep, hat (j + 1) hj]
      exact (hax j).add_length
    · exact hin j hj l hl
  refine ⟨σ, rfl, hNm, fun j hj => ?_, fun j hj l hl => ?_, fun k hk' => ?_⟩
  · have := hpos j hj
    rw [hstep]; omega
  · rw [hstep, Nat.add_sub_cancel_left] at hl ⊢
    have hpos' : ((f j).length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hpos j hj).ne'
    rw [hP.liftVertex_zero, hP.liftVertex_zero]
    obtain ⟨e1, e2, e3⟩ : _ ∧ _ ∧ _ :=
      ⟨congrArg (·.1) (hax j).add_length, congrArg (·.2.1) (hax j).add_length,
        congrArg (·.2.2) (hax j).add_length⟩
    have key : ∀ a b : ℤ, b = a + (f j).length * (b - a).sign →
        (b : ℝ) - a = (f j).length * ((b - a).sign : ℝ) := fun a b e => by
      have := congrArg (Int.cast (R := ℝ)) e
      push_cast at this
      linarith
    have hv' : v (σ j + l) = P.latticePolygon.getD ((σ j + l) % N) 0 := rfl
    ext i
    simp only [p, GridExterior.latticePoint, GridPoint.coord, LatticePolygon.point, ← hN, ← hv',
      hrun j hj l hl, ← hcdef]
    fin_cases i <;> simp [spacePoint, toPlane]
    · rw [key _ _ e1]; field_simp
    · rw [key _ _ e2]; field_simp
    · rw [key _ _ e3]; field_simp
  · obtain ⟨j, hj, l, hl, rfl⟩ := exists_block f (by rwa [← hL])
    have e1 := hrun j hj l hl.le
    have e2 := hrun j hj (l + 1) hl
    show |(v (σ j + l + 1)).1 - (v (σ j + l)).1| + |(v (σ j + l + 1)).2.1 - (v (σ j + l)).2.1| +
      |(v (σ j + l + 1)).2.2 - (v (σ j + l)).2.2| = 1
    rw [Nat.add_assoc, e2, e1]
    have := (hax j).abs_sign (hne j hj)
    simpa [add_mul] using this

/-- **The type of the lattice polygon** is that of the polygon at `u = 1` over the plane curve. -/
theorem exists_isEmbedded_latticePolygon (hk : D.IsKnotDiagram) (hn : 0 < D.numCrossings) :
    ∃ hp : Polygon.IsEmbedded P.latticePolygon.length fun k =>
        GridExterior.latticePoint (GridPoint.coord (LatticePolygon.point P.latticePolygon k)),
      Polygon.type _ hp = Polygon.type (P.liftVertex (⟨0, hn⟩, 0) 1)
        (hP.isEmbedded_liftVertex hk (u := 1) (by simp)) := by
  obtain ⟨σ, h0, hN, hσ, hp, -⟩ := hP.latticePolygon_spec hk hn
  have h := hP.isEmbedded_liftVertex (x₀ := (⟨0, hn⟩, 0)) (u := 0) hk (by simp)
  obtain ⟨hp', ht⟩ := h.subdivide (p := fun k => GridExterior.latticePoint
    (GridPoint.coord (LatticePolygon.point P.latticePolygon k))) h0 hσ hp
  rw [← hN]
  refine ⟨hp', ht.trans (Polygon.type_eq_of_motion h _ fun u hu => ?_)⟩
  rw [← funext (liftVertex_eq (P := P) (x₀ := (⟨0, hn⟩, 0)) (u := u))]
  exact hP.isEmbedded_liftVertex hk hu

/-- **The points of a valid layout of a knot code form a lattice polygon.** -/
theorem isLatticePolygon_latticePolygon (hk : D.IsKnotDiagram) (hn : 0 < D.numCrossings) :
    IsLatticePolygon P.latticePolygon := by
  obtain ⟨σ, h0, hN, hσ, -, hstep⟩ := hP.latticePolygon_spec hk hn
  obtain ⟨hp, -⟩ := hP.exists_isEmbedded_latticePolygon hk hn
  refine ⟨List.nodup_iff_injective_getElem.2 fun ⟨i, hi⟩ ⟨j, hj⟩ e => ?_, ?_, fun k hk' => ?_⟩
  · obtain ⟨h, -⟩ := hp.injective i hi j hj 0 (by simp) 0 (by simp) (by
      simp only [zero_smul, add_zero, LatticePolygon.point, Nat.mod_eq_of_lt hi,
        Nat.mod_eq_of_lt hj, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      simp_all)
    exact Fin.ext h
  · have : ∀ j ≤ 16 * D.numCrossings, j ≤ σ j := fun j hj => by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih => have := ih (by omega); have := hσ j (by omega); omega
    have := this _ le_rfl
    omega
  · have := hstep k hk'
    simpa only [Nat.mod_eq_of_lt hk'] using this

end IsValid

end Canon.UnorientedDiagram.Layout
