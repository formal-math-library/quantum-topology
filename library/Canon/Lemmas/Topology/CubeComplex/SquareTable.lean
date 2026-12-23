import Canon.Topology.CubeComplex
import Canon.Lemmas.Topology.CubeComplex.Edge
import Mathlib.Tactic.FinCases

/-!
# Cube complexes of dimension two from tables

A table lists the vertices, edges and squares, the end points of the edges and the edge, with its
direction, at each side of each square. It is realised as the quotient of the disjoint union of
the cubes, two points being identified when they have the same position in an open cube.
-/

noncomputable section

/-- A table for a cube complex with cubes of dimension at most two. The side of a square on
which coordinate `i` has the end value named by `b` is `side q i b`: an edge, and whether it is
run through against its parameter as the other coordinate grows. -/
structure SquareTable where
  /-- The vertices. -/
  V : Type
  /-- The edges. -/
  E : Type
  /-- The squares. -/
  Q : Type
  /-- The end points of an edge. -/
  vert : E → Bool → V
  /-- The sides of a square. -/
  side : Q → Fin 2 → Bool → E × Bool
  /-- The two sides at a corner give one vertex there. -/
  compat : ∀ q b b', vert (side q 0 b).1 (xor (side q 0 b).2 b') =
    vert (side q 1 b').1 (xor (side q 1 b').2 b)

namespace SquareTable

open CubeComplex
open scoped Classical

variable (D : SquareTable)

/-- The cubes of the table in each dimension. -/
abbrev Cell : ℕ → Type
  | 0 => D.V
  | 1 => D.E
  | 2 => D.Q
  | _ => Empty

/-- The positions: a vertex, a point of an edge, or a point of a square. -/
abbrev Position : Type := D.V ⊕ (D.E × unitInterval) ⊕ (D.Q × unitInterval × unitInterval)

/-- The position of a point of an edge. -/
def edgePosition (e : D.E) (t : unitInterval) : D.Position :=
  if t = 0 then .inl (D.vert e false) else if t = 1 then .inl (D.vert e true) else .inr (.inl (e, t))

/-- The position of a point of a side. -/
def sidePosition (s : D.E × Bool) (t : unitInterval) : D.Position :=
  D.edgePosition s.1 (if s.2 then unitInterval.symm t else t)

/-- The position of a point of a cube of the table. -/
def position : (n : ℕ) → D.Cell n → Cube n → D.Position
  | 0, v, _ => .inl v
  | 1, e, x => D.edgePosition e (x 0)
  | 2, q, x =>
    if x 0 = 0 then D.sidePosition (D.side q 0 false) (x 1)
    else if x 0 = 1 then D.sidePosition (D.side q 0 true) (x 1)
    else if x 1 = 0 then D.sidePosition (D.side q 1 false) (x 0)
    else if x 1 = 1 then D.sidePosition (D.side q 1 true) (x 0)
    else .inr (.inr (q, x 0, x 1))
  | (_ + 3), e, _ => Empty.elim e

/-- The disjoint union of the cubes. -/
abbrev Total : Type := Σ p : (Σ n, D.Cell n), Cube p.1

/-- Having the same position. -/
def setoid : Setoid D.Total :=
  Setoid.ker fun p => D.position p.1.1 p.1.2 p.2

/-- The realisation of the table. -/
def Space : Type := Quotient D.setoid

instance : TopologicalSpace D.Space :=
  inferInstanceAs (TopologicalSpace (Quotient D.setoid))

/-- The characteristic map of a cube of the table. -/
def cubeMap {n : ℕ} (e : D.Cell n) : C(Cube n, D.Space) :=
  ⟨fun x => Quotient.mk D.setoid ⟨⟨n, e⟩, x⟩,
    continuous_quot_mk.comp (continuous_sigmaMk (σ := fun p : Σ n, D.Cell n => Cube p.1)
      (i := ⟨n, e⟩))⟩

/-- Two points have one image exactly when they have one position. -/
theorem cubeMap_eq_iff {n m : ℕ} (e : D.Cell n) (f : D.Cell m) (x : Cube n) (y : Cube m) :
    D.cubeMap e x = D.cubeMap f y ↔ D.position n e x = D.position m f y :=
  Quotient.eq (r := D.setoid)

/-- An interior value is neither `0` nor `1`. -/
theorem ne_ends {n : ℕ} {x : Cube n} (h : IsInterior x) (i : Fin n) : x i ≠ 0 ∧ x i ≠ 1 :=
  ⟨fun h0 => by simpa [h0] using (h i).1, fun h1 => by simpa [h1] using (h i).2⟩

/-- The end values of an edge have the end points as positions. -/
theorem edgePosition_endPoint (e : D.E) (b : Bool) :
    D.edgePosition e (endPoint b) = .inl (D.vert e b) := by
  cases b <;> simp [edgePosition, endPoint]

/-- The end values of a side have the corners as positions. -/
theorem sidePosition_endPoint (s : D.E × Bool) (b : Bool) :
    D.sidePosition s (endPoint b) = .inl (D.vert s.1 (xor s.2 b)) := by
  obtain ⟨e, r⟩ := s
  rw [sidePosition]
  cases r <;> cases b <;> simp [edgePosition, endPoint]

/-- On the side with second coordinate an end value a square has the position of that side. -/
theorem position_snd (q : D.Q) (t : unitInterval) (b : Bool) :
    D.position 2 q ![t, endPoint b] = D.sidePosition (D.side q 1 b) t := by
  have h0 : D.sidePosition (D.side q 0 false) (endPoint b) =
      D.sidePosition (D.side q 1 b) (endPoint false) := by
    simp only [sidePosition_endPoint, D.compat]
  have h1 : D.sidePosition (D.side q 0 true) (endPoint b) =
      D.sidePosition (D.side q 1 b) (endPoint true) := by
    simp only [sidePosition_endPoint, D.compat]
  by_cases ht0 : t = 0
  · subst ht0
    simpa [position, endPoint] using h0
  by_cases ht1 : t = 1
  · subst ht1
    simpa [position, endPoint] using h1
  cases b <;> simp [position, endPoint, ht0, ht1]

/-- On the side with first coordinate an end value a square has the position of that side. -/
theorem position_fst (q : D.Q) (t : unitInterval) (b : Bool) :
    D.position 2 q ![endPoint b, t] = D.sidePosition (D.side q 0 b) t := by
  cases b <;> simp [position, endPoint]

/-- Every point has the position of an interior point. -/
theorem exists_interior_position : ∀ (n : ℕ) (e : D.Cell n) (x : Cube n),
    ∃ (m : ℕ) (f : D.Cell m) (y : Cube m),
      IsInterior y ∧ D.position m f y = D.position n e x := by
  have hint : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → 0 < (t : ℝ) ∧ (t : ℝ) < 1 := fun t h0 h1 =>
    ⟨unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩
  have hedge : ∀ (e : D.E) (t : unitInterval),
      ∃ (m : ℕ) (f : D.Cell m) (y : Cube m),
        IsInterior y ∧ D.position m f y = D.edgePosition e t := by
    intro e t
    by_cases h0 : t = 0
    · exact ⟨0, D.vert e false, 0, fun i => i.elim0, by simp [position, edgePosition, h0]⟩
    by_cases h1 : t = 1
    · exact ⟨0, D.vert e true, 0, fun i => i.elim0, by simp [position, edgePosition, h1]⟩
    exact ⟨1, e, fun _ => t, fun _ => hint t h0 h1, rfl⟩
  intro n e x
  match n, e, x with
  | 0, v, x => exact ⟨0, v, x, fun i => i.elim0, rfl⟩
  | 1, e, x => exact hedge e (x 0)
  | 2, q, x =>
    by_cases h00 : x 0 = 0
    · simpa [position, h00, sidePosition] using hedge _ _
    by_cases h01 : x 0 = 1
    · simpa [position, h01, sidePosition] using hedge _ _
    by_cases h10 : x 1 = 0
    · simpa [position, h00, h01, h10, sidePosition] using hedge _ _
    by_cases h11 : x 1 = 1
    · simpa [position, h00, h01, h11, sidePosition] using hedge _ _
    exact ⟨2, q, x, Fin.forall_fin_two.2 ⟨hint _ h00 h01, hint _ h10 h11⟩, rfl⟩
  | (_ + 3), e, _ => exact e.elim

/-- Interior points of cubes have different positions. -/
theorem eq_of_position_eq : ∀ (n m : ℕ) (e : D.Cell n) (f : D.Cell m) (x : Cube n) (y : Cube m),
    IsInterior x → IsInterior y → D.position n e x = D.position m f y →
      (⟨n, e, x⟩ : Σ k, D.Cell k × Cube k) = ⟨m, f, y⟩ := by
  intro n m e f x y hx hy h
  match n, m with
  | 0, 0 =>
    obtain rfl : e = f := by simpa [position] using h
    rw [Subsingleton.elim x y]
  | 1, 1 =>
    simp [position, edgePosition, (ne_ends hx 0).1, (ne_ends hx 0).2, (ne_ends hy 0).1,
      (ne_ends hy 0).2] at h
    obtain ⟨rfl, h⟩ := h
    rw [show x = y from funext fun i => by rw [Subsingleton.elim i 0]; exact h]
  | 2, 2 =>
    simp [position, (ne_ends hx 0).1, (ne_ends hx 0).2, (ne_ends hx 1).1, (ne_ends hx 1).2,
      (ne_ends hy 0).1, (ne_ends hy 0).2, (ne_ends hy 1).1, (ne_ends hy 1).2] at h
    obtain ⟨rfl, h0, h1⟩ := h
    rw [show x = y from funext (Fin.forall_fin_two.2 ⟨h0, h1⟩)]
  | 0, 1 => simp [position, edgePosition, (ne_ends hy 0).1, (ne_ends hy 0).2] at h
  | 1, 0 => simp [position, edgePosition, (ne_ends hx 0).1, (ne_ends hx 0).2] at h
  | 0, 2 =>
    simp [position, (ne_ends hy 0).1, (ne_ends hy 0).2, (ne_ends hy 1).1, (ne_ends hy 1).2] at h
  | 2, 0 =>
    simp [position, (ne_ends hx 0).1, (ne_ends hx 0).2, (ne_ends hx 1).1, (ne_ends hx 1).2] at h
  | 1, 2 =>
    simp [position, edgePosition, (ne_ends hx 0).1, (ne_ends hx 0).2, (ne_ends hy 0).1,
      (ne_ends hy 0).2, (ne_ends hy 1).1, (ne_ends hy 1).2] at h
  | 2, 1 =>
    simp [position, edgePosition, (ne_ends hx 0).1, (ne_ends hx 0).2, (ne_ends hx 1).1,
      (ne_ends hx 1).2, (ne_ends hy 0).1, (ne_ends hy 0).2] at h
  | (_ + 3), _ => exact (e : Empty).elim
  | _, (_ + 3) => exact (f : Empty).elim

/-- The cube complex of a table. -/
def complex : CubeComplex D.Space where
  cell := D.Cell
  map := fun e => D.cubeMap e
  exists_face {n} e i b := by
    match n, e with
    | 0, e =>
      refine ⟨D.vert e b, ⟨1, fun i => i.elim0⟩, fun x => (D.cubeMap_eq_iff _ _ _ _).2 ?_⟩
      fin_cases i
      simp [position, faceInclusion, edgePosition_endPoint]
    | 1, e =>
      refine ⟨(D.side e i b).1, ⟨1, fun _ => (D.side e i b).2⟩,
        fun x => (D.cubeMap_eq_iff _ _ _ _).2 ?_⟩
      fin_cases i
      · have hx : faceInclusion (n := 1) 0 b x = ![endPoint b, x 0] :=
          funext (Fin.forall_fin_two.2 ⟨by simp [faceInclusion], by simp [faceInclusion]⟩)
        erw [hx, D.position_fst]
        rfl
      · have hx : faceInclusion (n := 1) 1 b x = ![x 0, endPoint b] :=
          funext (Fin.forall_fin_two.2
            ⟨by simp [faceInclusion, Fin.insertNth_apply_below], by simp [faceInclusion]⟩)
        erw [hx, D.position_snd]
        rfl
    | (_ + 2), e => exact (e : Empty).elim
  existsUnique_interior z := by
    induction z using Quotient.inductionOn with
    | h p =>
      obtain ⟨⟨n, e⟩, x⟩ := p
      obtain ⟨m, f, y, hy, h⟩ := D.exists_interior_position n e x
      refine ⟨⟨m, f, y⟩, ⟨hy, (D.cubeMap_eq_iff f e y x).2 h⟩, ?_⟩
      rintro ⟨k, g, w⟩ ⟨hw, hwz⟩
      exact D.eq_of_position_eq _ _ _ _ _ _ hw hy
        (((D.cubeMap_eq_iff g e w x).1 hwz).trans h.symm)
  isClosed_of_preimage s h := by
    refine (isQuotientMap_quot_mk (r := D.setoid.r)).isClosed_preimage.1 (isClosed_sigma_iff.2 ?_)
    rintro ⟨n, e⟩
    exact h n e
  finiteDimensional := ⟨2, fun n hn => ⟨fun e => by
    match n, hn, e with
    | (_ + 3), _, e => exact (e : Empty).elim⟩⟩

/-- The end at the side in direction `i` of a square at the corner `c`. -/
def squareEnd (q : D.Q) (c : Fin 2 → Bool) (i : Fin 2) : D.E × Bool :=
  ((D.side q (1 - i) (c (1 - i))).1, xor (D.side q (1 - i) (c (1 - i))).2 (c i))

/-- The ends at the sides of an edge, as a cube of dimension one. -/
theorem isEdgeAt_edge (e : D.E) (c : Fin 1 → Bool) (i : Fin 1) (a : D.E × Bool) :
    D.complex.IsEdgeAt (n := 1) e c i a ↔ a = (e, c 0) := by
  have h : D.complex.IsEdgeAt (n := 1) e c i (e, c 0) := by
    intro t
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine (D.cubeMap_eq_iff (n := 1) (m := 1) e e _ _).2 ?_
    simp [position]
  exact ⟨fun ha => IsEdgeAt.unique _ ha h, fun ha => ha ▸ h⟩

/-- The ends at the sides of a square are those that the table gives. -/
theorem isEdgeAt_square (q : D.Q) (c : Fin 2 → Bool) (i : Fin 2) (a : D.E × Bool) :
    D.complex.IsEdgeAt (n := 2) q c i a ↔ a = D.squareEnd q c i := by
  have h : D.complex.IsEdgeAt (n := 2) q c i (D.squareEnd q c i) := by
    intro t
    refine (D.cubeMap_eq_iff (n := 2) (m := 1) q _ _ _).2 ?_
    set s := if c i then unitInterval.symm t else t with hs
    have hflip : ∀ p : D.E × Bool,
        D.sidePosition p s =
          D.edgePosition p.1 (if xor p.2 (c i) then unitInterval.symm t else t) := by
      rintro ⟨e, r⟩
      cases r <;> cases hc : c i <;> simp [sidePosition, hs, hc]
    fin_cases i
    · have hx : Function.update (corner c) 0 s = ![s, endPoint (c 1)] :=
        funext (Fin.forall_fin_two.2 ⟨by simp, by simp [corner]⟩)
      erw [hx, D.position_snd, hflip]
      rfl
    · have hx : Function.update (corner c) 1 s = ![endPoint (c 0), s] :=
        funext (Fin.forall_fin_two.2 ⟨by simp [corner], by simp⟩)
      erw [hx, D.position_fst, hflip]
      rfl
  exact ⟨fun ha => IsEdgeAt.unique _ ha h, fun ha => ha ▸ h⟩

end SquareTable

end
