/-
The matching of the simplices of the subdivided truncated triangulation.
-/
import Canon.Lemmas.SpineCalculus.OneLoop.Truncated.Classes
import Canon.Lemmas.SpineCalculus.OneLoop.Truncated.Toggle

/-!
# The matching of the simplices

The toggle pairs the simplices except those over the nine chains left over.  Of these, one at each
tetrahedron, face and edge is kept, and the rest are paired around faces and edges.  A simplex
that occurs in the boundary of the upper one of another pair has a higher rank.

## Main definitions

* `SpineCalculus.OneLoop.Truncated.matchingEquiv`: the simplices as kept, lower and upper ones.

## Main results

* `SpineCalculus.OneLoop.Truncated.pairRank_lt`: the matching has a rank.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.OneLoop.Truncated

/-- The chain of the middle of a tetrahedron. -/
def shapeTet : Shape 0 := Shape.ofCode [{3}] (by decide +kernel) rfl

/-- The chain of the middle of a face. -/
def shapeFace : Shape 0 := Shape.ofCode [{2}] (by decide +kernel) rfl

/-- The chain of the middle of an edge. -/
def shapeEdge : Shape 0 := Shape.ofCode [{1}] (by decide +kernel) rfl

/-- The chain from a tetrahedron to one of its faces. -/
def shapeSide : Shape 1 := Shape.ofCode [{2, 3}, {2}] (by decide +kernel) rfl

/-- The chain from a face to one of its edges. -/
def shapeCrossing : Shape 1 := Shape.ofCode [{1, 2}, {1}] (by decide +kernel) rfl

/-- The chain from a tetrahedron to one of its edges. -/
def shapeCorner : Shape 1 := Shape.ofCode [{1, 3}, {1}] (by decide +kernel) rfl

/-- The chain from the middle of a flag to its edge. -/
def shapeMiddle : Shape 1 := Shape.ofCode [{1, 2, 3}, {1}] (by decide +kernel) rfl

/-- The chain through the face to the edge. -/
def shapeByFace : Shape 2 := Shape.ofCode [{1, 2, 3}, {1, 2}, {1}] (by decide +kernel) rfl

/-- The chain through the tetrahedron to the edge. -/
def shapeByTet : Shape 2 := Shape.ofCode [{1, 2, 3}, {1, 3}, {1}] (by decide +kernel) rfl

/-- The lists of the shapes left over. -/
theorem codes :
    shapeTet.code = [{3}] ∧ shapeFace.code = [{2}] ∧ shapeEdge.code = [{1}] ∧
      shapeSide.code = [{2, 3}, {2}] ∧ shapeCrossing.code = [{1, 2}, {1}] ∧
      shapeCorner.code = [{1, 3}, {1}] ∧ shapeMiddle.code = [{1, 2, 3}, {1}] ∧
      shapeByFace.code = [{1, 2, 3}, {1, 2}, {1}] ∧
      shapeByTet.code = [{1, 2, 3}, {1, 3}, {1}] := by
  simp [shapeTet, shapeFace, shapeEdge, shapeSide, shapeCrossing, shapeCorner, shapeMiddle,
    shapeByFace, shapeByTet]

/-- The shapes left over, by dimension. -/
theorem shape_eq_of_mem_leftOver {n : ℕ} {c : Shape n} (h : c.code ∈ leftOver) :
    (n = 0 ∧ c.code ∈ [[({3} : Finset (Fin 4))], [{2}], [{1}]]) ∨
      (n = 1 ∧ c.code ∈ [[({2, 3} : Finset (Fin 4)), {2}], [{1, 2}, {1}], [{1, 3}, {1}],
        [{1, 2, 3}, {1}]]) ∨
      (n = 2 ∧ c.code ∈ [[({1, 2, 3} : Finset (Fin 4)), {1, 2}, {1}],
        [{1, 2, 3}, {1, 3}, {1}]]) := by
  have hl := c.length_code
  have key : ∀ l ∈ leftOver, (l.length = 1 ∧ l ∈ [[({3} : Finset (Fin 4))], [{2}], [{1}]]) ∨
      (l.length = 2 ∧ l ∈ [[({2, 3} : Finset (Fin 4)), {2}], [{1, 2}, {1}], [{1, 3}, {1}],
        [{1, 2, 3}, {1}]]) ∨
      (l.length = 3 ∧ l ∈ [[({1, 2, 3} : Finset (Fin 4)), {1, 2}, {1}],
        [{1, 2, 3}, {1, 3}, {1}]]) := by decide +kernel
  rcases key _ h with ⟨e, m⟩ | ⟨e, m⟩ | ⟨e, m⟩
  · exact Or.inl ⟨by omega, m⟩
  · exact Or.inr (Or.inl ⟨by omega, m⟩)
  · exact Or.inr (Or.inr ⟨by omega, m⟩)

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- A simplex without one of its vertices. -/
def Cell.face {n : ℕ} (a : Cell T (n + 1)) (i : Fin (n + 2)) : Cell T n :=
  ⟨a.1.select i.succAbove (Fin.strictMono_succAbove i),
    restrict (a.1.subset_top (i.succAbove 0)) a.2⟩

/-- The face of a simplex at a flag. -/
theorem face_cellAt {n : ℕ} (c : Shape (n + 1)) (x : Flag T) (i : Fin (n + 2)) :
    (cellAt c x).face i = cellAt (c.select i.succAbove (Fin.strictMono_succAbove i)) x :=
  rfl

/-- The list of a face. -/
theorem code_face {n : ℕ} (a : Cell T (n + 1)) (i : Fin (n + 2)) :
    (a.face i).1.code = a.1.code.eraseIdx i :=
  Shape.code_select_succAbove _ _

/-- The vertices of a face. -/
theorem support_face {n : ℕ} (a : Cell T (n + 1)) (i : Fin (n + 2)) :
    (a.face i).support = a.support.erase (number T (a.vertex i)) := by
  obtain ⟨c, q⟩ := a
  obtain ⟨x, rfl⟩ := cls_surjective _ q
  change ((cellAt c x).face i).support = (cellAt c x).support.erase _
  have hmono := strictMono_number_vertex (cellAt c x)
  ext v
  simp only [Cell.support, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and,
    face_cellAt]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨hmono.injective.ne (Fin.succAbove_ne i j), i.succAbove j, rfl⟩
  · rintro ⟨hv, j, rfl⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (x := j) (y := i) fun e =>
      hv (congrArg (fun k => number T ((cellAt c x).vertex k)) e)
    exact ⟨j, rfl⟩

/-- Simplices of one shape at two flags. -/
theorem cellAt_eq_cellAt_iff {n : ℕ} {c : Shape n} {x y : Flag T} :
    cellAt c x = cellAt c y ↔ cls (c.1 0).1 x = cls (c.1 0).1 y := by
  simp [cellAt]

/-- Equal simplices of one shape are over equal chains of their top set. -/
theorem cls_of_cellAt_eq {n : ℕ} {c : Shape n} {D : Finset (Fin 4)} {x y : Flag T}
    (hD : (c.1 0).1 = D) (he : cellAt c x = cellAt c y) : cls D x = cls D y := by
  subst hD
  exact cellAt_eq_cellAt_iff.1 he

/-- Simplices of two shapes differ. -/
theorem cellAt_ne {n : ℕ} {c c' : Shape n} (hne : c.code ≠ c'.code) (x y : Flag T) :
    cellAt c x ≠ cellAt c' y :=
  fun e => hne (congrArg (fun a : Cell T n => a.1.code) e)

variable (T) (h : T.IsOrientedIdeal)

/-- The flag at a side. -/
def faceFlag (z : T.Face × Bool) : Flag T :=
  ((T.side z).1, swap 3 (T.side z).2)

/-- The upper simplices of the pairs made by the toggle. -/
abbrev Inner (n : ℕ) : Type := {a : Cell T n // IsUpper a.1.code}

/-- The pairs left over, by the dimension of their upper simplices. -/
def Outer : ℕ → Type
  | 1 => T.Face ⊕ T.Edge
  | 2 => T.Wedge ⊕ (LeftWedge T ⊕
      {s : LeftWedge T // s.1 ≠ baseWedge (edgeOfFlag (flagOf s.1))})
  | _ => Empty

/-- The pairs, by the dimension of their upper simplices. -/
abbrev Pair (n : ℕ) : Type := Inner T n ⊕ Outer T n

/-- The simplices that are kept: at the tetrahedra, faces and edges. -/
def Kept : ℕ → Type
  | 0 => T.Tet
  | 1 => T.Face
  | 2 => T.Edge
  | _ => Empty

instance : ∀ n, Finite (Outer T n)
  | 0 => inferInstanceAs (Finite Empty)
  | 1 => inferInstanceAs (Finite (T.Face ⊕ T.Edge))
  | 2 => inferInstanceAs (Finite (T.Wedge ⊕ (LeftWedge T ⊕
      {s : LeftWedge T // s.1 ≠ baseWedge (edgeOfFlag (flagOf s.1))})))
  | _ + 3 => inferInstanceAs (Finite Empty)

instance : ∀ n, Finite (Kept T n)
  | 0 => inferInstanceAs (Finite T.Tet)
  | 1 => inferInstanceAs (Finite T.Face)
  | 2 => inferInstanceAs (Finite T.Edge)
  | _ + 3 => inferInstanceAs (Finite Empty)

variable {T}

open Classical in
/-- The upper simplex of a pair. -/
def upperCell : ∀ n, Pair T n → Cell T n
  | _, Sum.inl a => a.1
  | 0, Sum.inr z => (z : Empty).elim
  | 1, Sum.inr z => Sum.elim (fun f => cellAt shapeSide (faceFlag T (f, false)))
      (fun e => cellAt shapeCrossing (flagOf (nextWedge h (baseWedge e)))) z
  | 2, Sum.inr z => Sum.elim
      (fun s => cellAt (if IsLeft s then shapeByFace else shapeByTet) (flagOf s))
      (Sum.elim (fun p => cellAt shapeByTet (flagOf p.1))
        fun q => cellAt shapeByFace (flagOf (Wedge.reverse T q.1.1))) z
  | _ + 3, Sum.inr z => (z : Empty).elim

/-- The place of the toggled set in a simplex. -/
def innerIndex {n : ℕ} (a : Inner T (n + 1)) : Fin (n + 2) :=
  ⟨toggleIndex a.1.1.code, by
    have := ((toggle_allChains _ a.1.1.code_mem).1 a.2).2.1
    rwa [Shape.length_code] at this⟩

/-- The lower simplex of a pair. -/
def lowerCell : ∀ n, Pair T (n + 1) → Cell T n
  | _, Sum.inl a => a.1.face (innerIndex a)
  | 0, Sum.inr z => Sum.elim (fun f => cellAt shapeFace (faceFlag T (f, false)))
      (fun e => cellAt shapeEdge (flagOf (baseWedge e))) z
  | 1, Sum.inr z => Sum.elim (fun s => cellAt shapeMiddle (flagOf s))
      (Sum.elim (fun p => cellAt shapeCorner (flagOf p.1))
        fun q => cellAt shapeCrossing (flagOf (nextWedge h q.1.1))) z
  | _ + 2, Sum.inr z => (z : Empty).elim

/-- The simplex that is kept. -/
def keptCell : ∀ n, Kept T n → Cell T n
  | 0, t => cellAt shapeTet ((t, 1) : Flag T)
  | 1, f => cellAt shapeSide (faceFlag T (f, true))
  | 2, e => cellAt shapeByFace (flagOf (Wedge.reverse T (baseWedge e)))
  | _ + 3, z => (z : Empty).elim

/-- The simplices that are kept, lower or upper. -/
def matchingMap (n : ℕ) : Kept T n ⊕ (Pair T (n + 1) ⊕ Pair T n) → Cell T n :=
  Sum.elim (keptCell n) (Sum.elim (lowerCell h n) (upperCell h n))

/-- Kept simplices have chains left over. -/
theorem code_keptCell : ∀ n (z : Kept T n), (keptCell n z).1.code ∈ leftOver
  | 0, _ => by simp [keptCell, cellAt, codes, leftOver]
  | 1, _ => by simp [keptCell, cellAt, codes, leftOver]
  | 2, _ => by simp [keptCell, cellAt, codes, leftOver]
  | _ + 3, z => (z : Empty).elim

/-- The upper simplices of the pairs left over have chains left over. -/
theorem code_upperCell_inr : ∀ n (z : Outer T n), (upperCell h n (Sum.inr z)).1.code ∈ leftOver
  | 0, z => (z : Empty).elim
  | 1, z => by
    match z with
    | Sum.inl _ => simp [upperCell, cellAt, codes, leftOver]
    | Sum.inr _ => simp [upperCell, cellAt, codes, leftOver]
  | 2, z => by
    match z with
    | Sum.inl s => by_cases hs : IsLeft s <;> simp [upperCell, cellAt, codes, leftOver, hs]
    | Sum.inr (Sum.inl _) => simp [upperCell, cellAt, codes, leftOver]
    | Sum.inr (Sum.inr _) => simp [upperCell, cellAt, codes, leftOver]
  | _ + 3, z => (z : Empty).elim

/-- The lists of the lower simplices of the pairs left over. -/
theorem code_lowerCell_inr : ∀ n (z : Outer T (n + 1)), (lowerCell h n (Sum.inr z)).1.code ∈
    [[({2} : Finset (Fin 4))], [{1}], [{1, 2}, {1}], [{1, 3}, {1}], [{1, 2, 3}, {1}]]
  | 0, z => by
    match z with
    | Sum.inl _ => simp [lowerCell, cellAt, codes]
    | Sum.inr _ => simp [lowerCell, cellAt, codes]
  | 1, z => by
    match z with
    | Sum.inl _ => simp [lowerCell, cellAt, codes]
    | Sum.inr (Sum.inl _) => simp [lowerCell, cellAt, codes]
    | Sum.inr (Sum.inr _) => simp [lowerCell, cellAt, codes]
  | _ + 2, z => (z : Empty).elim

/-- The lower simplices of the toggle have lower chains, from which it gives back the upper. -/
theorem code_lowerCell_inl {n : ℕ} (a : Inner T (n + 1)) :
    IsLower (lowerCell h n (Sum.inl a)).1.code ∧
      insertToggle (lowerCell h n (Sum.inl a)).1.code = a.1.1.code := by
  obtain ⟨-, -, h3, h4⟩ := (toggle_allChains _ a.1.1.code_mem).1 a.2
  rw [show (lowerCell h n (Sum.inl a)).1.code = a.1.1.code.eraseIdx (toggleIndex a.1.1.code) from
    code_face _ _]
  exact ⟨h3, h4⟩

/-- Chains over equal sets agree together. -/
theorem cls_congr {D D' : Finset (Fin 4)} (e : D = D') {x y : Flag T} (hxy : cls D x = cls D y) :
    cls D' x = cls D' y := by
  subst e
  exact hxy

/-- The toggle is injective on upper simplices. -/
theorem lowerCell_inl_injective {n : ℕ} {a a' : Inner T (n + 1)}
    (he : lowerCell h n (Sum.inl a) = lowerCell h n (Sum.inl a')) : a = a' := by
  have hc : a.1.1.code = a'.1.1.code := by
    rw [← (code_lowerCell_inl h a).2, ← (code_lowerCell_inl h a').2, he]
  obtain ⟨⟨c, q⟩, ha⟩ := a
  obtain ⟨⟨c', q'⟩, ha'⟩ := a'
  obtain rfl := Shape.code_injective hc
  obtain ⟨x, rfl⟩ := cls_surjective _ q
  obtain ⟨y, rfl⟩ := cls_surjective _ q'
  refine Subtype.ext (cellAt_eq_cellAt_iff.2 ?_)
  have hj : innerIndex (⟨cellAt c x, ha⟩ : Inner T (n + 1)) ≠ 0 := fun e =>
    (((toggle_allChains _ c.code_mem).1 ha).1).ne' (congrArg Fin.val e)
  change cellAt _ x = cellAt _ y at he
  refine cls_congr ?_ (cls_of_cellAt_eq rfl he)
  show (c.1 ((innerIndex (⟨cellAt c x, ha⟩ : Inner T (n + 1))).succAbove 0)).1 = _
  rw [Fin.succAbove_ne_zero_zero hj]

/-- Every simplex with a lower chain is the lower one of a toggle. -/
theorem exists_lowerCell_inl_eq {n : ℕ} {b : Cell T n} (hb : IsLower b.1.code) :
    ∃ a, lowerCell h n (Sum.inl a) = b := by
  obtain ⟨c, q⟩ := b
  obtain ⟨x, rfl⟩ := cls_surjective _ q
  obtain ⟨h1, h2, h3, h4⟩ := (toggle_allChains _ c.code_mem).2 hb
  set c' := Shape.ofCode (n := n + 1) _ h1 (by rw [h3, Shape.length_code]) with hc'
  have hcode : c'.code = insertToggle c.code := by simp [hc']
  refine ⟨⟨cellAt c' x, show IsUpper c'.code by rw [hcode]; exact h2⟩, ?_⟩
  show cellAt _ x = cellAt c x
  congr 1
  refine Shape.code_injective ?_
  rw [Shape.code_select_succAbove]
  show c'.code.eraseIdx (toggleIndex c'.code) = c.code
  rw [hcode, h4]

/-- The side of the flag at a side. -/
theorem side_symm_faceFlag (z : T.Face × Bool) :
    T.side.symm ((faceFlag T z).1, (faceFlag T z).2 3) = z := by
  simp [faceFlag]

/-- The face of the flag at a side. -/
theorem faceOf_faceFlag (z : T.Face × Bool) : faceOf (faceFlag T z) = z.1 := by
  rw [faceOf, side_symm_faceFlag]

/-- The flags at two sides. -/
theorem cls_faceFlag_eq_iff {z z' : T.Face × Bool} :
    cls {2, 3} (faceFlag T z) = cls {2, 3} (faceFlag T z') ↔ z = z' := by
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  obtain ⟨e1, e2⟩ := cls_two_three_eq_iff.1 e
  rw [← side_symm_faceFlag z, ← side_symm_faceFlag z', e1, e2]

/-- A left wedge is its own crossing. -/
theorem crossingOf_of_isLeft {s : T.Wedge} (hs : IsLeft s) : crossingOf h s = s := by
  classical
  rw [crossingOf, if_pos hs]

/-- The crossing of the reverse of a left wedge is the next one. -/
theorem crossingOf_reverse {s : T.Wedge} (hs : IsLeft s) :
    crossingOf h (Wedge.reverse T s) = nextWedge h s := by
  classical
  rw [crossingOf, if_neg fun e => (isLeft_reverse_iff h s).1 e hs, Wedge.reverse_reverse]

/-- A left wedge is the left one of itself and of its reverse. -/
theorem leftOf_eq {s : T.Wedge} (h : T.IsOrientedIdeal) (hs : IsLeft s) :
    leftOf s = s ∧ leftOf (Wedge.reverse T s) = s := by
  classical
  refine ⟨by rw [leftOf, if_pos hs], ?_⟩
  rw [leftOf, if_neg fun e => (isLeft_reverse_iff h s).1 e hs, Wedge.reverse_reverse]

/-- Passing to the next wedge is injective. -/
theorem nextWedge_injective : Function.Injective (nextWedge h) :=
  (nextWedgePerm h).injective

/-- The pairs left over and the kept vertices fill the vertices left over. -/
theorem bijective_outer_zero :
    Function.Injective (Sum.elim (keptCell (T := T) 0) (Sum.elim
      (fun z => lowerCell h 0 (Sum.inr z))
      fun z => upperCell h 0 (Sum.inr z))) ∧
    ∀ a : Cell T 0, a.1.code ∈ leftOver → ∃ w, Sum.elim (keptCell 0)
      (Sum.elim (fun z => lowerCell h 0 (Sum.inr z)) fun z => upperCell h 0 (Sum.inr z)) w = a := by
  classical
  constructor
  · rintro (t | (f | e) | z) (t' | (f' | e') | z') he <;>
      try exact (z : Empty).elim
    all_goals try exact (z' : Empty).elim
    all_goals dsimp only [Sum.elim, keptCell, lowerCell] at he
    all_goals first
      | (refine absurd he (cellAt_ne ?_ _ _); simp [codes]; done)
      | skip
    · exact congrArg Sum.inl (cls_three_eq_iff.1 (cls_of_cellAt_eq rfl he))
    · have := cls_two_eq_iff.1 (cls_of_cellAt_eq rfl he)
      rw [faceOf_faceFlag, faceOf_faceFlag] at this
      obtain rfl : f = f' := this
      rfl
    · have := cls_one_eq_iff.1 (cls_of_cellAt_eq rfl he)
      rw [edgeOfFlag_baseWedge, edgeOfFlag_baseWedge] at this
      subst this
      rfl
  · rintro ⟨c, q⟩ hm
    obtain ⟨x, rfl⟩ := cls_surjective _ q
    rcases shape_eq_of_mem_leftOver hm with ⟨-, hm⟩ | ⟨hn, -⟩ | ⟨hn, -⟩
    swap; · omega
    swap; · omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with e | e | e
    · obtain rfl : c = shapeTet := Shape.code_injective (e.trans codes.1.symm)
      exact ⟨Sum.inl x.1, cellAt_eq_cellAt_iff.2 (cls_three_eq_iff.2 rfl)⟩
    · obtain rfl : c = shapeFace := Shape.code_injective (e.trans codes.2.1.symm)
      exact ⟨Sum.inr (Sum.inl (Sum.inl (faceOf x))),
        cellAt_eq_cellAt_iff.2 (cls_two_eq_iff.2 (faceOf_faceFlag _))⟩
    · obtain rfl : c = shapeEdge := Shape.code_injective (e.trans codes.2.2.1.symm)
      exact ⟨Sum.inr (Sum.inl (Sum.inr (edgeOfFlag x))),
        cellAt_eq_cellAt_iff.2 (cls_one_eq_iff.2 (edgeOfFlag_baseWedge _))⟩

/-- The pairs left over and the kept edges fill the edges left over. -/
theorem bijective_outer_one :
    Function.Injective (Sum.elim (keptCell (T := T) 1) (Sum.elim
      (fun z => lowerCell h 1 (Sum.inr z))
      fun z => upperCell h 1 (Sum.inr z))) ∧
    ∀ a : Cell T 1, a.1.code ∈ leftOver → ∃ w, Sum.elim (keptCell 1)
      (Sum.elim (fun z => lowerCell h 1 (Sum.inr z)) fun z => upperCell h 1 (Sum.inr z)) w = a := by
  classical
  constructor
  · rintro (f | (s | p | q) | (f | e)) (f' | (s' | p' | q') | (f' | e')) he
    all_goals dsimp only [Sum.elim, keptCell, lowerCell, upperCell] at he
    all_goals first
      | (refine absurd he (cellAt_ne ?_ _ _); simp [codes] <;> decide)
      | skip
    · obtain rfl : f = f' := congrArg Prod.fst (cls_faceFlag_eq_iff.1 (cls_of_cellAt_eq rfl he))
      rfl
    · exact Bool.noConfusion (congrArg Prod.snd (cls_faceFlag_eq_iff.1 (cls_of_cellAt_eq rfl he)))
    · have := cls_one_two_three_eq_iff.1 (cls_of_cellAt_eq rfl he)
      rw [wedgeOf_flagOf, wedgeOf_flagOf] at this
      subst this
      rfl
    · have := (cls_one_three_eq_iff h).1 (cls_of_cellAt_eq rfl he)
      rw [wedgeOf_flagOf, wedgeOf_flagOf, (leftOf_eq h p.2).1, (leftOf_eq h p'.2).1] at this
      obtain rfl : p = p' := Subtype.ext this
      rfl
    · have := (cls_one_two_eq_iff h).1 (cls_of_cellAt_eq rfl he)
      rw [wedgeOf_flagOf, wedgeOf_flagOf,
        crossingOf_of_isLeft h ((isLeft_nextWedge_iff h _).2 q.1.2),
        crossingOf_of_isLeft h ((isLeft_nextWedge_iff h _).2 q'.1.2)] at this
      obtain rfl : q = q' := Subtype.ext (Subtype.ext (nextWedge_injective h this))
      rfl
    · have := (cls_one_two_eq_iff h).1 (cls_of_cellAt_eq rfl he)
      rw [wedgeOf_flagOf, wedgeOf_flagOf,
        crossingOf_of_isLeft h ((isLeft_nextWedge_iff h _).2 q.1.2),
        crossingOf_of_isLeft h ((isLeft_nextWedge_iff h _).2 (isLeft_baseWedge e'))] at this
      refine absurd ?_ q.2
      rw [nextWedge_injective h this, edgeOfFlag_baseWedge]
    · exact Bool.noConfusion (congrArg Prod.snd (cls_faceFlag_eq_iff.1 (cls_of_cellAt_eq rfl he)))
    · obtain rfl : f = f' := congrArg Prod.fst (cls_faceFlag_eq_iff.1 (cls_of_cellAt_eq rfl he))
      rfl
    · have := (cls_one_two_eq_iff h).1 (cls_of_cellAt_eq rfl he)
      rw [wedgeOf_flagOf, wedgeOf_flagOf,
        crossingOf_of_isLeft h ((isLeft_nextWedge_iff h _).2 (isLeft_baseWedge e)),
        crossingOf_of_isLeft h ((isLeft_nextWedge_iff h _).2 q'.1.2)] at this
      refine absurd ?_ q'.2
      rw [← nextWedge_injective h this, edgeOfFlag_baseWedge]
    · have := (cls_one_two_eq_iff h).1 (cls_of_cellAt_eq rfl he)
      rw [wedgeOf_flagOf, wedgeOf_flagOf,
        crossingOf_of_isLeft h ((isLeft_nextWedge_iff h _).2 (isLeft_baseWedge e)),
        crossingOf_of_isLeft h ((isLeft_nextWedge_iff h _).2 (isLeft_baseWedge e'))] at this
      have he' := congrArg (fun s => edgeOfFlag (flagOf s)) (nextWedge_injective h this)
      simp only [edgeOfFlag_baseWedge] at he'
      subst he'
      rfl
  · rintro ⟨c, q⟩ hm
    obtain ⟨x, rfl⟩ := cls_surjective _ q
    rcases shape_eq_of_mem_leftOver hm with ⟨hn, -⟩ | ⟨-, hm⟩ | ⟨hn, -⟩
    · omega
    swap; · omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with e | e | e | e
    · obtain rfl : c = shapeSide := Shape.code_injective (e.trans codes.2.2.2.1.symm)
      obtain ⟨⟨f, b⟩, hfb⟩ := T.side.surjective (x.1, x.2 3)
      have : cls {2, 3} (faceFlag T (f, b)) = cls {2, 3} x :=
        cls_two_three_eq_iff.2 ⟨by simp [faceFlag, hfb], by simp [faceFlag, hfb]⟩
      cases b
      · exact ⟨Sum.inr (Sum.inr (Sum.inl f)), cellAt_eq_cellAt_iff.2 this⟩
      · exact ⟨Sum.inl f, cellAt_eq_cellAt_iff.2 this⟩
    · obtain rfl : c = shapeCrossing := Shape.code_injective (e.trans codes.2.2.2.2.1.symm)
      set w := crossingOf h (wedgeOf x) with hw
      obtain ⟨u, hu⟩ : ∃ u, nextWedge h u = w := (nextWedgePerm h).surjective w
      have hwl : IsLeft w := isLeft_crossingOf h _
      have hul : IsLeft u := (isLeft_nextWedge_iff h u).1 (hu ▸ hwl)
      have hcl : cls {1, 2} (flagOf (nextWedge h u)) = cls {1, 2} x :=
        (cls_one_two_eq_iff h).2 (by rw [wedgeOf_flagOf, hu, crossingOf_of_isLeft h hwl, hw])
      by_cases hb : u = baseWedge (edgeOfFlag (flagOf u))
      · refine ⟨Sum.inr (Sum.inr (Sum.inr (edgeOfFlag (flagOf u)))),
          cellAt_eq_cellAt_iff.2 ?_⟩
        rw [← hb]
        exact hcl
      · exact ⟨Sum.inr (Sum.inl (Sum.inr (Sum.inr ⟨⟨u, hul⟩, hb⟩))),
          cellAt_eq_cellAt_iff.2 hcl⟩
    · obtain rfl : c = shapeCorner := Shape.code_injective (e.trans codes.2.2.2.2.2.1.symm)
      exact ⟨Sum.inr (Sum.inl (Sum.inr (Sum.inl ⟨_, isLeft_leftOf h (wedgeOf x)⟩))),
        cellAt_eq_cellAt_iff.2 ((cls_one_three_eq_iff h).2
          (by rw [wedgeOf_flagOf, (leftOf_eq h (isLeft_leftOf h _)).1]))⟩
    · obtain rfl : c = shapeMiddle := Shape.code_injective (e.trans codes.2.2.2.2.2.2.1.symm)
      exact ⟨Sum.inr (Sum.inl (Sum.inl (wedgeOf x))),
        cellAt_eq_cellAt_iff.2 (cls_one_two_three_eq_iff.2 (wedgeOf_flagOf _))⟩

/-- The pairs left over and the kept triangles fill the triangles left over. -/
theorem bijective_outer_two :
    Function.Injective (Sum.elim (keptCell (T := T) 2) (Sum.elim
      (fun z => lowerCell h 2 (Sum.inr z))
      fun z => upperCell h 2 (Sum.inr z))) ∧
    ∀ a : Cell T 2, a.1.code ∈ leftOver → ∃ w, Sum.elim (keptCell 2)
      (Sum.elim (fun z => lowerCell h 2 (Sum.inr z)) fun z => upperCell h 2 (Sum.inr z)) w = a := by
  classical
  have hw : ∀ {c : Shape 2} {s s' : T.Wedge}, (c.1 0).1 = {1, 2, 3} →
      cellAt c (flagOf s) = cellAt c (flagOf s') → s = s' := fun hc he => by
    simpa using cls_one_two_three_eq_iff.1 (cls_of_cellAt_eq hc he)
  constructor
  · rintro (e | z | (s | p | q)) (e' | z' | (s' | p' | q')) he <;>
      try exact (z : Empty).elim
    all_goals try exact (z' : Empty).elim
    all_goals dsimp only [Sum.elim, keptCell, upperCell] at he
    · have := congrArg (fun s => edgeOfFlag (flagOf (Wedge.reverse T s))) (hw rfl he)
      simp only [Wedge.reverse_reverse] at this
      obtain rfl : e = e' :=
        (edgeOfFlag_baseWedge e).symm.trans (this.trans (edgeOfFlag_baseWedge e'))
      rfl
    · split_ifs at he with hs
      · exact absurd hs (hw rfl he ▸ fun e'' => (isLeft_reverse_iff h _).1 e''
          (isLeft_baseWedge e))
      · exact absurd he (cellAt_ne (by simp [codes]; decide) _ _)
    · exact absurd he (cellAt_ne (by simp [codes]; decide) _ _)
    · refine absurd ?_ q'.2
      rw [← (Function.Involutive.injective (Wedge.reverse_reverse T)) (hw rfl he)]
      exact (congrArg baseWedge (edgeOfFlag_baseWedge e)).symm
    · split_ifs at he with hs
      · exact absurd hs ((hw rfl he).symm ▸ fun e'' =>
          (isLeft_reverse_iff h _).1 e'' (isLeft_baseWedge e'))
      · exact absurd he (cellAt_ne (by simp [codes]; decide) _ _)
    · split_ifs at he with hs hs'
      · rw [hw rfl he]
      · exact absurd he (cellAt_ne (by simp [codes]; decide) _ _)
      · exact absurd he (cellAt_ne (by simp [codes]; decide) _ _)
      · rw [hw rfl he]
    · split_ifs at he with hs
      · exact absurd he (cellAt_ne (by simp [codes]; decide) _ _)
      · exact absurd (hw rfl he ▸ p'.2) hs
    · split_ifs at he with hs
      · exact absurd (hw rfl he ▸ hs) fun e'' => (isLeft_reverse_iff h _).1 e'' q'.1.2
      · exact absurd he (cellAt_ne (by simp [codes]; decide) _ _)
    · exact absurd he (cellAt_ne (by simp [codes]; decide) _ _)
    · split_ifs at he with hs
      · exact absurd he (cellAt_ne (by simp [codes]; decide) _ _)
      · exact absurd ((hw rfl he).symm ▸ p.2) hs
    · rw [Subtype.ext (hw rfl he)]
    · exact absurd he (cellAt_ne (by simp [codes]; decide) _ _)
    · refine absurd ?_ q.2
      rw [(Function.Involutive.injective (Wedge.reverse_reverse T)) (hw rfl he)]
      exact (congrArg baseWedge (edgeOfFlag_baseWedge e')).symm
    · split_ifs at he with hs
      · exact absurd ((hw rfl he).symm ▸ hs) fun e'' => (isLeft_reverse_iff h _).1 e'' q.1.2
      · exact absurd he (cellAt_ne (by simp [codes]; decide) _ _)
    · exact absurd he (cellAt_ne (by simp [codes]; decide) _ _)
    · rw [Subtype.ext (Subtype.ext
        ((Function.Involutive.injective (Wedge.reverse_reverse T)) (hw rfl he)))]
  · rintro ⟨c, q⟩ hm
    obtain ⟨x, rfl⟩ := cls_surjective _ q
    rcases shape_eq_of_mem_leftOver hm with ⟨hn, -⟩ | ⟨hn, -⟩ | ⟨-, hm⟩
    · omega
    · omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    have hcl : ∀ {D : Finset (Fin 4)}, D = {1, 2, 3} →
        cls D (flagOf (wedgeOf x)) = cls D x := fun e =>
      cls_flagOf_wedgeOf (by rw [e]) x
    set w := wedgeOf x
    rcases hm with e | e
    · obtain rfl : c = shapeByFace :=
        Shape.code_injective (e.trans codes.2.2.2.2.2.2.2.1.symm)
      by_cases hl : IsLeft w
      · refine ⟨Sum.inr (Sum.inr (Sum.inl w)), ?_⟩
        show cellAt (if IsLeft w then _ else _) _ = _
        rw [if_pos hl]
        exact cellAt_eq_cellAt_iff.2 (hcl rfl)
      · have hr : IsLeft (Wedge.reverse T w) := (isLeft_reverse_iff h w).2 hl
        by_cases hb : Wedge.reverse T w = baseWedge (edgeOfFlag (flagOf (Wedge.reverse T w)))
        · refine ⟨Sum.inl (edgeOfFlag (flagOf (Wedge.reverse T w))), ?_⟩
          show cellAt _ _ = _
          rw [← hb, Wedge.reverse_reverse]
          exact cellAt_eq_cellAt_iff.2 (hcl rfl)
        · refine ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨⟨_, hr⟩, hb⟩))), ?_⟩
          show cellAt _ (flagOf (Wedge.reverse T (Wedge.reverse T w))) = _
          rw [Wedge.reverse_reverse]
          exact cellAt_eq_cellAt_iff.2 (hcl rfl)
    · obtain rfl : c = shapeByTet :=
        Shape.code_injective (e.trans codes.2.2.2.2.2.2.2.2.symm)
      by_cases hl : IsLeft w
      · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨w, hl⟩))),
          cellAt_eq_cellAt_iff.2 (hcl rfl)⟩
      · refine ⟨Sum.inr (Sum.inr (Sum.inl w)), ?_⟩
        show cellAt (if IsLeft w then _ else _) _ = _
        rw [if_neg hl]
        exact cellAt_eq_cellAt_iff.2 (hcl rfl)

/-- **The pairs left over and the kept simplices fill the chains left over.** -/
theorem bijective_outer : ∀ n : ℕ,
    Function.Injective (Sum.elim (keptCell n) (Sum.elim (fun z => lowerCell h n (Sum.inr z))
      fun z => upperCell h n (Sum.inr z))) ∧
    ∀ a : Cell T n, a.1.code ∈ leftOver → ∃ w, Sum.elim (keptCell n)
      (Sum.elim (fun z => lowerCell h n (Sum.inr z)) fun z => upperCell h n (Sum.inr z)) w = a
  | 0 => bijective_outer_zero h
  | 1 => bijective_outer_one h
  | 2 => bijective_outer_two h
  | n + 3 => by
    refine ⟨fun w => by rcases w with z | z | z <;> exact (z : Empty).elim, fun a ha => ?_⟩
    rcases shape_eq_of_mem_leftOver ha with ⟨hn, -⟩ | ⟨hn, -⟩ | ⟨hn, -⟩ <;> omega

/-- **Every simplex is just once kept, lower or upper.** -/
theorem matchingMap_bijective (n : ℕ) : Function.Bijective (matchingMap h (T := T) n) := by
  obtain ⟨hinj, hsurj⟩ := bijective_outer h (T := T) n
  have hU : ∀ a : Inner T n, upperCell h n (Sum.inl a) = a.1 := fun a => by
    rcases n with _ | _ | _ | n <;> rfl
  -- the places of the chains left over
  let emb : Kept T n ⊕ (Outer T (n + 1) ⊕ Outer T n) → Kept T n ⊕ (Pair T (n + 1) ⊕ Pair T n) :=
    Sum.map id (Sum.map Sum.inr Sum.inr)
  have hcode : ∀ w, (matchingMap h n (emb w)).1.code ∈ leftOver := fun w => by
    rcases w with z | z | z
    · exact code_keptCell n z
    · have := code_lowerCell_inr h n z
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      show (lowerCell h n (Sum.inr z)).1.code ∈ _
      rcases this with e | e | e | e | e <;> rw [e] <;> decide
    · exact code_upperCell_inr h n z
  have hemb : ∀ w, matchingMap h n (emb w) = Sum.elim (keptCell n)
      (Sum.elim (fun z => lowerCell h n (Sum.inr z)) fun z => upperCell h n (Sum.inr z)) w :=
    fun w => by rcases w with z | z | z <;> rfl
  have hcases : ∀ u, (∃ w, u = emb w) ∨ (∃ a, u = Sum.inr (Sum.inl (Sum.inl a))) ∨
      ∃ a, u = Sum.inr (Sum.inr (Sum.inl a)) := fun u => by
    rcases u with z | (a | z) | (a | z)
    exacts [Or.inl ⟨Sum.inl z, rfl⟩, Or.inr (Or.inl ⟨a, rfl⟩), Or.inl ⟨Sum.inr (Sum.inl z), rfl⟩,
      Or.inr (Or.inr ⟨a, rfl⟩), Or.inl ⟨Sum.inr (Sum.inr z), rfl⟩]
  have hno : ∀ b : Cell T n, b.1.code ∈ leftOver → ¬IsUpper b.1.code ∧ ¬IsLower b.1.code :=
    fun b hm => (cases_allChains _ b.1.code_mem).elim (fun k => k.2) fun k => absurd hm k.1
  have hnot : ∀ b : Cell T n, IsUpper b.1.code → IsLower b.1.code → False := fun b hu hl =>
    (cases_allChains _ b.1.code_mem).elim (fun k => k.2.1 hu) fun k => k.2.2 ⟨hu, hl⟩
  have hlow : ∀ a, IsLower (matchingMap h n (Sum.inr (Sum.inl (Sum.inl a)))).1.code :=
    fun a => (code_lowerCell_inl h a).1
  have hup : ∀ a, IsUpper (matchingMap h n (Sum.inr (Sum.inr (Sum.inl a)))).1.code := fun a => by
    show IsUpper (upperCell h n (Sum.inl a)).1.code
    rw [hU]
    exact a.2
  constructor
  · intro u v he
    rcases hcases u with ⟨w, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases hcases v with ⟨w', rfl⟩ | ⟨a', rfl⟩ | ⟨a', rfl⟩
    · rw [hemb, hemb] at he
      rw [hinj he]
    · exact absurd (he ▸ hlow a') (hno _ (hcode w)).2
    · exact absurd (he ▸ hup a') (hno _ (hcode w)).1
    · exact absurd (he.symm ▸ hlow a) (hno _ (hcode w')).2
    · obtain rfl := lowerCell_inl_injective h (a := a) (a' := a') he
      rfl
    · exact (hnot _ (hup a') (he ▸ hlow a)).elim
    · exact absurd (he.symm ▸ hup a) (hno _ (hcode w')).1
    · exact (hnot _ (hup a) (he.symm ▸ hlow a')).elim
    · obtain rfl : a = a' := Subtype.ext ((hU a).symm.trans (he.trans (hU a')))
      rfl
  · intro b
    rcases cases_allChains _ b.1.code_mem with ⟨hm, -, -⟩ | ⟨-, hk | hk, -⟩
    · obtain ⟨w, hw⟩ := hsurj b hm
      exact ⟨emb w, (hemb w).trans hw⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl ⟨b, hk⟩)), hU ⟨b, hk⟩⟩
    · obtain ⟨a, ha⟩ := exists_lowerCell_inl_eq h hk
      exact ⟨Sum.inr (Sum.inl (Sum.inl a)), ha⟩

/-- The simplices as kept, lower and upper ones. -/
def matchingEquiv (n : ℕ) : Kept T n ⊕ (Pair T (n + 1) ⊕ Pair T n) ≃ Cell T n :=
  Equiv.ofBijective _ (matchingMap_bijective h n)

/-- A unit above the places of all wedges around their edges. -/
def rankUnit : ℕ :=
  Finset.univ.sup (fun s : T.Wedge =>
    4 * (stepsToBase h s + stepsToBase h (Wedge.reverse T s))) + 3

open Classical in
/-- The rank of a pair. -/
def pairRank : ∀ n, Pair T (n + 1) → ℕ
  | _, Sum.inl a => innerTier a.1.1.code * rankUnit h
  | 0, Sum.inr z => Sum.elim (fun _ => 220 * rankUnit h) (fun _ => 205 * rankUnit h) z
  | 1, Sum.inr z => 150 * rankUnit h + Sum.elim
      (fun s => if IsLeft s then 4 * stepsToBase h s + 2
        else 4 * stepsToBase h (Wedge.reverse T s))
      (Sum.elim (fun p => 4 * stepsToBase h p.1 + 1) fun q => 4 * stepsToBase h q.1.1 - 1) z
  | _ + 2, Sum.inr z => (z : Empty).elim

/-- The places are below the unit. -/
theorem stepsToBase_lt (s : T.Wedge) :
    4 * stepsToBase h s + 2 < rankUnit h ∧
      4 * stepsToBase h (Wedge.reverse T s) + 2 < rankUnit h := by
  have := Finset.le_sup (f := fun s : T.Wedge =>
    4 * (stepsToBase h s + stepsToBase h (Wedge.reverse T s))) (Finset.mem_univ s)
  unfold rankUnit
  omega

/-- A pair has at least the rank of its tier. -/
theorem tier_le_pairRank : ∀ n (y : Pair T (n + 1)),
    tier (lowerCell h n y).1.code * rankUnit h ≤ pairRank h n y := by
  intro n y
  rcases y with a | z
  · have hr : pairRank h n (Sum.inl a) = innerTier a.1.1.code * rankUnit h := by
      rcases n with _ | _ | n <;> rfl
    obtain ⟨h1, h2⟩ := code_lowerCell_inl h a
    rw [hr, tier, if_pos h1, h2]
  · have key : ∀ l ∈ [[({2} : Finset (Fin 4))], [{1}], [{1, 2}, {1}], [{1, 3}, {1}],
        [{1, 2, 3}, {1}]], tier l = if l = [{2}] then 220 else if l = [{1}] then 205 else 150 := by
      decide +kernel
    rw [key _ (code_lowerCell_inr h n z)]
    match n, z with
    | 0, Sum.inl f => simp [lowerCell, cellAt, codes, pairRank]
    | 0, Sum.inr e =>
      simp [lowerCell, cellAt, codes, pairRank, show ({1} : Finset (Fin 4)) ≠ {2} by decide]
    | 1, Sum.inl s => simp [lowerCell, cellAt, codes, pairRank]
    | 1, Sum.inr (Sum.inl p) => simp [lowerCell, cellAt, codes, pairRank]
    | 1, Sum.inr (Sum.inr q) => simp [lowerCell, cellAt, codes, pairRank]
    | _ + 2, z => exact (z : Empty).elim

/-- The faces of the shapes through a face and through a tetrahedron to an edge. -/
theorem select_by :
    shapeByFace.select (0 : Fin 3).succAbove (Fin.strictMono_succAbove 0) = shapeCrossing ∧
      shapeByFace.select (1 : Fin 3).succAbove (Fin.strictMono_succAbove 1) = shapeMiddle ∧
      shapeByTet.select (0 : Fin 3).succAbove (Fin.strictMono_succAbove 0) = shapeCorner ∧
      shapeByTet.select (1 : Fin 3).succAbove (Fin.strictMono_succAbove 1) = shapeMiddle := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact Shape.code_injective ((Shape.code_select_succAbove _ _).trans (by simp [codes]))

/-- The lower simplices determine their pairs. -/
theorem lowerCell_injective (n : ℕ) : Function.Injective (lowerCell h (T := T) n) := fun u v e =>
  Sum.inl.inj (Sum.inr.inj ((matchingMap_bijective h n).1
    (a₁ := Sum.inr (Sum.inl u)) (a₂ := Sum.inr (Sum.inl v)) e))

/-- The lower simplices at faces and edges are the first faces of the upper ones. -/
theorem face_upperCell_zero (z : Outer T 1) :
    (upperCell h 1 (Sum.inr z)).face 0 = lowerCell h 0 (Sum.inr z) := by
  rcases z with f | e
  · change (cellAt shapeSide (faceFlag T (f, false))).face 0 = cellAt shapeFace _
    rw [face_cellAt, show shapeSide.select (0 : Fin 2).succAbove (Fin.strictMono_succAbove 0) =
      shapeFace from Shape.code_injective
        ((Shape.code_select_succAbove _ _).trans (by simp [codes]))]
  · change (cellAt shapeCrossing (flagOf (nextWedge h (baseWedge e)))).face 0 = cellAt shapeEdge _
    rw [face_cellAt, show shapeCrossing.select (0 : Fin 2).succAbove (Fin.strictMono_succAbove 0) =
      shapeEdge from Shape.code_injective
        ((Shape.code_select_succAbove _ _).trans (by simp [codes]))]
    exact cellAt_eq_cellAt_iff.2 (cls_one_eq_iff.2 (edgeOfFlag_nextWedge h _))

/-- The pairs left over at faces and edges do not meet. -/
theorem lowerCell_zero_eq (z w : Outer T 1) (i : Fin 2)
    (hy : lowerCell h 0 (Sum.inr w) = (upperCell h 1 (Sum.inr z)).face i) : w = z := by
  refine Sum.inr.inj (lowerCell_injective h 0 (a₁ := Sum.inr w) (a₂ := Sum.inr z) (hy.trans ?_))
  have hi : i = 0 := by
    have key : ∀ l ∈ [[({2, 3} : Finset (Fin 4)), {2}], [{1, 2}, {1}]],
        l.eraseIdx 1 ∉ [[({2} : Finset (Fin 4))], [{1}]] := by decide +kernel
    have hw : (lowerCell h 0 (Sum.inr w)).1.code ∈ [[({2} : Finset (Fin 4))], [{1}]] := by
      rcases w with f | e <;> simp [lowerCell, cellAt, codes]
    rw [hy, code_face] at hw
    fin_cases i
    · rfl
    · refine absurd hw (key _ ?_)
      rcases z with f | e <;> simp [upperCell, cellAt, codes]
  subst hi
  exact face_upperCell_zero h z

open Classical in
/-- The rank goes up around the faces and edges. -/
theorem pairRank_lt_one (z w : Outer T 2) (i : Fin 3)
    (hy : lowerCell h 1 (Sum.inr w) = (upperCell h 2 (Sum.inr z)).face i) (hne : w ≠ z) :
    pairRank h 1 (Sum.inr z) < pairRank h 1 (Sum.inr w) := by
  have hi : i = 0 ∨ i = 1 := by
    have key : ∀ l ∈ [[({1, 2, 3} : Finset (Fin 4)), {1, 2}, {1}], [{1, 2, 3}, {1, 3}, {1}]],
        l.eraseIdx 2 ∉ [[({1, 2} : Finset (Fin 4)), {1}], [{1, 3}, {1}], [{1, 2, 3}, {1}]] := by
      decide +kernel
    have hw3 : (lowerCell h 1 (Sum.inr w)).1.code ∈
        [[({1, 2} : Finset (Fin 4)), {1}], [{1, 3}, {1}], [{1, 2, 3}, {1}]] := by
      rcases w with s | p | q <;> simp [lowerCell, cellAt, codes]
    rw [hy, code_face] at hw3
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
    · refine absurd hw3 (key _ ?_)
      rcases z with s | p | q
      · by_cases hs : IsLeft s <;> simp [upperCell, cellAt, codes, hs]
      all_goals simp [upperCell, cellAt, codes]
  obtain ⟨eF0, eF1, eT0, eT1⟩ := select_by
  -- the two faces at each kind of upper simplex
  have hw : ∀ {s s' : T.Wedge},
      cellAt shapeMiddle (flagOf s) = cellAt shapeMiddle (flagOf s') → s = s' := fun he => by
    simpa using cls_one_two_three_eq_iff.1 (cls_of_cellAt_eq rfl he)
  have hcross : ∀ {q : LeftWedge T} {s : T.Wedge},
      cellAt shapeCrossing (flagOf (nextWedge h q.1)) = cellAt shapeCrossing (flagOf s) →
        nextWedge h q.1 = crossingOf h s := fun {q s} he => by
    have := (cls_one_two_eq_iff h).1 (cls_of_cellAt_eq rfl he)
    rwa [wedgeOf_flagOf, wedgeOf_flagOf,
      crossingOf_of_isLeft h ((isLeft_nextWedge_iff h _).2 q.2)] at this
  have hcorner : ∀ {p : LeftWedge T} {s : T.Wedge},
      cellAt shapeCorner (flagOf p.1) = cellAt shapeCorner (flagOf s) → p.1 = leftOf s :=
    fun {p s} he => by
    have := (cls_one_three_eq_iff h).1 (cls_of_cellAt_eq rfl he)
    rwa [wedgeOf_flagOf, wedgeOf_flagOf, (leftOf_eq h p.2).1] at this
  have hcode : ∀ {c c' : Shape 1} {u u' : Flag T}, c.code ≠ c'.code →
      cellAt c u ≠ cellAt c' u' := fun hne' => cellAt_ne hne' _ _
  have h21 : shapeCrossing.code ≠ shapeMiddle.code := by simp [codes]; decide
  have h31 : shapeCorner.code ≠ shapeMiddle.code := by simp [codes]; decide
  have h23 : shapeCrossing.code ≠ shapeCorner.code := by simp [codes]; decide
  rcases z with s | p | q
  · by_cases hs : IsLeft s
    · -- the second stage at a left wedge
      simp only [upperCell, Sum.elim_inl, if_pos hs] at hy
      rcases hi with rfl | rfl
      · rw [face_cellAt, eF0] at hy
        rcases w with s' | p' | q'
        · exact absurd hy (hcode h21.symm)
        · exact absurd hy (hcode h23.symm)
        · have e := hcross (q := q'.1) hy
          rw [crossingOf_of_isLeft h hs] at e
          have := stepsToBase_nextWedge h q'.1.2 q'.2
          rw [e] at this
          simp only [pairRank, Sum.elim_inl, Sum.elim_inr, if_pos hs]
          omega
      · rw [face_cellAt, eF1] at hy
        rcases w with s' | p' | q'
        · exact absurd (by rw [hw hy]) hne
        · exact absurd hy (hcode h31)
        · exact absurd hy (hcode h21)
    · -- the second stage at a right wedge
      simp only [upperCell, Sum.elim_inl, if_neg hs] at hy
      rcases hi with rfl | rfl
      · rw [face_cellAt, eT0] at hy
        rcases w with s' | p' | q'
        · exact absurd hy (hcode h31.symm)
        · have e := hcorner hy
          rw [leftOf, if_neg hs] at e
          simp only [pairRank, Sum.elim_inl, Sum.elim_inr, if_neg hs, e]
          omega
        · exact absurd hy (hcode h23)
      · rw [face_cellAt, eT1] at hy
        rcases w with s' | p' | q'
        · exact absurd (by rw [hw hy]) hne
        · exact absurd hy (hcode h31)
        · exact absurd hy (hcode h21)
  · simp only [upperCell, Sum.elim_inl, Sum.elim_inr] at hy
    rcases hi with rfl | rfl
    · rw [face_cellAt, eT0] at hy
      rcases w with s' | p' | q'
      · exact absurd hy (hcode h31.symm)
      · have e := hcorner hy
        rw [(leftOf_eq h p.2).1] at e
        exact absurd (by rw [Subtype.ext e]) hne
      · exact absurd hy (hcode h23)
    · rw [face_cellAt, eT1] at hy
      rcases w with s' | p' | q'
      · obtain rfl := hw hy
        simp only [pairRank, Sum.elim_inl, Sum.elim_inr, if_pos p.2]
        omega
      · exact absurd hy (hcode h31)
      · exact absurd hy (hcode h21)
  · simp only [upperCell, Sum.elim_inr] at hy
    rcases hi with rfl | rfl
    · rw [face_cellAt, eF0] at hy
      rcases w with s' | p' | q'
      · exact absurd hy (hcode h21.symm)
      · exact absurd hy (hcode h23.symm)
      · have e := hcross (q := q'.1) hy
        rw [crossingOf_reverse h q.1.2] at e
        exact absurd (by rw [Subtype.ext (Subtype.ext (nextWedge_injective h e))]) hne
    · rw [face_cellAt, eF1] at hy
      rcases w with s' | p' | q'
      · obtain rfl := hw hy
        have hs : ¬IsLeft (Wedge.reverse T q.1.1) := fun e =>
          (isLeft_reverse_iff h _).1 e q.1.2
        have := stepsToBase_nextWedge h q.1.2 q.2
        simp only [pairRank, Sum.elim_inl, Sum.elim_inr, if_neg hs, Wedge.reverse_reverse]
        omega
      · exact absurd hy (hcode h31)
      · exact absurd hy (hcode h21)

open Classical in
/-- The rank of a pair left over is below the higher tiers. -/
theorem pairRank_inr_lt : ∀ (n : ℕ) (z : Outer T (n + 1)) (m : ℕ),
    ((upperCell h (n + 1) (Sum.inr z)).1.code = [{2, 3}, {2}] → 220 < m) →
    ((upperCell h (n + 1) (Sum.inr z)).1.code = [{1, 2}, {1}] → 205 < m) →
    ((upperCell h (n + 1) (Sum.inr z)).1.code.length = 3 → 150 < m) →
    pairRank h n (Sum.inr z) < m * rankUnit h
  | 0, Sum.inl f, m, t1, _, _ => Nat.mul_lt_mul_of_pos_right
      (t1 (by simp [upperCell, cellAt, codes])) (by unfold rankUnit; omega)
  | 0, Sum.inr e, m, _, t2, _ => Nat.mul_lt_mul_of_pos_right
      (t2 (by simp [upperCell, cellAt, codes])) (by unfold rankUnit; omega)
  | 1, z, m, _, _, t3 => by
    refine lt_of_lt_of_le ?_
      (Nat.mul_le_mul_right (rankUnit h) (t3 (Shape.length_code _) : 150 + 1 ≤ m))
    rw [Nat.succ_mul]
    rcases z with s | p | q
    · have := stepsToBase_lt h s
      simp only [pairRank, Sum.elim_inl]
      split_ifs <;> omega
    · have := stepsToBase_lt h p.1
      simp only [pairRank, Sum.elim_inr, Sum.elim_inl]
      omega
    · have := stepsToBase_lt h q.1.1
      simp only [pairRank, Sum.elim_inr]
      omega
  | _ + 2, z, _, _, _, _ => (z : Empty).elim

open Classical in
/-- The lower simplex of a pair is a face of the upper one. -/
theorem exists_face_upperCell_eq : ∀ (n : ℕ) (x : Pair T (n + 1)),
    ∃ i, (upperCell h (n + 1) x).face i = lowerCell h n x
  | n, Sum.inl a => ⟨innerIndex a, by rcases n with _ | _ | n <;> rfl⟩
  | 0, Sum.inr z => ⟨0, face_upperCell_zero h z⟩
  | 1, Sum.inr z => by
    obtain ⟨eF0, eF1, eT0, eT1⟩ := select_by
    rcases z with s | p | q
    · refine ⟨1, ?_⟩
      change (cellAt (if IsLeft s then shapeByFace else shapeByTet) (flagOf s)).face 1 =
        cellAt shapeMiddle _
      split_ifs
      · rw [face_cellAt, eF1]
      · rw [face_cellAt, eT1]
    · refine ⟨0, ?_⟩
      change (cellAt shapeByTet (flagOf p.1)).face 0 = cellAt shapeCorner _
      rw [face_cellAt, eT0]
    · refine ⟨0, ?_⟩
      change (cellAt shapeByFace (flagOf (Wedge.reverse T q.1.1))).face 0 = cellAt shapeCrossing _
      rw [face_cellAt, eF0]
      refine cellAt_eq_cellAt_iff.2 (cls_congr (D := {1, 2}) rfl ?_)
      rw [cls_one_two_eq_iff h, wedgeOf_flagOf, wedgeOf_flagOf, crossingOf_reverse h q.1.2,
        crossingOf_of_isLeft h ((isLeft_nextWedge_iff h _).2 q.1.2)]
  | _ + 2, Sum.inr z => (z : Empty).elim

/-- **The matching has a rank**: the lower simplex of another pair that is a face of the upper one
of a pair has a higher rank. -/
theorem pairRank_lt {n : ℕ} (x y : Pair T (n + 1)) (i : Fin (n + 2))
    (hy : lowerCell h n y = (upperCell h (n + 1) x).face i) (hne : y ≠ x) :
    pairRank h n x < pairRank h n y := by
  classical
  have hle := tier_le_pairRank h n y
  have hc : (lowerCell h n y).1.code = (upperCell h (n + 1) x).1.code.eraseIdx i := by
    rw [hy, code_face]
  have hinj := lowerCell_injective h (T := T) n
  have hK : ∀ {a b : ℕ}, a < b → a * rankUnit h < b * rankUnit h := fun hab =>
    Nat.mul_lt_mul_of_pos_right hab (by unfold rankUnit; omega)
  have hylow : IsLower (lowerCell h n y).1.code ∨ (lowerCell h n y).1.code ∈
      [[({2} : Finset (Fin 4))], [{1}], [{1, 2}, {1}], [{1, 3}, {1}], [{1, 2, 3}, {1}]] := by
    rcases y with a | z
    · exact Or.inl (code_lowerCell_inl h a).1
    · exact Or.inr (code_lowerCell_inr h n z)
  rcases x with a | z
  · -- a toggle
    have hr : pairRank h n (Sum.inl a) = innerTier a.1.1.code * rankUnit h := by
      rcases n with _ | _ | n <;> rfl
    have hU : upperCell h (n + 1) (Sum.inl a) = a.1 := by
      rcases n with _ | _ | n <;> rfl
    rw [hU] at hy hc
    by_cases hi : (i : ℕ) = toggleIndex a.1.1.code
    · have e : lowerCell h n (Sum.inl a) = a.1.face (innerIndex a) := by
        rcases n with _ | _ | n <;> rfl
      rw [show i = innerIndex a from Fin.ext hi, ← e] at hy
      exact absurd (hinj hy) hne
    · rw [hr]
      rw [hc] at hle hylow
      exact (hK (innerTier_lt _ a.1.1.code_mem a.2 i
        (List.mem_range.2 (by rw [Shape.length_code]; exact i.isLt)) hi hylow)).trans_le hle
  -- a pair left over
  have hmem := code_upperCell_inr h (n + 1) z
  rcases y with b | w
  · have hb := (code_lowerCell_inl h b).1
    rw [hc] at hb
    obtain ⟨t1, t2, t3⟩ := outerTier_lt _ hmem i
      (List.mem_range.2 (by rw [Shape.length_code]; exact i.isLt)) hb
    rw [← hc] at t1 t2 t3
    exact (pairRank_inr_lt h n z _ t1 t2 t3).trans_le hle
  -- both left over
  clear hle hylow hmem hc
  match n, z, w with
  | 0, z, w => exact absurd (congrArg Sum.inr (lowerCell_zero_eq h z w i hy)) hne
  | 1, z, w => exact pairRank_lt_one h z w i hy fun e => hne (congrArg Sum.inr e)
  | _ + 2, z, _ => exact (z : Empty).elim

end SpineCalculus.OneLoop.Truncated

end
