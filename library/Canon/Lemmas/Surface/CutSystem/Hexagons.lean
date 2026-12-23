/-
Hexagons of cut systems.
-/
import Canon.Lemmas.Combinatorics.WalkHomotopy.Calculus
import Canon.Lemmas.Surface.CutSystemPaths
import Canon.Surface.CutSystem.MoveGraph

/-!
# Hexagons of cut systems

Harer attaches cells to the graph of cut systems along triangles, squares and hexagons, where
Wajnryb has pentagons.  Here a pentagon is filled by a hexagon, squares and triangles when there are
two more curves in the right position.

## Main definitions

* `Surface.CutSystem.IsHexagon`: the hexagons.
* `Surface.CutSystem.hexagonCells`: the closed paths round triangles, squares and hexagons.

## Main results

* `Surface.CutSystem.walkHomotopic_pentagon`
-/

open Set SimpleGraph

namespace Surface.CutSystem

variable {X : Type*} [TopologicalSpace X] {g : ℕ}

/-- The cut systems `s 0`, …, `s 5` form a *hexagon*, as in Harer's third relation.  They are
`⟨A, y₁, y₃⟩`, `⟨A, y₁, y₄⟩`, `⟨A, y₁, y₅⟩`, `⟨A, y₂, y₅⟩`, `⟨A, y₃, y₅⟩`, `⟨A, y₃, y₆⟩` with
`g - 2` common curves `A`, where cyclically consecutive curves among `y₁, …, y₆` have intersection
number one and the others are disjoint. -/
def IsHexagon (s : Fin 6 → CutSystem X g) : Prop :=
  ∃ (A : Set (CurveClass X)) (y : Fin 6 → CurveClass X), A.ncard + 2 = g ∧
    (s 0).curves = insert (y 0) (insert (y 2) A) ∧ (s 1).curves = insert (y 0) (insert (y 3) A) ∧
    (s 2).curves = insert (y 0) (insert (y 4) A) ∧ (s 3).curves = insert (y 1) (insert (y 4) A) ∧
    (s 4).curves = insert (y 2) (insert (y 4) A) ∧ (s 5).curves = insert (y 2) (insert (y 5) A) ∧
    (∀ j, (y j).intersection (y (j + 1)) = 1) ∧ (∀ j, (y j).intersection (y (j + 2)) = 0) ∧
    ∀ j, (y j).intersection (y (j + 3)) = 0

variable (X g) in
/-- The closed edge paths round the triangles, the squares and the hexagons of cut systems, a
hexagon from every second vertex. -/
def hexagonCells (s : CutSystem X g) : Set ((moveGraph X g).Walk s s) :=
  {p | (∃ t u, IsTriangle s t u ∧ p.support = [s, t, u, s]) ∨
    (∃ t u v, IsSquare s t u v ∧ p.support = [s, t, u, v, s]) ∨
    ∃ w : Fin 6 → CutSystem X g, IsHexagon w ∧ w 0 = s ∧ p.support = List.ofFn w ++ [s]}

/-- Intersection numbers are symmetric. -/
private theorem inter_symm {a b : CurveClass X} {n : ℕ∞} (h : a.intersection b = n) :
    b.intersection a = n := by
  obtain ⟨C, hC, rfl⟩ := a.exists_mk
  obtain ⟨D, hD, rfl⟩ := b.exists_mk
  rwa [CurveClass.intersection_mk, geometricIntersection_comm]

/-- Systems which differ by two curves crossing once are adjacent, if the two curves differ. -/
private theorem adj_insert {s t : CutSystem X g} {B : Set (CurveClass X)} {x y z : CurveClass X}
    (hs : s.curves = insert x B) (ht : t.curves = insert y B) (h1 : x.intersection y = 1)
    (hx : x.intersection z = 0) (hy : y.intersection z = 1) : (moveGraph X g).Adj s t := by
  have hxy : x ≠ y := fun h => zero_ne_one (hx.symm.trans (h ▸ hy))
  refine ⟨B, x, y, fun h => ?_, fun h => ?_, hxy, hs, ht, h1⟩
  · exact zero_ne_one ((t.intersection_eq_zero (ht ▸ .inr h) (ht ▸ .inl rfl) hxy).symm.trans h1)
  · exact zero_ne_one ((s.intersection_eq_zero (hs ▸ .inl rfl) (hs ▸ .inr h) hxy).symm.trans h1)

/-- A pentagon is filled by a hexagon, two squares and three triangles, if there are two more curves
`b` and `f` which cross one another once, the first the last two curves of the pentagon and the
second the last and the first. -/
theorem walkHomotopic_pentagon {w : Fin 5 → CutSystem X g} {S : Fin 4 → CutSystem X g}
    {A : Set (CurveClass X)} {x : Fin 5 → CurveClass X} {b f : CurveClass X} (hA : A.ncard + 2 = g)
    (k₀ : (w 0).curves = insert (x 0) (insert (x 2) A))
    (k₁ : (w 1).curves = insert (x 0) (insert (x 3) A))
    (k₂ : (w 2).curves = insert (x 1) (insert (x 3) A))
    (k₃ : (w 3).curves = insert (x 1) (insert (x 4) A))
    (k₄ : (w 4).curves = insert (x 2) (insert (x 4) A))
    (h1 : ∀ j, (x j).intersection (x (j + 1)) = 1) (h0 : ∀ j, (x j).intersection (x (j + 2)) = 0)
    (hb : ∀ k, (x k).intersection b = ![0, 0, 0, 1, 1] k)
    (hf : ∀ k, (x k).intersection f = ![1, 0, 0, 0, 1] k) (bf : b.intersection f = 1)
    (l₃ : (S 0).curves = insert (x 0) (insert b A)) (l₄ : (S 1).curves = insert (x 1) (insert b A))
    (l₅ : (S 2).curves = insert (x 2) (insert b A)) (l₆ : (S 3).curves = insert (x 2) (insert f A))
    {p : (moveGraph X g).Walk (w 0) (w 0)} (hp : p.support = List.ofFn w ++ [w 0]) :
    WalkHomotopic (hexagonCells X g) p .nil := by
  have hc := p.isChain_adj_support
  simp only [hp, List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append,
    List.isChain_cons_cons, List.isChain_singleton, and_true] at hc
  obtain ⟨g₀, g₁, g₂, g₃, g₄⟩ : (moveGraph X g).Adj (w 0) (w 1) ∧ (moveGraph X g).Adj (w 1) (w 2) ∧
    (moveGraph X g).Adj (w 2) (w 3) ∧ (moveGraph X g).Adj (w 3) (w 4) ∧
    (moveGraph X g).Adj (w 4) (w 0) := hc
  obtain rfl : p = .cons g₀ (.cons g₁ (.cons g₂ (.cons g₃ (.cons g₄ .nil)))) :=
    Walk.ext_support (by simp [hp, List.ofFn_succ])
  have hcomm : ∀ {s : CutSystem X g} {a c : CurveClass X}, s.curves = insert a (insert c A) →
      s.curves = insert c (insert a A) := fun h => h.trans (insert_comm _ _ _)
  have h2 : ∀ j, (x (j + 1)).intersection (x j) = 1 := fun j => inter_symm (h1 j)
  -- the new edges
  have e₁₃ : (moveGraph X g).Adj (w 1) (S 0) :=
    (adj_insert (z := x 2) (hcomm l₃) (hcomm k₁) (inter_symm (hb 3)) (inter_symm (hb 2))
      (h2 2)).symm
  have e₃₄ : (moveGraph X g).Adj (S 0) (S 1) := adj_insert (z := x 2) l₃ l₄ (h1 0) (h0 0) (h1 1)
  have e₄₅ : (moveGraph X g).Adj (S 1) (S 2) := adj_insert (z := x 3) l₄ l₅ (h1 1) (h0 1) (h1 2)
  have e₅₆ : (moveGraph X g).Adj (S 2) (S 3) :=
    adj_insert (z := x 0) (hcomm l₅) (hcomm l₆) bf (inter_symm (hb 0)) (inter_symm (hf 0))
  have e₆₀ : (moveGraph X g).Adj (S 3) (w 0) :=
    adj_insert (z := x 1) (hcomm l₆) k₀ (inter_symm (hf 0)) (inter_symm (hf 1)) (h1 0)
  have e₂₄ : (moveGraph X g).Adj (w 2) (S 1) :=
    (adj_insert (z := x 2) (hcomm l₄) (hcomm k₂) (inter_symm (hb 3)) (inter_symm (hb 2))
      (h2 2)).symm
  have e₄₃ : (moveGraph X g).Adj (S 1) (w 3) :=
    adj_insert (z := x 0) (hcomm l₄) (hcomm k₃) (inter_symm (hb 4)) (inter_symm (hb 0)) (h1 4)
  have e₅₄ : (moveGraph X g).Adj (S 2) (w 4) :=
    adj_insert (z := x 0) (hcomm l₅) (hcomm k₄) (inter_symm (hb 4)) (inter_symm (hb 0)) (h1 4)
  have e₆₄ : (moveGraph X g).Adj (S 3) (w 4) :=
    adj_insert (z := x 3) (hcomm l₆) (hcomm k₄) (inter_symm (hf 4)) (inter_symm (hf 3)) (h2 3)
  -- triangles have `g - 1` common curves
  have hB : ∀ {s : CutSystem X g} {a c : CurveClass X}, s.curves = insert a (insert c A) →
      (insert c A).ncard + 1 = g := fun {s a c} h => by
    have h₁ := ncard_insert_le a (insert c A)
    have h₂ := ncard_insert_le c A
    rw [← h, s.ncard_curves] at h₁
    omega
  have H₁ : WalkHomotopic (hexagonCells X g) (.cons g₂ .nil) (.cons e₂₄ (.cons e₄₃ .nil)) :=
    .of_append_reverse_nil <| .of_mem <| .inl ⟨w 3, S 1, ⟨insert (x 1) A, x 3, x 4, b,
      hB (hcomm k₂), hcomm k₂, hcomm k₃, hcomm l₄, h1 3, hb 4, inter_symm (hb 3)⟩, rfl⟩
  have H₂ : WalkHomotopic (hexagonCells X g) (.cons g₁ (.cons e₂₄ .nil))
      (.cons e₁₃ (.cons e₃₄ .nil)) :=
    .of_append_reverse_nil <| .of_mem <| .inr <| .inl ⟨w 2, S 1, S 0, ⟨A, x 0, x 1, x 3, b, hA, k₁,
      k₂, l₄, l₃, h1 0, hb 3, inter_symm (h0 3), hb 0, h0 1, hb 1⟩, rfl⟩
  have H₃ : WalkHomotopic (hexagonCells X g) (.cons e₄₃ (.cons g₃ .nil))
      (.cons e₄₅ (.cons e₅₄ .nil)) :=
    .of_append_reverse_nil <| .of_mem <| .inr <| .inl ⟨w 3, w 4, S 2, ⟨A, b, x 4, x 1, x 2, hA,
      hcomm l₄, hcomm k₃, hcomm k₄, hcomm l₅, inter_symm (hb 4), h1 1, inter_symm (hb 1),
      inter_symm (hb 2), h0 4, inter_symm (h0 2)⟩, rfl⟩
  have H₄ : WalkHomotopic (hexagonCells X g) (.cons e₅₄ .nil) (.cons e₅₆ (.cons e₆₄ .nil)) :=
    .of_append_reverse_nil <| .of_mem <| .inl ⟨w 4, S 3, ⟨insert (x 2) A, b, x 4, f,
      hB (hcomm k₄), hcomm l₅, hcomm k₄, hcomm l₆, inter_symm (hb 4), hf 4, inter_symm bf⟩, rfl⟩
  have H₅ : WalkHomotopic (hexagonCells X g) (.cons e₆₄ (.cons g₄ .nil)) (.cons e₆₀ .nil) :=
    .of_append_reverse_nil <| .of_mem <| .inl ⟨w 4, w 0, ⟨insert (x 2) A, f, x 4, x 0,
      hB (hcomm k₄), hcomm l₆, hcomm k₄, k₀, inter_symm (hf 4), h1 4, hf 0⟩, rfl⟩
  have H₆ : WalkHomotopic (hexagonCells X g)
      (.cons g₀ (.cons e₁₃ (.cons e₃₄ (.cons e₄₅ (.cons e₅₆ (.cons e₆₀ .nil)))))) .nil := by
    refine .of_mem <| .inr <| .inr ⟨![w 0, w 1, S 0, S 1, S 2, S 3],
      ⟨A, ![x 0, x 1, x 2, x 3, b, f], hA, k₀, k₁, l₃, l₄, l₅, l₆, ?_, ?_, ?_⟩, rfl,
      by simp [List.ofFn_succ]⟩ <;> intro j <;> fin_cases j
    exacts [h1 0, h1 1, h1 2, hb 3, bf, inter_symm (hf 0), h0 0, h0 1, hb 2, hf 3,
      inter_symm (hb 0), inter_symm (hf 1), inter_symm (h0 3), hb 1, hf 2, h0 3, inter_symm (hb 1),
      inter_symm (hf 2)]
  exact ((H₁.append_right _).cons g₁).cons g₀ |>.trans <|
    ((H₂.append_right _).cons g₀).trans <|
    (((H₃.append_right _).cons e₃₄).cons e₁₃).cons g₀ |>.trans <|
    ((((H₄.append_right _).cons e₄₅).cons e₃₄).cons e₁₃).cons g₀ |>.trans <|
    (((((H₅.cons e₅₆).cons e₄₅).cons e₃₄).cons e₁₃).cons g₀).trans H₆

end Surface.CutSystem
