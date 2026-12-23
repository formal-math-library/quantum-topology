/-
Small closed paths of triangles for tests of band graphs.
-/
import Canon.Lemmas.Surface.TriangulationOfSides
import Canon.MarkedSurface.SnakeGraph.Graph
import Mathlib.Tactic.FinCases

/-!
# Closed paths of triangles

The torus with one puncture, cut by three arcs into two triangles, has a closed path with two
crossings whose cut edge lies on an arc. The annulus with two marked points on one boundary circle
and one on the other has a closed path with three crossings around its core, whose snake graph is a
straight strip of three tiles.
-/

open scoped Classical

noncomputable section

namespace MarkedSurface.BandTestPaths

variable {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ}

/-- A choice of one corner for each vertex of a snake graph turns a perfect matching into a
condition on corners. -/
theorem isPerfectMatching_iff_forall (c : CrossingPath side d) {rep : Fin d × Fin 4 → Fin d × Fin 4}
    (h₁ : ∀ p q, c.CornerGlued p q → rep p = rep q)
    (h₂ : ∀ p, rep p = p ∨ c.CornerGlued (rep p) p) (P : Finset c.SnakeEdge) :
    c.IsPerfectMatching P ↔
      ∀ p, ∃! e, e ∈ P ∧ (rep p = rep e.1 ∨ rep p = rep (e.1.1, e.1.2 + 1)) := by
  have key : ∀ p q, (Quot.mk c.CornerGlued p : c.SnakeVertex) = Quot.mk _ q ↔ rep p = rep q := by
    refine fun p q => ⟨fun h => congrArg (Quot.lift rep h₁) h, fun h => ?_⟩
    have k : ∀ p, Quot.mk c.CornerGlued (rep p) = Quot.mk _ p := fun p => by
      rcases h₂ p with e | e
      · rw [e]
      · exact Quot.sound e
    exact (k p).symm.trans ((congrArg (Quot.mk _) h).trans (k q))
  have hmem : ∀ p e, Quot.mk c.CornerGlued p ∈ c.edgeEnds e ↔
      rep p = rep e.1 ∨ rep p = rep (e.1.1, e.1.2 + 1) :=
    fun p e => Sym2.mem_iff.trans (or_congr (key _ _) (key _ _))
  have hiff : ∀ p, (∃! e, e ∈ P ∧ Quot.mk c.CornerGlued p ∈ c.edgeEnds e) ↔
      ∃! e, e ∈ P ∧ (rep p = rep e.1 ∨ rep p = rep (e.1.1, e.1.2 + 1)) :=
    fun p => existsUnique_congr fun e => and_congr_right fun _ => hmem p e
  refine ⟨fun h p => (hiff p).1 (h (Quot.mk _ p)), fun h v => ?_⟩
  induction v using Quot.ind with
  | _ p => exact (hiff p).2 (h p)

/-- The two triangles of the punctured torus, each with the three arcs as sides. -/
def torusSides (_ : Fin 2) (i : Fin 3) : Fin 3 ⊕ Empty := Sum.inl i

/-- Across the first arc and back across the second. -/
def torusLoop : CrossingPath torusSides 2 where
  exists_triangulation :=
    Surface.exists_idealTriangulation_side (by decide +kernel) (by decide +kernel)
  face := ![0, 1, 0]
  exit := ![0, 1]
  entry := ![0, 1]
  label := ![0, 1]
  side_exit j := by fin_cases j <;> rfl
  side_entry j := by fin_cases j <;> rfl
  exit_ne_entry j := by fin_cases j <;> decide
  entry_ne_exit j j' h := by fin_cases j <;> fin_cases j' <;> first | decide | omega

/-- A path of four crossings that comes back to the first triangle by the side by which it left
it. -/
def torusBacktrack : CrossingPath torusSides 4 where
  exists_triangulation :=
    Surface.exists_idealTriangulation_side (by decide +kernel) (by decide +kernel)
  face := ![0, 1, 0, 1, 0]
  exit := ![0, 1, 2, 0]
  entry := ![0, 1, 2, 0]
  label := ![0, 1, 2, 0]
  side_exit j := by fin_cases j <;> rfl
  side_entry j := by fin_cases j <;> rfl
  exit_ne_entry j := by fin_cases j <;> decide
  entry_ne_exit j j' h := by fin_cases j <;> fin_cases j' <;> first | decide | simp at h

/-- One crossing of the punctured torus, ending in the other triangle. -/
def torusStep : CrossingPath torusSides 1 where
  exists_triangulation :=
    Surface.exists_idealTriangulation_side (by decide +kernel) (by decide +kernel)
  face := ![0, 1]
  exit := ![0]
  entry := ![0]
  label := ![0]
  side_exit j := by fin_cases j; rfl
  side_entry j := by fin_cases j; rfl
  exit_ne_entry j := by fin_cases j; decide
  entry_ne_exit j j' h := by fin_cases j; fin_cases j'; simp at h

/-- The path without crossings. -/
def torusPoint : CrossingPath torusSides 0 where
  exists_triangulation :=
    Surface.exists_idealTriangulation_side (by decide +kernel) (by decide +kernel)
  face := ![0]
  exit := ![]
  entry := ![]
  label := ![]
  side_exit j := j.elim0
  side_entry j := j.elim0
  exit_ne_entry j := j.elim0
  entry_ne_exit j := j.elim0

/-- The three triangles of the annulus with two and one marked points. -/
def annulusSides : Fin 3 → Fin 3 → Fin 3 ⊕ Fin 3 :=
  ![![Sum.inr 0, Sum.inl 1, Sum.inl 0], ![Sum.inr 1, Sum.inl 2, Sum.inl 1],
    ![Sum.inl 0, Sum.inr 2, Sum.inl 2]]

/-- Once around the core of the annulus. -/
def annulusLoop : CrossingPath annulusSides 3 where
  exists_triangulation :=
    Surface.exists_idealTriangulation_side (by decide +kernel) (by decide +kernel)
  face := ![0, 1, 2, 0]
  exit := ![1, 1, 0]
  entry := ![2, 2, 2]
  label := ![1, 2, 0]
  side_exit j := by fin_cases j <;> rfl
  side_entry j := by fin_cases j <;> rfl
  exit_ne_entry j := by fin_cases j <;> decide
  entry_ne_exit j j' h := by fin_cases j <;> fin_cases j' <;> decide

/-- One corner for each vertex of the snake graph of the torus loop. -/
def torusRep (p : Fin 2 × Fin 4) : Fin 2 × Fin 4 :=
  if p = (1, 0) then (0, 3) else if p = (1, 1) then (0, 0) else p

/-- One corner for each vertex of the snake graph of the annulus loop. -/
def annulusRep (p : Fin 3 × Fin 4) : Fin 3 × Fin 4 :=
  if p = (1, 1) then (0, 2) else if p = (1, 2) then (0, 3) else
    if p = (2, 0) then (1, 3) else if p = (2, 1) then (1, 0) else p

/-- The chosen corners of the torus loop detect perfect matchings. -/
theorem torusLoop_isPerfectMatching_iff (P : Finset torusLoop.SnakeEdge) :
    torusLoop.IsPerfectMatching P ↔ ∀ p, ∃! e, e ∈ P ∧
      (torusRep p = torusRep e.1 ∨ torusRep p = torusRep (e.1.1, e.1.2 + 1)) :=
  isPerfectMatching_iff_forall torusLoop (by unfold CrossingPath.CornerGlued; decide)
    (by unfold CrossingPath.CornerGlued; decide) P

/-- The chosen corners of the annulus loop detect perfect matchings. -/
theorem annulusLoop_isPerfectMatching_iff (P : Finset annulusLoop.SnakeEdge) :
    annulusLoop.IsPerfectMatching P ↔ ∀ p, ∃! e, e ∈ P ∧
      (annulusRep p = annulusRep e.1 ∨ annulusRep p = annulusRep (e.1.1, e.1.2 + 1)) :=
  isPerfectMatching_iff_forall annulusLoop (by unfold CrossingPath.CornerGlued; decide)
    (by unfold CrossingPath.CornerGlued; decide) P

/-- An edge of the snake graph of the torus loop. -/
def torusEdge (j : Fin 2) (i : Fin 4)
    (h : ∀ k : Fin 2, (k : ℕ) + 1 = j → i ≠ torusLoop.sharedIn k j := by decide) :
    torusLoop.SnakeEdge :=
  ⟨(j, i), h⟩

/-- An edge of the snake graph of the annulus loop. -/
def annulusEdge (j : Fin 3) (i : Fin 4)
    (h : ∀ k : Fin 3, (k : ℕ) + 1 = j → i ≠ annulusLoop.sharedIn k j := by decide) :
    annulusLoop.SnakeEdge :=
  ⟨(j, i), h⟩

/-- Edges of the snake graph of the torus loop are equal when their tile and side are. -/
@[instance_reducible]
def torusEdgeDecEq : DecidableEq torusLoop.SnakeEdge :=
  fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

/-- Edges of the snake graph of the annulus loop are equal when their tile and side are. -/
@[instance_reducible]
def annulusEdgeDecEq : DecidableEq annulusLoop.SnakeEdge :=
  fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

end MarkedSurface.BandTestPaths

end
