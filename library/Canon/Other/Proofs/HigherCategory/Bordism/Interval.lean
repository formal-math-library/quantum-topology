import Canon.Other.Proofs.HigherCategory.SimplicialSpace.TopologicalSimplex
import Mathlib.Topology.Order.OrderClosed

/-!
# Families of interval configurations over simplices

An element of the simplicial space of closed intervals is a weakly increasing sequence of
non-degenerate closed intervals in `ℝ`. An `l`-simplex is a family of those, continuous in the
point of the topological `l`-simplex. An `n`-tuple of such sequences cuts an open box out of
`ℝ^n`.
-/

open CategoryTheory

namespace Canon.Bordism

/-- An `l`-simplex of the space of `k + 1` ordered closed intervals: left and right end points
`lo j`, `hi j` of the `j`-th interval, continuous in the point of the topological simplex, each
interval with non-empty interior and both end points weakly increasing in `j`. These are the
singular simplices of the topological space of such tuples of end points, a subspace of a
Euclidean space.


-/
@[ext]
structure IntervalFamily (k l : ℕ) where
  /-- The left end points. -/
  lo : Fin (k + 1) → TopologicalSimplex l → ℝ
  /-- The right end points. -/
  hi : Fin (k + 1) → TopologicalSimplex l → ℝ
  continuous_lo : ∀ j, Continuous (lo j)
  continuous_hi : ∀ j, Continuous (hi j)
  lo_lt_hi : ∀ j s, lo j s < hi j s
  monotone_lo : ∀ s, Monotone fun j ↦ lo j s
  monotone_hi : ∀ s, Monotone fun j ↦ hi j s

/-- Change of the index of the intervals by a monotone map and of the parameter by the affine
map of simplices given by a map of vertices.


-/
noncomputable def IntervalFamily.reindex {k k' : ℕ} {a b : SimplexCategory}
    (I : IntervalFamily k b.len) (g : Fin (k' + 1) →o Fin (k + 1)) (f : a ⟶ b) :
    IntervalFamily k' a.len where
  lo j := I.lo (g j) ∘ TopologicalSimplex.map f
  hi j := I.hi (g j) ∘ TopologicalSimplex.map f
  continuous_lo _ := (I.continuous_lo _).comp (TopologicalSimplex.map f).continuous
  continuous_hi _ := (I.continuous_hi _).comp (TopologicalSimplex.map f).continuous
  lo_lt_hi _ _ := I.lo_lt_hi _ _
  monotone_lo s := (I.monotone_lo (TopologicalSimplex.map f s)).comp g.monotone
  monotone_hi s := (I.monotone_hi (TopologicalSimplex.map f s)).comp g.monotone

/-- An `l`-simplex of the `n`-fold product of interval spaces at level `k`. -/
abbrev IntervalGrid {n : ℕ} (k : Fin n → ℕ) (l : ℕ) : Type :=
  ∀ i, IntervalFamily (k i) l

/-- The open box of a grid, as a set of pairs of a time and a parameter: in each direction the
time lies strictly between the first left end point and the last right end point.


-/
def IntervalGrid.box {n : ℕ} {k : Fin n → ℕ} {l : ℕ} (I : IntervalGrid k l) :
    Set ((Fin n → ℝ) × TopologicalSimplex l) :=
  {q | ∀ i, q.1 i ∈ Set.Ioo ((I i).lo 0 q.2) ((I i).hi (Fin.last (k i)) q.2)}

namespace IntervalGrid

variable {n : ℕ} {k k' k'' : Fin n → ℕ} {l : ℕ} {a b c : SimplexCategory}

/-- Reindexing of a grid, direction by direction. -/
noncomputable def reindex (I : IntervalGrid k b.len) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (f : a ⟶ b) : IntervalGrid k' a.len :=
  fun i ↦ (I i).reindex (g i) f

theorem reindex_id (I : IntervalGrid k a.len) : I.reindex (fun _ ↦ OrderHom.id) (𝟙 a) = I := by
  funext i
  ext <;> simp [reindex, IntervalFamily.reindex, TopologicalSimplex.map_id]

theorem reindex_reindex (I : IntervalGrid k b.len) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (f : a ⟶ b) (g' : ∀ i, Fin (k'' i + 1) →o Fin (k' i + 1))
    (f' : c ⟶ a) :
    (I.reindex g f).reindex g' f' = I.reindex (fun i ↦ (g i).comp (g' i)) (f' ≫ f) := by
  funext i
  ext <;> simp [reindex, IntervalFamily.reindex, TopologicalSimplex.map_comp]

theorem mapsTo_box_reindex (I : IntervalGrid k b.len) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (f : a ⟶ b) :
    Set.MapsTo (Prod.map id (TopologicalSimplex.map f)) (I.reindex g f).box I.box := by
  intro q hq i
  exact ⟨((I i).monotone_lo _ (Fin.zero_le _)).trans_lt (hq i).1,
    (hq i).2.trans_le ((I i).monotone_hi _ (Fin.le_last _))⟩

theorem isOpen_box (I : IntervalGrid k l) : IsOpen I.box := by
  suffices h : ∀ i, IsOpen {q : (Fin n → ℝ) × TopologicalSimplex l |
      q.1 i ∈ Set.Ioo ((I i).lo 0 q.2) ((I i).hi (Fin.last (k i)) q.2)} by
    convert isOpen_iInter_of_finite h using 1
    ext q
    simp [box]
  intro i
  exact (isOpen_lt (((I i).continuous_lo 0).comp continuous_snd)
      ((continuous_apply i).comp continuous_fst)).inter
    (isOpen_lt ((continuous_apply i).comp continuous_fst)
      (((I i).continuous_hi _).comp continuous_snd))

end IntervalGrid

end Canon.Bordism
