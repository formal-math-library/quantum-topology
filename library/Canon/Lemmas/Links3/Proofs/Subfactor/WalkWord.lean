import Canon.Lemmas.TopologicalTheories.Subfactor.HalfTurn.WalkSums
import Mathlib.Combinatorics.Quiver.Path.Vertices
import Mathlib.Combinatorics.Quiver.Path.Weight

/-!
# The product along a walk

A proof about subfactors multiplies the partial isometries of a frame along a walk in a graph. The
factor of an edge depends on the number of steps made before it. So the walks from the base are the
paths of the quiver that has a vertex `(a, n)` for every vertex `a` of the graph and every number
`n` of steps, and the product along a walk is the weight `Quiver.Path.weight` of the path.

## Main results

* `Published3.Links.WalkWord.word_walk`: the product along the walk of a path is its weight.
* `Published3.Links.WalkWord.existsUnique_path`: every walk belongs to exactly one path.
-/

open Quiver FarTopology.Subfactor SmallIndexSubfactors LambdaLattice

namespace Published3.Links.WalkWord

/-- A vertex of a graph, reached after a number of steps. -/
@[ext]
structure Step (G : GradedShape) where
  /-- The vertex. -/
  vertex : G.V
  /-- The number of steps. -/
  time : ℕ

variable {G : GradedShape}

/-- There is an arrow from `(a, n)` to `(b, n + 1)` for every edge from `a` to `b`. -/
instance : Quiver (Step G) := ⟨fun x y => PLift (G.adj x.vertex y.vertex ∧ y.time = x.time + 1)⟩

/-- The list of the vertices of a path, the last vertex first. -/
def walk {x y : Step G} (γ : Path x y) : List G.V :=
  (γ.vertices.map Step.vertex).reverse

theorem walk_cons {x y z : Step G} (γ : Path x y) (e : y ⟶ z) :
    walk (γ.cons e) = z.vertex :: walk γ := by
  simp [walk]

/-- The list of a path begins with the last vertex. -/
theorem head?_walk {x y : Step G} (γ : Path x y) : (walk γ).head? = some y.vertex := by
  cases γ <;> simp [walk]

/-- After the last vertex, the list of a path from `(a, 0)` to `(b, n)` has `n` more entries. -/
theorem exists_walk_eq {x y : Step G} (hx : x.time = 0) (γ : Path x y) :
    ∃ r, walk γ = y.vertex :: r ∧ r.length = y.time := by
  induction γ with
  | nil => exact ⟨[], rfl, hx.symm⟩
  | cons γ e ih =>
    obtain ⟨r, hr, hl⟩ := ih
    exact ⟨_, walk_cons γ e, by rw [hr, List.length_cons, hl, e.down.2]⟩

/-- Different paths with the same ends have different lists. -/
theorem walk_injective {x y : Step G} : Function.Injective (walk (x := x) (y := y)) := by
  intro γ
  induction γ with
  | nil =>
    intro γ' h
    have hl := congrArg List.length h
    simp only [walk, List.length_reverse, List.length_map, Path.vertices_length] at hl
    exact (Path.eq_nil_of_length_zero γ' (Nat.succ_injective hl).symm).symm
  | @cons y z γ e ih =>
    intro γ' h
    rw [walk_cons] at h
    cases γ' with
    | nil => simp [walk, Path.vertices_ne_nil] at h
    | @cons y' _ γ' e' =>
      rw [walk_cons] at h
      have h' := (List.cons.inj h).2
      have hv := (head?_walk γ).symm.trans ((congrArg _ h').trans (head?_walk γ'))
      obtain rfl : y = y' := Step.ext (Option.some_injective _ hv)
        (Nat.succ_injective (e.down.2.symm.trans e'.down.2))
      obtain ⟨e⟩ := e
      obtain ⟨e'⟩ := e'
      rw [ih h']

/-- Every walk is the list of a path. -/
theorem exists_walk_eq_of_mem {n : ℕ} {v : G.V} {p : List G.V} (h : p ∈ walks G n v) :
    ∃ γ : Path (⟨G.base, 0⟩ : Step G) ⟨v, n⟩, walk γ = p := by
  induction n generalizing v p with
  | zero =>
    obtain ⟨rfl, rfl⟩ : v = G.base ∧ p = [v] := by
      simp only [walks] at h
      split_ifs at h with hv
      exacts [⟨hv, by simpa using h⟩, by simp at h]
    exact ⟨.nil, rfl⟩
  | succ n ih =>
    simp only [walks, Finset.mem_biUnion] at h
    obtain ⟨a, -, ha⟩ := h
    split_ifs at ha with hav
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨γ, rfl⟩ := ih hq
      exact ⟨γ.cons ⟨hav.1, rfl⟩, walk_cons _ _⟩
    · simp at ha

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {i : ℕ} (F : RowFrame L i G)

/-- **The product along a walk.** For every path that starts with no steps made, the product of the
partial isometries along the list of its vertices is the weight of the path, where the weight of the
arrow from `(a, n)` to `(b, n + 1)` is the partial isometry of the edge from `a` to `b` at the level
`n`. -/
theorem word_walk {x y : Step G} (hx : x.time = 0) (γ : Path x y) :
    word F (walk γ) = γ.weight fun {a b} _ => F.hop a.vertex b.vertex a.time := by
  induction γ with
  | nil => simp [walk, word]
  | cons γ e ih =>
    obtain ⟨r, hr, hl⟩ := exists_walk_eq hx γ
    rw [walk_cons, Path.weight_cons, ← ih, hr, word, hl]

/-- **Walks are paths.** Every walk of length `n` from the base to `v` is the list of exactly one
path from `(base, 0)` to `(v, n)`, and the product along the walk is the weight of this path. -/
theorem existsUnique_path {n : ℕ} {v : G.V} {p : List G.V} (h : p ∈ walks G n v) :
    ∃! γ : Path (⟨G.base, 0⟩ : Step G) ⟨v, n⟩, walk γ = p ∧
      word F p = γ.weight fun {a b} _ => F.hop a.vertex b.vertex a.time := by
  obtain ⟨γ, rfl⟩ := exists_walk_eq_of_mem h
  exact ⟨γ, ⟨rfl, word_walk F rfl γ⟩, fun _ h => walk_injective h.1⟩

end Published3.Links.WalkWord
