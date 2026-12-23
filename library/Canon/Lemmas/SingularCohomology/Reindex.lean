/-
Singular simplices reindexed along arbitrary maps of vertices.
-/
import Canon.Lemmas.SingularCohomology.Simplex

/-!
# Reindexing the vertices of a singular simplex

A singular `n`-simplex of a space `X` is a continuous map from the standard simplex, and every
map of vertices `Fin (m + 1) → Fin (n + 1)`, monotone or not, induces an affine map of standard
simplices.  So a singular simplex can be pulled back along any map of vertices; the faces and the
simplicial operators are the case of monotone maps.  Reversing the order of the vertices, which
is not a simplicial operator, is the case used for the commutativity of the cup product.

To keep the bookkeeping of indices in the natural numbers, maps of vertices are also given by
functions `ℕ → ℕ`, cut off at the last vertex.

## Main definitions

* `SingularSimplex.reindex f s`: the singular simplex `s` pulled back along the map of vertices
  `f`.
* `SingularSimplex.pull m f s`: the same for a map of vertices given by `f : ℕ → ℕ`.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace SingularSimplex

variable {X : Type u} [TopologicalSpace X]

/-- The singular `m`-simplex obtained from the singular `n`-simplex `s` by composing with the
affine map of standard simplices that a map `f` of vertices induces. -/
noncomputable def reindex {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌ :=
  ofMap ((toMap s).comp ⟨stdSimplex.map f, stdSimplex.continuous_map _⟩)

/-- Reindexing twice is reindexing along the composite map of vertices. -/
theorem reindex_reindex {l m n : ℕ} (g : Fin (l + 1) → Fin (m + 1))
    (f : Fin (m + 1) → Fin (n + 1)) (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    reindex g (reindex f s) = reindex (f ∘ g) s := by
  rw [reindex, reindex, toMap_ofMap, reindex]
  congr 1
  ext z
  exact congrArg (toMap s) (stdSimplex.map_comp_apply g f z)

/-- Reindexing along the identity of the vertices does nothing. -/
theorem reindex_id {n : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    reindex id s = s := by
  rw [reindex]
  conv_rhs => rw [← ofMap_toMap s]
  congr 1
  ext z
  exact congrArg (toMap s) (stdSimplex.map_id_apply z)

/-- A simplicial operator acts on a singular simplex by reindexing along its map of vertices. -/
theorem map_eq_reindex {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    (TopCat.toSSet.obj (TopCat.of X)).map φ.op s = reindex φ.toOrderHom s :=
  rfl

/-- The `i`-th face of a singular simplex is its reindexing along the map of vertices that
skips `i`. -/
theorem δ_eq_reindex {n : ℕ} (i : Fin (n + 2))
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) :
    (TopCat.toSSet.obj (TopCat.of X)).δ i s = reindex i.succAbove s :=
  rfl

/-- The map of vertices `Fin (m + 1) → Fin (n + 1)` given by a function on the natural numbers,
cut off at the last vertex `n`. -/
def clamp (m n : ℕ) (f : ℕ → ℕ) : Fin (m + 1) → Fin (n + 1) :=
  fun i => ⟨min (f i.val) n, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The value of a cut off map of vertices. -/
theorem clamp_val (m n : ℕ) (f : ℕ → ℕ) (i : Fin (m + 1)) :
    (clamp m n f i).val = min (f i.val) n := rfl

/-- Two functions that agree on the vertices `0, …, m` give the same map of vertices. -/
theorem clamp_congr {m n : ℕ} {f g : ℕ → ℕ} (h : ∀ k ≤ m, f k = g k) :
    clamp m n f = clamp m n g := by
  funext i
  apply Fin.ext
  rw [clamp_val, clamp_val, h i.val (Nat.lt_succ_iff.mp i.isLt)]

/-- The composite of two cut off maps of vertices, when the first one takes the vertices
`0, …, l` to vertices among `0, …, m`. -/
theorem clamp_comp_clamp {l m n : ℕ} {f g : ℕ → ℕ} (hg : ∀ k ≤ l, g k ≤ m) :
    clamp m n f ∘ clamp l m g = clamp l n (f ∘ g) := by
  funext i
  apply Fin.ext
  have hi := hg i.val (Nat.lt_succ_iff.mp i.isLt)
  simp only [Function.comp_apply, clamp_val, min_eq_left hi]

/-- The singular `m`-simplex obtained from the singular `n`-simplex `s` by the map of vertices
that the function `f : ℕ → ℕ` gives, cut off at the last vertex of `s`. -/
noncomputable def pull {n : ℕ} (m : ℕ) (f : ℕ → ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌ :=
  reindex (clamp m n f) s

/-- Functions that agree on the vertices `0, …, m` pull a singular simplex back to the same
`m`-simplex. -/
theorem pull_congr {m n : ℕ} {f g : ℕ → ℕ} (h : ∀ k ≤ m, f k = g k)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) : pull m f s = pull m g s := by
  rw [pull, pull, clamp_congr h]

/-- Pulling back twice is pulling back along the composite, when the inner function takes the
vertices `0, …, l` to vertices among `0, …, m`. -/
theorem pull_pull {l m n : ℕ} {f g : ℕ → ℕ} (hg : ∀ k ≤ l, g k ≤ m)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    pull l g (pull m f s) = pull l (f ∘ g) s := by
  rw [pull, pull, reindex_reindex, clamp_comp_clamp hg, pull]

/-- Pulling a singular `n`-simplex back along a function that fixes the vertices `0, …, n` does
nothing. -/
theorem pull_of_forall_eq {n : ℕ} {f : ℕ → ℕ} (h : ∀ k ≤ n, f k = k)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) : pull n f s = s := by
  rw [pull]
  have : clamp n n f = id := by
    funext i
    apply Fin.ext
    have hi := Nat.lt_succ_iff.mp i.isLt
    rw [clamp_val, h i.val hi]
    exact min_eq_left hi
  rw [this, reindex_id]

/-- The function on the natural numbers that skips `i`: the vertices below `i` are fixed and
the others are shifted by one. -/
def skip (i : ℕ) : ℕ → ℕ := fun k => if k < i then k else k + 1

/-- The `i`-th face of a singular simplex is its pull-back along the function that skips
`i`. -/
theorem δ_eq_pull {n : ℕ} (i : Fin (n + 2))
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) :
    (TopCat.toSSet.obj (TopCat.of X)).δ i s = pull n (skip i.val) s := by
  rw [δ_eq_reindex, pull]
  congr 1
  funext j
  apply Fin.ext
  rw [clamp_val, skip]
  have hj := j.isLt
  by_cases h : j.val < i.val
  · rw [if_pos h, Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]
    simp only [Fin.val_castSucc]
    omega
  · rw [if_neg h, Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using Nat.le_of_not_lt h)]
    simp only [Fin.val_succ]
    omega

end SingularSimplex
