import Canon.Other.Proofs.HigherCategory.FactorizationHomology.DiscsOver
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.SmallSimplices

/-!
# Discs landing in an open subset

In the space of framed embeddings of discs into a framed manifold, the families whose discs, or
whose centres, land in a given subset form simplicial subsets.

## Main definitions

* `Canon.FramedEmbeddingFamily.space`: the space of framed embeddings of `k` discs;
* `Canon.FramedEmbeddingFamily.landing`: the families with all discs in a subset;
* `Canon.FramedEmbeddingFamily.centresIn`: those with all centres in a subset.
-/

open CategoryTheory Opposite Set Simplicial

namespace Canon.FramedEmbeddingFamily

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : FramedSubmanifold n E) (k : ℕ)

/-- The simplicial set of framed embeddings of `k` discs into `M`. -/
noncomputable def space : SSet.{0} where
  obj L := FramedEmbeddingFamily M k L.unop.len
  map u := ↾fun j ↦ j.comap (TopologicalSimplex.map u.unop)
  map_id _ := ConcreteCategory.hom_ext _ _ fun j ↦ by
    change j.comap _ = j
    rw [unop_id, TopologicalSimplex.map_id]
    rfl
  map_comp u v := ConcreteCategory.hom_ext _ _ fun j ↦ by
    change j.comap _ = (j.comap _).comap _
    rw [unop_comp, TopologicalSimplex.map_comp]
    rfl

/-- The centre of a disc. -/
def centre (n : ℕ) : Disc n := ⟨0, Metric.mem_ball_self one_pos⟩

/-- The families with all discs in `V`. -/
def landing (V : Set M.carrier) : (space M k).Subcomplex where
  obj L := {j | ∀ i x (s : TopologicalSimplex L.unop.len),
    (j : FramedEmbeddingFamily M k L.unop.len).toFun i x s ∈ V}
  map u _ hj i x s := hj i x (TopologicalSimplex.map u.unop s)

/-- The families with all centres in `V`. -/
def centresIn (V : Set M.carrier) : (space M k).Subcomplex where
  obj L := {j | ∀ i (s : TopologicalSimplex L.unop.len),
    (j : FramedEmbeddingFamily M k L.unop.len).toFun i (centre n) s ∈ V}
  map u _ hj i s := hj i (TopologicalSimplex.map u.unop s)

variable {M k} {V W : Set M.carrier}

theorem landing_le_centresIn : landing M k V ≤ centresIn M k V :=
  fun _ _ hj i s ↦ hj i _ s

theorem landing_mono (h : V ⊆ W) : landing M k V ≤ landing M k W :=
  fun _ _ hj i x s ↦ h (hj i x s)

theorem centresIn_mono (h : V ⊆ W) : centresIn M k V ≤ centresIn M k W :=
  fun _ _ hj i s ↦ h (hj i s)

end Canon.FramedEmbeddingFamily
