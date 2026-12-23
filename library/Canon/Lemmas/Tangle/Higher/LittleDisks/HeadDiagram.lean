import Canon.HigherCat.EnMonoidal
import Canon.Lemmas.HigherCat.ArrowFunctor
import Canon.Lemmas.HigherCat.CoherentExchange
import Canon.Lemmas.HigherCat.PrependIndex
import Canon.Lemmas.HigherCat.SplitIndex

/-!
# The monoidal directions of an iterated monoid

An `m`-fold iterated monoid in `(∞, k)`-categories is a diagram on the multi-indices of length
`m + k`.  With the last `k` indices fixed it is a diagram on those of length `m`, an `m`-fold monoid
of spaces.

## Main definitions and results

* `HigherCat.headDiagram C K`: the diagram with its last indices fixed.
* `HigherCat.isNUpleSegal_headDiagram`: it is Segal in its `m` directions.
-/

open CategoryTheory Opposite Simplicial
open CartesianMonoidalCategory (toUnit)

universe u

namespace HigherCat

variable {m k : ℕ}

/-- The first entries of a joined multi-index. -/
theorem joinIndex_comp_eval_castAdd (i : Fin m) :
    joinIndex m k ⋙ Pi.eval _ (Fin.castAdd k i) = CategoryTheory.Prod.fst _ _ ⋙ Pi.eval _ i :=
  (Functor.pi'_eval _ _).trans (Fin.addCases_left i)

/-- The last entries of a joined multi-index. -/
theorem joinIndex_comp_eval_natAdd (j : Fin k) :
    joinIndex m k ⋙ Pi.eval _ (Fin.natAdd m j) = CategoryTheory.Prod.snd _ _ ⋙ Pi.eval _ j :=
  (Functor.pi'_eval _ _).trans (Fin.addCases_right j)

/-- The first entries of the join of two multi-indices. -/
theorem joinIndex_obj_castAdd (P : Fin m → SimplexCategory) (K : Fin k → SimplexCategory)
    (i : Fin m) : (joinIndex m k).obj (P, K) (Fin.castAdd k i) = P i :=
  Functor.congr_obj (joinIndex_comp_eval_castAdd i) (P, K)

/-- The last entries of the join of two multi-indices. -/
theorem joinIndex_obj_natAdd (P : Fin m → SimplexCategory) (K : Fin k → SimplexCategory)
    (j : Fin k) : (joinIndex m k).obj (P, K) (Fin.natAdd m j) = K j :=
  Functor.congr_obj (joinIndex_comp_eval_natAdd j) (P, K)

/-- Inserting a simplex at a place of the first entries and then joining the last ones is inserting
it in the joined multi-index. -/
theorem sliceFunctor_comp_joinIndex (i : Fin m) (P : Fin m → SimplexCategory)
    (K : Fin k → SimplexCategory) :
    sliceFunctor i P ⋙ Prod.sectL _ K ⋙ joinIndex m k =
      sliceFunctor (Fin.castAdd k i) ((joinIndex m k).obj (P, K)) := by
  refine Functor.pi_ext _ _ fun j => ?_
  induction j using Fin.addCases with
  | left j =>
    rw [Functor.assoc, Functor.assoc, joinIndex_comp_eval_castAdd]
    change (if j = i then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj (P j)) =
      if Fin.castAdd k j = Fin.castAdd k i then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj ((joinIndex m k).obj (P, K) (Fin.castAdd k j))
    rw [joinIndex_obj_castAdd]
    simp only [Fin.castAdd_inj]
  | right j =>
    rw [Functor.assoc, Functor.assoc, joinIndex_comp_eval_natAdd]
    change (Functor.const SimplexCategory).obj (K j) =
      if Fin.natAdd m j = Fin.castAdd k i then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj ((joinIndex m k).obj (P, K) (Fin.natAdd m j))
    rw [if_neg fun h => ?_, joinIndex_obj_natAdd]
    have := congrArg Fin.val h
    simp at this
    omega

/-- A diagram on the multi-indices of length `m + k` with its last `k` indices fixed. -/
def headDiagram (C : NUpleSimplicialSpace.{u} (m + k)) (K : Fin k → SimplexCategory) :
    NUpleSimplicialSpace.{u} m :=
  (Prod.sectL _ K ⋙ joinIndex m k).op ⋙ C

/-- The diagram with fixed last indices is Segal when the diagram is Segal in its first
directions. -/
theorem isNUpleSegal_headDiagram {C : NUpleSimplicialSpace.{u} (m + k)}
    (h : ∀ (i : Fin m) (x : Fin (m + k) → SimplexCategory),
      IsSegalSpace (C.slice (Fin.castAdd k i) x)) (K : Fin k → SimplexCategory) :
    IsNUpleSegal (headDiagram C K) := fun i P => by
  have e : (headDiagram C K).slice i P = C.slice (Fin.castAdd k i) ((joinIndex m k).obj (P, K)) :=
    congrArg (fun F => Functor.op F ⋙ C) (sliceFunctor_comp_joinIndex i P K)
  exact e ▸ h i _

end HigherCat
