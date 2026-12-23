/-
Closed stratified manifolds as bordisms without ends.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.DisjointUnion
import Canon.Lemmas.OrientedStratified.Interior

/-!
# Closed stratified manifolds as bordisms

A compact stratified manifold without boundary is a bordism from nothing to nothing.

## Main definition

* `OrientedStratified.Stratification.toBord`
-/

open Set SignedModel
open scoped Manifold

noncomputable section

universe u

namespace OrientedStratified.Stratification

variable {n : ℕ}

theorem interior_toHalf {X : Type u} [TopologicalSpace X] (S : Stratification fullSpace n X) :
    S.toHalf.interior = univ :=
  eq_univ_of_forall S.mem_interior_toHalf

/-- A manifold without boundary is neat. -/
theorem neatAt_toHalf {X : Type u} [TopologicalSpace X] (S : Stratification fullSpace n X) (x : X) :
    S.toHalf.NeatAt x := fun j hx => by
  obtain ⟨e, he, hxe⟩ := (S.strataAtlas j).exists_mem_source ⟨x, hx⟩
  refine iff_of_true ⟨e ≫ₕ interiorChange j, MaximalAtlas.trans_mem_push _ _
    (interiorChange_source j) (toHalf_mem_smoothGroupoid j) he,
    ⟨hxe, by rw [interiorChange_source]; trivial⟩, ?_⟩ (S.mem_interior_toHalf x)
  exact (isSmoothChangeAt_interiorChange j _).1.1 (by simp [fullSpace])

/-- A compact stratified manifold without boundary as a bordism from nothing to nothing. -/
def toBord {X : Type} [TopologicalSpace X] [CompactSpace X] (S : Stratification fullSpace (n + 1) X)
    (hS : S.IsFrontierFinite univ) : Bord (Closed.empty.{0} n) (Closed.empty.{0} n) where
  carrier := X
  t2Space := S.t2Space
  secondCountableTopology := S.secondCountableTopology
  strat := S.toHalf
  interior_isFrontierFinite := by rwa [interior_toHalf]
  neat j x := S.neatAt_toHalf x.1 j x.2
  meets_interior := by
    rintro _ ⟨j, x, hx, rfl⟩
    exact ⟨x, mem_connectedComponentIn hx, S.mem_interior_toHalf x⟩
  boundary_isFrontierFinite :=
    ⟨fun _ hA => absurd hA fun ⟨_, x, hx, _⟩ => hx.2 (S.mem_interior_toHalf x),
      finite_empty.subset fun _ ⟨_, x, hx, _⟩ => absurd (S.mem_interior_toHalf x) hx.2⟩
  inCollar := ⟨fun p => p.1.elim, fun p => p.1.elim, fun p => p.1.elim⟩
  outCollar := ⟨fun p => p.1.elim, fun p => p.1.elim, fun p => p.1.elim⟩
  disjoint_range := disjoint_left.2 fun _ ⟨p, _⟩ => p.1.elim
  boundary_eq := by
    ext x
    exact iff_of_false (fun h => h (S.mem_interior_toHalf x))
      (fun h => h.elim (fun ⟨y, _⟩ => y.elim) fun ⟨y, _⟩ => y.elim)

end OrientedStratified.Stratification
