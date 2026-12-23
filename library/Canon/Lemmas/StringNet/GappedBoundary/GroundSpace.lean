/-
The ground space of the Levin-Wen model with boundary, and the regular boundary.
-/
import Canon.Lemmas.StringNet.GappedBoundary.PlaquetteTerm
import Canon.Lemmas.StringNet.GroundStates

/-!
# The ground space and the regular boundary

* `StringNet.SurfaceLattice.mem_ker_hamiltonian_iff`: the ground space is the space of the states
  that every term fixes.
* `StringNet.boundarySplitCorner_self_both`, `StringNet.boundaryMergeCorner_self_both`: on the
  regular boundary `M = C` a loop acts at a boundary vertex as at a bulk vertex whose legs are the
  bulk edge and the two boundary edges.
-/

universe w v u v₂ u₂

noncomputable section

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

namespace SurfaceLattice

section Ground

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [IsModuleCategory k C M] [IsSemisimple M]
  {V W E : Type*} {L : SurfaceLattice V W E} [Finite (SimpleClass M)]

/-- **The ground space** is the space of the states that every term fixes. -/
theorem mem_ker_hamiltonian_iff (ψ : L.Space k C M) :
    ψ ∈ LinearMap.ker (L.hamiltonian k C M) ↔ ∀ i, L.term k C M i ψ = ψ := by
  classical
  have := L.finite_vertex
  have := L.finite_boundaryVertex
  have := L.finite_edge
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype (SimpleClass M) := Fintype.ofFinite _
  let _ : Fintype W := Fintype.ofFinite _
  let _ : Fintype E := Fintype.ofFinite _
  let _ : Fintype (V ⊕ W ⊕ L.Plaquette) := Fintype.ofFinite _
  rw [hamiltonian, finsum_eq_sum_of_fintype, LinearMap.ker_sum_eq_iInf_ker]
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker, Finset.mem_univ, true_imp_iff,
      LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    exact forall_congr' fun i => eq_comm
  · exact fun i _ => (isIdempotentElem_term i).one_sub
  · exact fun i _ j _ =>
      ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (commute_term i j)))

end Ground

end SurfaceLattice

section Regular

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

attribute [local instance] MonoidalCategory.selfLeftAction

variable [ActionLinear k C C] (s x m n : C)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [ActionLinear k C C] in
/-- A spin of the regular boundary is a bulk spin. -/
theorem boundarySpin_self (split : Bool) :
    boundarySpin (M := C) k split x m n =
      bulkSpin k split (bif split then m else n) x (bif split then n else m) := by
  cases split <;> rfl

/-- At the left of the bulk edge of a splitting vertex of the regular boundary. -/
theorem boundarySplitCorner_self_left :
    boundarySplitCorner (M := C) k s x m n .left true false =
      splitCorner k s m x n .left .left .away := rfl

/-- At the right of the bulk edge of a splitting vertex of the regular boundary. -/
theorem boundarySplitCorner_self_right :
    boundarySplitCorner (M := C) k s x m n .right false true =
      splitCorner k s m x n .away .right .left := rfl

/-- On both sides of the bulk edge of a splitting vertex of the regular boundary. -/
theorem boundarySplitCorner_self_both :
    boundarySplitCorner (M := C) k s x m n .both true true =
      splitCorner k s m x n .left .both .left := rfl

omit [PivotalCategoryB C] in
/-- At the left of the bulk edge of a merging vertex of the regular boundary. -/
theorem boundaryMergeCorner_self_left :
    boundaryMergeCorner (M := C) k s x m n .left false true =
      mergeCorner k s n x m .left .left .away := rfl

omit [PivotalCategoryB C] in
/-- At the right of the bulk edge of a merging vertex of the regular boundary. -/
theorem boundaryMergeCorner_self_right :
    boundaryMergeCorner (M := C) k s x m n .right true false =
      mergeCorner k s n x m .away .right .left := rfl

omit [PivotalCategoryB C] in
/-- On both sides of the bulk edge of a merging vertex of the regular boundary. -/
theorem boundaryMergeCorner_self_both :
    boundaryMergeCorner (M := C) k s x m n .both true true =
      mergeCorner k s n x m .left .both .left := rfl

variable {x' m' n' : C}

/-- **On the regular boundary a loop acts at a boundary vertex as at a bulk vertex**, here on the
left of the bulk edge of a vertex it leaves. -/
theorem boundaryLoopMap_self_left (r : (x' ⟶ pulled .left s x) × (pulled .left s x ⟶ x'))
    (r₁ : (m' ⟶ pulled .left s m) × (pulled .left s m ⟶ m'))
    (r₂ : (n' ⟶ pulled .away s n) × (pulled .away s n ⟶ n')) :
    boundaryLoopMap (M := C) k true s .left true false r r₁ r₂ =
      bulkLoopMap k true s .left .left .away r₁ r r₂ := rfl

/-- The same on the right of the bulk edge. -/
theorem boundaryLoopMap_self_right (r : (x' ⟶ pulled .right s x) × (pulled .right s x ⟶ x'))
    (r₁ : (m' ⟶ pulled .away s m) × (pulled .away s m ⟶ m'))
    (r₂ : (n' ⟶ pulled .left s n) × (pulled .left s n ⟶ n')) :
    boundaryLoopMap (M := C) k true s .right false true r r₁ r₂ =
      bulkLoopMap k true s .away .right .left r₁ r r₂ := rfl

/-- The same on both sides of the bulk edge. -/
theorem boundaryLoopMap_self_both (r : (x' ⟶ pulled .both s x) × (pulled .both s x ⟶ x'))
    (r₁ : (m' ⟶ pulled .left s m) × (pulled .left s m ⟶ m'))
    (r₂ : (n' ⟶ pulled .left s n) × (pulled .left s n ⟶ n')) :
    boundaryLoopMap (M := C) k true s .both true true r r₁ r₂ =
      bulkLoopMap k true s .left .both .left r₁ r r₂ := rfl

/-- The same at a vertex that the bulk edge comes into, on its left. -/
theorem boundaryLoopMap_self_left_merge (r : (x' ⟶ pulled .left s x) × (pulled .left s x ⟶ x'))
    (r₁ : (m' ⟶ pulled .away s m) × (pulled .away s m ⟶ m'))
    (r₂ : (n' ⟶ pulled .left s n) × (pulled .left s n ⟶ n')) :
    boundaryLoopMap (M := C) k false s .left false true r r₁ r₂ =
      bulkLoopMap k false s .left .left .away r₂ r r₁ := rfl

/-- The same at a vertex that the bulk edge comes into, on its right. -/
theorem boundaryLoopMap_self_right_merge
    (r : (x' ⟶ pulled .right s x) × (pulled .right s x ⟶ x'))
    (r₁ : (m' ⟶ pulled .left s m) × (pulled .left s m ⟶ m'))
    (r₂ : (n' ⟶ pulled .away s n) × (pulled .away s n ⟶ n')) :
    boundaryLoopMap (M := C) k false s .right true false r r₁ r₂ =
      bulkLoopMap k false s .away .right .left r₂ r r₁ := rfl

/-- The same at a vertex that the bulk edge comes into, on both of its sides. -/
theorem boundaryLoopMap_self_both_merge (r : (x' ⟶ pulled .both s x) × (pulled .both s x ⟶ x'))
    (r₁ : (m' ⟶ pulled .left s m) × (pulled .left s m ⟶ m'))
    (r₂ : (n' ⟶ pulled .left s n) × (pulled .left s n ⟶ n')) :
    boundaryLoopMap (M := C) k false s .both true true r r₁ r₂ =
      bulkLoopMap k false s .left .both .left r₂ r r₁ := rfl

end Regular

end StringNet
