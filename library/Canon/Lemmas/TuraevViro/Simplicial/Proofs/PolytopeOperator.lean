/-
The operators of the polytope decompositions of a triangulated cobordism.
-/
import Canon.Lemmas.TuraevViro.CellMoves.Operator
import Canon.Lemmas.TuraevViro.CylinderCells.IsCylinder
import Canon.Lemmas.TuraevViro.Simplicial.Proofs.CobordismOperator
import Canon.Lemmas.TuraevViro.Simplicial.Proofs.StateMatrix

/-!
# The state sum of a triangulated cobordism and its polytope decompositions

The polytope decompositions of Balsam and Kirillov are what their moves make of a triangulation.
The moves inside a cobordism keep the decompositions of its ends, and the operator.  So for all
these decompositions the matrix of the operator is the relative state sum of the triangulation.

## Main definitions

* `TuraevViro.DiscClosure.surfaceBasis`: the colourings of a triangulated closed surface as a basis
  of its state space.

## Main results

* `TuraevViro.RelativeComplex.isOperator_iff_toMatrix_eq`: the matrix of the operator of a polytope
  decomposition.
-/

universe w v u

noncomputable section

namespace TuraevViro

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat DefectTQFT StringNet

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})

/-- A square root of the global dimension is not zero. -/
theorem globalRoot_ne_zero : Dg.1 ≠ 0 := fun h =>
  PivotalCategoryB.categoryDim_out_ne_zero k (C := C) <| by
    rw [PivotalCategoryB.categoryDim, ← sq_eq_finsum_scalarDim_sq k Dg.2, h, zero_pow two_ne_zero]

variable [MonoidalPreadditive C] [MonoidalLinear k C] {J : Type} [Fintype J]
  (σ : J ≃ SimpleClass C) {n n' m : ℕ} {ι : Type} [IsEmpty ι]
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}

/-- The colourings of a triangulated closed surface are a basis of its state space. -/
def DiscClosure.surfaceBasis (S : DiscClosure K P v) :
    Module.Basis (ClassColouring k σ K) k (surfaceStateSpace k C S.toMap S.orientation S.base) :=
  (S.colouringBasis k σ isEmptyElim (fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2.1 i))
    (globalRoot_ne_zero k Dg)).map (S.spaceEquiv k isEmptyElim)

variable {S : DiscClosure K P v} {S' : DiscClosure K' P' v'} (R : RelativeComplex S S' L Q)

variable {r Dg} in
/-- **The state sum of a triangulated cobordism is the operator of its polytope decompositions**: a
linear map is the operator of a decomposition that the moves inside make of the triangulation
exactly when its matrix is the relative state sum of the triangulation. -/
theorem RelativeComplex.isOperator_iff_toMatrix_eq [DecidableEq (ClassColouring k σ K)]
    {W : CombinatorialCobordism S.toMap S'.toMap}
    (hW : Relation.EqvGen (fun W W' => W.IsErasure W' ∨ W.IsRenaming W') R.toCobordism W)
    {f : surfaceStateSpace k C S.toMap S.orientation S.base →ₗ[k]
      surfaceStateSpace k C S'.toMap S'.orientation S'.base} :
    W.IsOperator k ⟨r.1, r.2.1, r.2.2.1⟩ Dg f ↔
      LinearMap.toMatrix (S.surfaceBasis k r Dg σ) (S'.surfaceBasis k r Dg σ) f =
        relativeStateSum k (fun j => label k (σ j)) Finset.univ L (fun _ => Finset.univ) Qᶜ K
          (fun _ => Finset.univ) R.source K' (fun _ => Finset.univ) R.target := by
  have := Fintype.ofIsEmpty (α := ι)
  have key : R.toCobordism.IsOperator k ⟨r.1, r.2.1, r.2.2.1⟩ Dg f ↔
      W.IsOperator k ⟨r.1, r.2.1, r.2.2.1⟩ Dg f := by
    generalize R.toCobordism = W' at hW
    induction hW with
    | rel W W' h => exact h.elim (fun h => h.isOperator_iff) fun h => h.isOperator_iff k _ Dg
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hR : R.toCobordism.IsOperator k ⟨r.1, r.2.1, r.2.2.1⟩ Dg
      (CombinatorialCobordism.operatorOf R.restricts_toCobordism k ⟨r.1, r.2.1, r.2.2.1⟩ Dg) :=
    ⟨_, _, R.restricts_toCobordism, rfl⟩
  have hm : LinearMap.toMatrix (S.surfaceBasis k r Dg σ) (S'.surfaceBasis k r Dg σ)
      (CombinatorialCobordism.operatorOf R.restricts_toCobordism k ⟨r.1, r.2.1, r.2.2.1⟩ Dg) =
        relativeStateSum k (fun j => label k (σ j)) Finset.univ L (fun _ => Finset.univ) Qᶜ K
          (fun _ => Finset.univ) R.source K' (fun _ => Finset.univ) R.target := by
    rw [← R.toMatrix_map k σ isEmptyElim (r := r) (D := ⟨Dg.1, sq_eq_finsum_scalarDim_sq k Dg.2⟩)
      (fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2.1 i)) (globalRoot_ne_zero k Dg)]
    ext c₁ c₀
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    refine congrArg (fun z => (S'.colouringBasis k σ isEmptyElim (fun i =>
      ne_zero_of_sq_smul_id_eq_dim k (r.2.1 i)) (globalRoot_ne_zero k Dg)).repr z c₁)
        ((LinearEquiv.symm_apply_eq _).2 ?_)
    exact (LinearMap.congr_fun (R.spaceEquiv_comp_map k isEmptyElim r Dg) _).symm
  rw [← key, ← hm]
  exact ⟨fun h => congrArg _ (h.unique hR), fun h => (LinearMap.toMatrix _ _).injective h ▸ hR⟩

end TuraevViro
