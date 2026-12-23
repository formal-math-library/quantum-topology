/-
The terms of the Levin-Wen model with boundary are orthogonal projectors.
-/
import Canon.Lemmas.FurtherNotions.GappedBoundary.BoundaryDimension
import Canon.Lemmas.StringNet.GappedBoundary.AdjointTerm
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# The terms are orthogonal projectors

For a unitary fusion category `C` with its spherical structure of positive dimensions and an
indecomposable unitary module category `M` the terms of the model are orthogonal projectors of the
Hilbert space of the model and the Hamiltonian is Hermitian.
-/

universe v u v₂ u₂

noncomputable section

namespace StringNet.SurfaceLattice

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] [IsSpherical C] [DaggerCategory C] [IsCStarFusion C] {M : Type u₂}
  [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M]
  [IsCStarModuleCategory C M] [IsSemisimple M] [Finite (SimpleClass M)]
  (hdim : ∀ X : C, Simple X → ∃ r : ℝ, 0 < r ∧ PivotalCategoryB.dim X = (r : ℂ) • 𝟙 (𝟙_ C))
  (hM : IsIndecomposableModuleCategory C M) {V W E : Type*} (L : SurfaceLattice V W E)

include hdim hM

/-- **Every term of the model is an orthogonal projector.** -/
theorem isSymmetricProjection_term (i : V ⊕ W ⊕ L.Plaquette) :
    (L.term ℂ C M i).IsSymmetricProjection := by
  classical
  have := L.finite_edge
  have := L.finite_boundaryVertex
  have := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ := Fintype.ofFinite (SimpleClass C)
  let _ := Fintype.ofFinite (SimpleClass M)
  let _ := Fintype.ofFinite E
  let _ := Fintype.ofFinite W
  have hpos := scalarDim_pos_of_dim_eq hdim
  obtain ⟨Θ, hΘ⟩ := exists_moduleTrace_pos hpos hM
  exact ⟨isIdempotentElem_term i, L.isAdjoint_term hdim
    (FurtherNotions.GappedBoundary.exists_tr_id_eq_mul_sqrt hpos hM fun m => hΘ m.out inferInstance) i⟩

/-- **The Hamiltonian is Hermitian.** -/
theorem isSymmetric_hamiltonian : (L.hamiltonian ℂ C M).IsSymmetric := by
  have := L.finite_vertex
  have := L.finite_boundaryVertex
  let _ := Fintype.ofFinite (V ⊕ W ⊕ L.Plaquette)
  rw [hamiltonian, finsum_eq_sum_of_fintype]
  exact LinearMap.isSymmetric_sum _ fun i _ =>
    LinearMap.IsSymmetric.one.sub (isSymmetricProjection_term hdim hM L i).isSymmetric

end StringNet.SurfaceLattice
