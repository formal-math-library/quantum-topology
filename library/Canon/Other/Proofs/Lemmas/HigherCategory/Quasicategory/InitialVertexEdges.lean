import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSet.BoundaryColimits
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveCocone

/-!
# Edges out of an initial vertex

Every boundary of a triangle starting at an initial vertex is filled, so any two edges from an
initial vertex to the same vertex differ by a triangle and edges between initial vertices are
equivalences.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace SSet

variable {X : SSet.{u}}

/-- Every boundary of a triangle starting at an initial vertex is filled. -/
theorem exists_compStruct_of_isInitialVertex {a b c : X _⦋0⦌} (ha : IsInitialVertex_o a)
    (e : Edge a b) (g : Edge b c) (e' : Edge a c) : Nonempty (Edge.CompStruct e g e') := by
  obtain ⟨φ, hφ⟩ := Canon.BoundaryColimit.exists_desc (n := 0)
    ![yonedaEquiv.symm g.edge, yonedaEquiv.symm e'.edge, yonedaEquiv.symm e.edge]
    fun j k hjk ↦ by
      fin_cases j <;> fin_cases k <;> simp at hjk <;>
        refine (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (Eq.trans ?_
          (stdSimplex.δ_comp_yonedaEquiv_symm _ _).symm) <;> apply congrArg yonedaEquiv.symm
      · exact g.tgt_eq.trans e'.tgt_eq.symm
      · exact g.src_eq.trans e.tgt_eq.symm
      · exact e'.src_eq.trans e.src_eq.symm
  have h0 : φ.app _ (boundaryVertexZero 1) = a := by
    have hv : boundaryVertexZero 1 =
        (boundary.ι (2 : Fin 3)).app _ (stdSimplex.obj₀Equiv.symm 0) :=
      Subtype.ext (stdSimplex.obj₀Equiv.injective rfl)
    rw [hv]
    refine (ConcreteCategory.congr_hom (congr_app (hφ 2) _) _).trans ?_
    change X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e.edge = a
    refine Eq.trans (congrArg (fun f ↦ X.map f.op e.edge)
      (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 by decide)) e.src_eq
  obtain ⟨σ, hσ⟩ := ha 1 φ h0
  have face : ∀ i : Fin 3, X.δ i (yonedaEquiv σ) = yonedaEquiv (boundary.ι i ≫ φ) := fun i ↦ by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← hσ, boundary.ι_ι_assoc]
  exact ⟨Edge.CompStruct.mk (yonedaEquiv σ)
    ((face 2).trans ((congrArg yonedaEquiv (hφ 2)).trans (Equiv.apply_symm_apply _ _)))
    ((face 0).trans ((congrArg yonedaEquiv (hφ 0)).trans (Equiv.apply_symm_apply _ _)))
    ((face 1).trans ((congrArg yonedaEquiv (hφ 1)).trans (Equiv.apply_symm_apply _ _)))⟩

/-- Two edges out of an initial vertex to one vertex span a triangle with an identity. -/
theorem nonempty_compStruct_of_isInitialVertex {a b : X _⦋0⦌} (ha : IsInitialVertex_o a)
    (e e' : Edge a b) : Nonempty (Edge.CompStruct e (Edge.id b) e') :=
  exists_compStruct_of_isInitialVertex ha e _ e'

/-- An edge between initial vertices is an equivalence. -/
theorem isEquivalenceEdge_of_isInitialVertex {a b : X _⦋0⦌} (ha : IsInitialVertex_o a)
    (hb : IsInitialVertex_o b) (e : Edge a b) : IsEquivalenceEdge_o e := by
  obtain ⟨g⟩ := NerveCocone.edge_of_isInitialVertex hb a
  obtain ⟨h⟩ := exists_compStruct_of_isInitialVertex ha e g (Edge.id a)
  obtain ⟨h'⟩ := exists_compStruct_of_isInitialVertex hb g e (Edge.id b)
  exact ⟨{ inv := g, homInvId := h, invHomId := h' }⟩

end SSet
