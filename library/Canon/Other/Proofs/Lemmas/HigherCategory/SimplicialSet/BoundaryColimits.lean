import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Boundaries of simplices as colimits

A family of simplices with compatible faces is the family of faces of a map out of the boundary of
a simplex.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace Canon.BoundaryColimit

variable {n : ℕ} {X : SSet.{u}}

/-- The boundary of a simplex is the union of its faces, two meeting in a face of
codimension two. -/
lemma multicoequalizerDiagram (n : ℕ) :
    SSet.Subcomplex.MulticoequalizerDiagram (∂Δ[n] : SSet.Subcomplex Δ[n])
      (fun j : Fin (n + 1) ↦ SSet.stdSimplex.face {j}ᶜ)
      (fun j k ↦ SSet.stdSimplex.face {j, k}ᶜ) where
  iSup_eq := by rw [SSet.boundary_eq_iSup]
  eq_inf j k := by
    rw [SSet.stdSimplex.face_inter_face]
    congr
    aesop

/-- Compatible faces glue to a map out of the boundary of a simplex. -/
theorem exists_desc (f : Fin (n + 3) → ((Δ[n + 1] : SSet.{u}) ⟶ X))
    (hf : ∀ (j k : Fin (n + 3)) (hjk : j < k),
      SSet.stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ f j =
      SSet.stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ f k) :
    ∃ φ : (∂Δ[n + 2] : SSet.{u}) ⟶ X, ∀ j, SSet.boundary.ι j ≫ φ = f j := by
  let c : Multicofork ((multicoequalizerDiagram (n + 2)).multispanIndex.toLinearOrder.map
      SSet.Subcomplex.toSSetFunctor) :=
    Multicofork.ofπ _ X (fun j ↦ (SSet.stdSimplex.faceSingletonComplIso j).inv ≫ f j) (by
      rintro ⟨⟨a, b⟩, hab : a < b⟩
      exact ((SSet.stdSimplex.homOfLE_faceSingletonComplIso_inv_eq_facePairComplIso_inv_δ_pred_assoc
          _ _ hab (f a)).trans (congrArg (_ ≫ ·) (hf a b hab))).trans
        (SSet.stdSimplex.homOfLE_faceSingletonComplIso_inv_eq_facePairComplIso_inv_δ_castPred_assoc
          _ _ hab (f b)).symm)
  refine ⟨(multicoequalizerDiagram (n + 2)).isColimit'.desc c, fun j ↦ ?_⟩
  refine (cancel_epi (SSet.stdSimplex.faceSingletonComplIso j).inv).1 ?_
  exact (SSet.boundary.faceSingletonComplIso_inv_ι_assoc j _).trans
    ((multicoequalizerDiagram (n + 2)).isColimit'.fac c (.right j))

/-- Two points glue to a map out of the boundary of the interval. -/
theorem exists_desc_one (f : Fin 2 → ((Δ[0] : SSet.{u}) ⟶ X)) :
    ∃ φ : (∂Δ[1] : SSet.{u}) ⟶ X, ∀ j, SSet.boundary.ι j ≫ φ = f j := by
  let c : Multicofork ((multicoequalizerDiagram 1).multispanIndex.toLinearOrder.map
      SSet.Subcomplex.toSSetFunctor) :=
    Multicofork.ofπ _ X (fun j ↦ (SSet.stdSimplex.faceSingletonComplIso j).inv ≫ f j) (by
      rintro ⟨⟨a, b⟩, hab : a < b⟩
      have h : IsInitial (SSet.Subcomplex.toSSet
          (SSet.stdSimplex.face ({a, b}ᶜ : Finset (Fin 2)) :
            SSet.Subcomplex (Δ[1] : SSet.{u}))) := by
        rw [show ({a, b}ᶜ : Finset (Fin 2)) = ∅ by revert hab; revert a b; decide,
          SSet.stdSimplex.face_empty]
        exact SSet.Subcomplex.isInitialBot
      exact h.hom_ext _ _)
  refine ⟨(multicoequalizerDiagram 1).isColimit'.desc c, fun j ↦ ?_⟩
  refine (cancel_epi (SSet.stdSimplex.faceSingletonComplIso j).inv).1 ?_
  exact (SSet.boundary.faceSingletonComplIso_inv_ι_assoc j _).trans
    ((multicoequalizerDiagram 1).isColimit'.fac c (.right j))

end Canon.BoundaryColimit
