import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.DegeneracyLevels
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.SquareFibres

/-!
# Completeness along homotopy monomorphisms

A Segal space is complete if its objects form a homotopy monomorphism into its arrows that meets
every invertible arrow. So a Segal space with a homotopy monomorphism to a complete one is complete.

## Main results

* `RefinedNotions.isCompleteSegalSpace_of_diag`
* `RefinedNotions.isCompleteSegalSpace_of_diag_app`
-/

universe u

open CategoryTheory Simplicial Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat HigherCat.Bridge

namespace RefinedNotions

variable {X Y : SimplicialObject SSet.{u}}

/-- A Segal space is complete if its objects form a homotopy monomorphism into its arrows and every
invertible arrow is joined to an identity arrow by a path. -/
theorem isCompleteSegalSpace_of_diag (hX : IsSegalSpace X)
    (hσ : IsHomotopyPullback (𝟙 _) (𝟙 _) (X.σ (n := 0) 0) (X.σ (n := 0) 0))
    (h : ∀ e, IsInvertible X e → SSet.π₀.mk e ∈ Set.range (SSet.mapπ₀ (X.σ 0))) :
    IsCompleteSegalSpace X := by
  have := hX.1 0
  have := hX.1 1
  have := kanComplex_invSpace hX.1
  have := fibration_invSpace_ι hX.1
  have hι := isHomotopyPullback_diag_of_mono (invSpace X).ι
  refine ⟨hX, isWeakEquivalence_of_diag (isHomotopyPullback_diag_of_comp hι ?_) fun c => ?_⟩
  · rwa [toInvSpace_ι]
  · obtain ⟨e, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨x, hx⟩ := h e.1 (isInvertible_of_mem_invSpace e.2)
    refine ⟨x, mapπ₀_injective_of_diag hι ?_⟩
    rw [← SSet.mapπ₀_comp_apply, toInvSpace_ι, hx, SSet.mapπ₀_mk]
    rfl

/-- In a complete Segal space every invertible arrow is joined to an identity arrow by a path. -/
theorem π₀_mk_mem_range_mapπ₀_σ (hX : IsCompleteSegalSpace X) {e : (X _⦋1⦌) _⦋0⦌}
    (he : IsInvertible X e) : SSet.π₀.mk e ∈ Set.range (SSet.mapπ₀ (X.σ 0)) := by
  let e' : (invSpace X : SSet.{u}) _⦋0⦌ := ⟨e, (mem_invSpace_obj_zero_iff X e).2 he⟩
  obtain ⟨x, hx⟩ := hX.2.bijective_mapπ₀.2 (SSet.π₀.mk e')
  refine ⟨x, ?_⟩
  rw [← toInvSpace_ι, SSet.mapπ₀_comp_apply, hx, SSet.mapπ₀_mk]
  rfl

/-- A Segal space is complete if it has a map to a complete Segal space that is a homotopy
monomorphism on objects and on arrows. -/
theorem isCompleteSegalSpace_of_diag_app (hX : IsSegalSpace X) (hY : IsCompleteSegalSpace Y)
    (φ : X ⟶ Y) (h₀ : IsHomotopyPullback (𝟙 _) (𝟙 _) (φ.app (op ⦋0⦌)) (φ.app (op ⦋0⦌)))
    (h₁ : IsHomotopyPullback (𝟙 _) (𝟙 _) (φ.app (op ⦋1⦌)) (φ.app (op ⦋1⦌))) :
    IsCompleteSegalSpace X := by
  have := hX.1 0
  have := hX.1 1
  have := hY.1.1 0
  have := hY.1.1 1
  have w : X.σ 0 ≫ φ.app (op ⦋1⦌) = φ.app (op ⦋0⦌) ≫ Y.σ 0 := φ.naturality _
  have w' : X.δ 1 ≫ φ.app (op ⦋0⦌) = φ.app (op ⦋1⦌) ≫ Y.δ 1 := φ.naturality _
  have hd : Y.σ (n := 0) 0 ≫ Y.δ 1 = 𝟙 _ := Y.δ_comp_σ_succ (i := 0)
  refine isCompleteSegalSpace_of_diag hX (isHomotopyPullback_diag_of_comp h₁ ?_) fun e he => ?_
  · rw [w]
    exact isHomotopyPullback_diag_comp h₀ (isHomotopyPullback_diag_σ_zero hY)
  · obtain ⟨y, hy⟩ := π₀_mk_mem_range_mapπ₀_σ hY (he.map φ)
    rw [← SSet.mapπ₀_mk] at hy
    refine ⟨SSet.mapπ₀ (X.δ 1) (SSet.π₀.mk e), mapπ₀_injective_of_diag h₁ ?_⟩
    rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, w, ← Category.assoc, w', Category.assoc,
      SSet.mapπ₀_comp_apply, ← hy, ← SSet.mapπ₀_comp_apply, ← Category.assoc, hd, Category.id_comp]

end RefinedNotions
