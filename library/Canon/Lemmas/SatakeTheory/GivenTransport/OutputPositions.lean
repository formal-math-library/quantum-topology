import Canon.Lemmas.LanglandsTheory.Family.PartValueFamilies
import Canon.Lemmas.LanglandsTheory.Hecke.LeafParts

/-!
# The positions of an output and of its inputs

The map of parts from an output at the start of an operator to one of its inputs is, on positions,
the projection to a point, and the map to the output at the end sends all points to one.

## Main results

* `SatakeTheory.partsPositions_leafHom`, `SatakeTheory.partsPositions_pushHom`
-/

universe w

open CategoryTheory Simplicial SSet InfinityCat LanglandsSpectral LanglandsTheory
open LanglandsTheory.Hecke (leafPart leafHom leafHom_rho card_leaves_eq_one map_pushHom_apply)

noncomputable section

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {σ : ComposableArrows O 1}
  (c : Fin (π.obj (σ.obj 1)).card)

/-- An edge of pointed sets read between other names of its end. -/
theorem mk₁_eq_of_comp_eqToHom {a b b' : FinPtd.{w}} {φ : a ⟶ b} {ψ : a ⟶ b'} (e : b = b')
    (h : φ ≫ eqToHom e = ψ) : ComposableArrows.mk₁ φ = ComposableArrows.mk₁ ψ := by
  subst e h
  rw [eqToHom_refl, Category.comp_id]

/-- Going to one input is the projection to it. -/
theorem partsPositions_leafHom (i : Fin (startPart (π := π) c).leaves.card) :
    partsPositions (partEdge (leafHom c i)) = SSet.yonedaEquiv.symm (NFin.rho.{w} _ i).edge := by
  rw [Equiv.eq_symm_apply, yonedaEquiv_partsPositions]
  exact mk₁_eq_of_comp_eqToHom _ (leafHom_rho c i)

/-- Going to the output sends all inputs to one position. -/
theorem pushHom_fold : (SubOperation.toFinPtd σ).map (pushHom c) ≫
    eqToHom (congrArg FinPtd.of.{w} (card_leaves_eq_one (endPart (π := π) c) rfl)) =
      FinPtd.fold.{w} _ :=
  funext fun i => map_pushHom_apply c i

/-- Going to the output is the map of the tensor product. -/
theorem partsPositions_pushHom :
    partsPositions (partEdge (pushHom c)) =
      SSet.yonedaEquiv.symm (NFin.fold.{w} (startPart (π := π) c).leaves.card).edge := by
  rw [Equiv.eq_symm_apply, yonedaEquiv_partsPositions]
  exact mk₁_eq_of_comp_eqToHom _ (pushHom_fold c)

/-- A part with one position has the pointed set with one point. -/
theorem positionsVertex_of_card (x : SubOperation π σ) (h : x.leaves.card = 1) :
    positionsVertex x = NFin.pt.{w} 1 := by
  rw [positionsVertex_eq]
  exact congrArg (fun n => nerveEquiv.symm (FinPtd.of n)) h

end SatakeTheory

end
