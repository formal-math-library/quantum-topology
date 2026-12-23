import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ConnectiveOrthogonal

/-!
# Functions determined at points

A prestack is determined at a family of points if morphisms from connective sheaves to the structure
sheaf are equal as soon as their pullbacks along the points are.  This holds for connected classical
objects as the de Rham prestack of a smooth connected scheme, at a single point.

## Main definitions

* `SatakeTheory.Tori.unitSheaf Y`: the structure sheaf in the homotopy category;
* `SatakeTheory.Tori.IsDeterminedAt Y y`: `Y` is determined at the points `y i`.
-/

universe u

open CategoryTheory Opposite SSet DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k}

/-- The structure sheaf in the homotopy category. -/
def unitSheaf (Y : Prestack k) : qcohHo.obj (op Y) := hoObj (structureSheaf Y)

/-- The structure sheaf pulls back to the structure sheaf. -/
theorem sheafPullback_unitSheaf (f : Y ⟶ Z) : (sheafPullback f).obj (unitSheaf Z) = unitSheaf Y :=
  congrArg (hoObj (X := (QCoh Y : SSet.{u + 1}))) (show (underlyingPullback f).app _
    (structureSheaf Z) = structureSheaf Y from Subtype.ext (pullback_structureSheaf f))

/-- Morphisms from connective sheaves to the structure sheaf are determined by their pullbacks along
the given points. -/
def IsDeterminedAt (Y : Prestack k) {I : Type*} (y : I → (point k ⟶ Y)) : Prop :=
  ∀ N : qcohHo.obj (op Y), connectiveHo Y N → ∀ φ ψ : N ⟶ unitSheaf Y,
    (∀ i, (sheafPullback (y i)).map φ = (sheafPullback (y i)).map ψ) → φ = ψ

variable {I : Type*} {y : I → (point k ⟶ Y)}

/-- The structure sheaf may be replaced by an isomorphic sheaf. -/
theorem IsDeterminedAt.eq_of_iso (h : IsDeterminedAt Y y) {N O : qcohHo.obj (op Y)}
    (e : O ≅ unitSheaf Y) (hN : connectiveHo Y N) {φ ψ : N ⟶ O}
    (hφ : ∀ i, (sheafPullback (y i)).map φ = (sheafPullback (y i)).map ψ) : φ = ψ := by
  rw [← cancel_mono e.hom]
  exact h N hN _ _ fun i => by rw [Functor.map_comp, Functor.map_comp, hφ]

end SatakeTheory.Tori

end
