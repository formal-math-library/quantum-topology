import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RelativeHorn
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SpecialHorn

/-!
# Extending maps along invertible homotopies

In a quasicategory a map on a subcomplex extends if an invertible homotopy in either direction
joins it to the restriction of a map on the whole.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits

universe u

namespace SSet

variable {X T C' : SSet.{u}}

/-- An invertible homotopy is pointwise invertible as a map out of the cylinder. -/
theorem Homotopy.IsInvertible.isPointwiseInvertible {f g : C' ⟶ X} {H : Homotopy f g}
    (hH : H.IsInvertible) : IsPointwiseInvertible ((β_ _ _).hom ≫ H.h) := fun c ↦
  isEquivalenceEdge_of_edge_eq (e := H.track c) (by
    refine congrArg (H.h.app _) (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))
    ext k; fin_cases k <;> rfl) (hH c)

/-- The start of a homotopy as a map out of the cylinder. -/
theorem Homotopy.atTime_zero {f g : C' ⟶ X} (H : Homotopy f g) :
    atTime 0 C' ≫ (β_ _ _).hom ≫ H.h = f :=
  Eq.trans (SSet.hom_ext fun _ ↦ rfl) H.h₀

/-- The end of a homotopy as a map out of the cylinder. -/
theorem Homotopy.atTime_one {f g : C' ⟶ X} (H : Homotopy f g) :
    atTime 1 C' ≫ (β_ _ _).hom ≫ H.h = g :=
  Eq.trans (SSet.hom_ext fun _ ↦ rfl) H.h₁

variable [Quasicategory X] {C : T.Subcomplex} {f : (C : SSet.{u}) ⟶ X} {g : T ⟶ X}

/-- A map to which an invertible homotopy leads from one that extends also extends. -/
theorem exists_extension_of_homotopy_from (H : Homotopy (C.ι ≫ g) f) (hH : H.IsInvertible) :
    ∃ G : T ⟶ X, C.ι ≫ G = f :=
  let ⟨G, hG, _⟩ := exists_extension_of_homotopy_o hasEquivalenceHornFillers C f g _
    hH.isPointwiseInvertible H.atTime_zero H.atTime_one
  ⟨G, hG⟩

/-- A map from which an invertible homotopy leads to one that extends also extends. -/
theorem exists_extension_of_homotopy_to (H : Homotopy f (C.ι ≫ g)) (hH : H.IsInvertible) :
    ∃ G : T ⟶ X, C.ι ≫ G = f := by
  have hS : HasEquivalenceHornFillers X := hasEquivalenceHornFillers
  obtain ⟨G', hG', -, hr⟩ := hH.isPointwiseInvertible.exists_inverse_lift hS.lifts_from
    (terminal.from _) (terminal.hom_ext _ _)
  obtain ⟨G, hG, -⟩ := exists_extension_of_homotopy_o hS C f g (inverseSide G') hr
    ((atTime_inverseSide hG').1.trans H.atTime_one)
    ((atTime_inverseSide hG').2.trans H.atTime_zero)
  exact ⟨G, hG⟩

end SSet
