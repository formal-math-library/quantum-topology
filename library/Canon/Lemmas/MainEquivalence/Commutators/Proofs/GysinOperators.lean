import Canon.Lemmas.MainEquivalence.Commutators.Proofs.SpreadProducts
import Canon.Lemmas.MainEquivalence.Deformations.GysinMaps

/-!
# The diagonal of a curve, and Gysin maps of representations

Crystals on pairs of points of a curve restrict to the diagonal.  The class of the diagonal is a map
from the unit to a crystal `T` there, and its integral over the first point is one.  So a map over
one label has Gysin maps over two labels.

## Main definitions

* `SatakeTheory.MainEquivalence.IsDiagonalClass`: the class of the diagonal.
* `SatakeTheory.MainEquivalence.IsGysinOperator`: Gysin maps over two labels.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsStatement LanglandsSpectral
  AlgebraicGeometry SatakeTheory.Tori DerivedGeometry.Prestack
open Functor.LaxMonoidal Functor.OplaxMonoidal
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- Sheaves from the point, on a prestack. -/
abbrev constantColour (Y : Prestack k) : sheafColours (point k) ⥤ sheafColours Y :=
  colourPullback (toPoint Y)

theorem colourPullback_constantColour {Y Z : Prestack k} (f : Y ⟶ Z) (A : sheafColours (point k)) :
    (colourPullback f).obj ((constantColour Z).obj A) = (constantColour Y).obj A :=
  colourPullback_obj_comp (toPoint_ext _ _) A

section Diagonal

variable (X) in
/-- Restriction of crystals on pairs of points to the diagonal. -/
abbrev onDiagonal : sheafColours (tuplesDeRham X (Labels.{u} 1)) ⥤
    sheafColours (tuplesDeRham X (Labels.{u} 0)) :=
  colourPullback (tuplesDiagonal X fun _ => ⟨0⟩)

variable (X) in
/-- Crystals on a curve, at one of two points. -/
abbrev atPoint (i : Labels.{u} 1) : sheafColours (tuplesDeRham X (Labels.{u} 0)) ⥤
    sheafColours (tuplesDeRham X (Labels.{u} 1)) :=
  colourPullback (tuplesDiagonal X fun _ => i)

variable {T : sheafColours (tuplesDeRham X (Labels.{u} 1))} {H ℓ : sheafColours (point k)}

/-- **The class of the diagonal** is a map `τ` from the unit to a crystal `T` whose maps are seen on
the diagonal.  There `χ` is an isomorphism to a crystal `ℓ` from the point.  Let `h` be the
universal map to the homology `H` of the curve.  With the class `c` in `H`, the class of the
diagonal has integral one over the first point. -/
structure IsDiagonalClass (τ : 𝟙_ _ ⟶ T) (χ : T ⟶ (constantColour _).obj ℓ)
    (h : 𝟙_ _ ⟶ (constantColour (tuplesDeRham X (Labels.{u} 0))).obj H) (c : ℓ ⟶ H) : Prop where
  isUniversalArrowTo_id : (onDiagonal X).IsUniversalArrowTo (𝟙 ((onDiagonal X).obj T))
  isIso_onDiagonal : IsIso ((onDiagonal X).map χ)
  isUniversalArrowTo : (constantColour _).IsUniversalArrowTo h
  exists_integral : ∃ x : (constantColour (tuplesDeRham X (Labels.{u} 0))).obj H ⟶
    (constantColour _).obj ℓ, (constantColour _).map c ≫ x = 𝟙 _ ∧
      ε (atPoint X ⟨0⟩) ≫ (atPoint X ⟨0⟩).map h ≫ eqToHom ((colourPullback_constantColour _ H).trans
        (colourPullback_constantColour _ H).symm) ≫ (atPoint X ⟨1⟩).map x ≫
          eqToHom (colourPullback_constantColour _ ℓ) = τ ≫ χ

end Diagonal

variable {W : Prestack k}

variable (X W) in
/-- Restriction of sheaves for two labels to the diagonal. -/
abbrev atDiagonal : sheafColours (spreadPrestack X W (Labels.{u} 1)) ⥤
    sheafColours (spreadPrestack X W (Labels.{u} 0)) :=
  colourPullback (spreadDiagonal X W fun _ => ⟨0⟩)

omit [CharZero k] in
theorem spreadDiagonal_diagonal (i : Labels.{u} 1) :
    (spreadDiagonal X W fun _ : Labels.{u} 1 => (⟨0⟩ : Labels.{u} 0)) ≫
      (spreadDiagonal X W fun _ => i) = 𝟙 _ :=
  (spreadDiagonal_comp X W _ _).symm.trans ((congrArg (spreadDiagonal X W)
    (funext fun ⟨_⟩ => congrArg ULift.up (Subsingleton.elim (α := Fin 1) _ _))).trans
      (spreadDiagonal_id X W))

theorem atDiagonal_atLabel (i : Labels.{u} 1)
    (M : sheafColours (spreadPrestack X W (Labels.{u} 0))) :
    (atDiagonal X W).obj ((atLabel i).obj M) = M :=
  colourPullback_obj_eq_self (spreadDiagonal_diagonal i) M

variable {T : sheafColours (tuplesDeRham X (Labels.{u} 1))} {ℓ : sheafColours (point k)}
  (τ : 𝟙_ _ ⟶ T) (χ : T ⟶ (constantColour _).obj ℓ)

/-- **The Gysin map over two labels** of a map over one label. -/
def IsGysinOperator {M M' N : sheafColours (spreadPrestack X W (Labels.{u} 0))} (ω : M ⟶ M' ⊗ N)
    (θ : (atLabel (⟨1⟩ : Labels.{u} 1)).obj M ⟶ (atLabel (⟨1⟩ : Labels.{u} 1)).obj M' ⊗
      (atLabel (⟨0⟩ : Labels.{u} 1)).obj (N ⊗ (constantColour _).obj ℓ)) : Prop :=
  IsGysinMap (P := atLabel (⟨1⟩ : Labels.{u} 1)) (Δ := atDiagonal X W)
    (fun M => eqToHom (atDiagonal_atLabel _ M)) (ε _ ≫ (colourPullback (spreadProj X W _)).map τ)
    ((atDiagonal X W).map ((colourPullback (spreadProj X W _)).map χ) ≫
      eqToHom ((congrArg _ (colourPullback_constantColour _ ℓ)).trans
        (colourPullback_constantColour _ ℓ)))
    (eqToHom (atDiagonal_atLabel _ _)) ω θ

end SatakeTheory.MainEquivalence
