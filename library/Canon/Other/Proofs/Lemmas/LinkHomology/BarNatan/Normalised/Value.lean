import Canon.Other.Proofs.Lemmas.Category.Mat.Linear
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.ChangeRing
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.ColourPairing
import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Normalised maps of formal complexes

Between formal brackets over the integers with colour cycles, a chain map of unit value has a
normalised class over the Gaussian integers: itself divided by its value. It depends on the map up
to homotopy and sign only, and composites of normalised classes are normalised where values
multiply.

## Main definitions

* `Canon.VirtualTangleDiagram.normalised`: the normalised class.

## Main results

* `Canon.VirtualTangleDiagram.normalised_neg`, `Canon.VirtualTangleDiagram.normalised_congr`;
* `Canon.VirtualTangleDiagram.normalised_comp`.
-/

noncomputable section

namespace Canon.VirtualTangleDiagram

open BarNatan CategoryTheory

attribute [local instance] Mat_.linear

variable {b : ℕ} {e : Fin b → Bool} {D D' D'' : VirtualTangleDiagram b} {hD : D.IsPlanar}
  {hD' : D'.IsPlanar} {hD'' : D''.IsPlanar}

variable (D hD) in
/-- The bracket over the Gaussian integers up to homotopy. -/
abbrev gaussianBracket : HomotopyCategory (Mat_ (UndottedCob GaussianInt b)) (ComplexShape.up ℤ) :=
  (HomotopyCategory.quotient _ _).obj (D.bracket GaussianInt hD)

/-- The class over the Gaussian integers of a chain map over the integers. -/
def gaussianClass (f : D.bracket ℤ hD ⟶ D'.bracket ℤ hD') :
    D.gaussianBracket hD ⟶ D'.gaussianBracket hD' :=
  (HomotopyCategory.quotient _ _).map (changeRingHom (Int.castRingHom GaussianInt) f)

/-- The class divided by the value; zero where the value is no unit. -/
def normalised (a : ColourCycle (D.bracket ℤ hD) e) (a' : ColourCycle (D'.bracket ℤ hD') e)
    (f : D.bracket ℤ hD ⟶ D'.bracket ℤ hD') : D.gaussianBracket hD ⟶ D'.gaussianBracket hD' :=
  Ring.inverse (colourPairing a a' f) • gaussianClass f

theorem gaussianClass_comp (f : D.bracket ℤ hD ⟶ D'.bracket ℤ hD')
    (g : D'.bracket ℤ hD' ⟶ D''.bracket ℤ hD'') :
    gaussianClass (f ≫ g) = gaussianClass f ≫ gaussianClass g := by
  show (HomotopyCategory.quotient _ _).map _ = _
  rw [changeRingHom_comp, Functor.map_comp]
  rfl

theorem gaussianClass_neg (f : D.bracket ℤ hD ⟶ D'.bracket ℤ hD') :
    gaussianClass (-f) = -gaussianClass f := by
  show (HomotopyCategory.quotient _ _).map _ = -_
  rw [changeRingHom_neg, Functor.map_neg]
  rfl

/-- Homotopic maps have one class. -/
theorem gaussianClass_eq_of_homotopy {f g : D.bracket ℤ hD ⟶ D'.bracket ℤ hD'}
    (h : Homotopy f g) : gaussianClass f = gaussianClass g :=
  HomotopyCategory.eq_of_homotopy _ _ (changeRingHomotopy _ h)

variable {a : ColourCycle (D.bracket ℤ hD) e} {a' : ColourCycle (D'.bracket ℤ hD') e}
  {a'' : ColourCycle (D''.bracket ℤ hD'') e}

/-- A sign does not matter. -/
theorem normalised_neg (f : D.bracket ℤ hD ⟶ D'.bracket ℤ hD') :
    normalised a a' (-f) = normalised a a' f := by
  have h := gaussianClass_neg f
  have hinv : Ring.inverse (-colourPairing a a' f) = -Ring.inverse (colourPairing a a' f) := by
    by_cases hu : IsUnit (colourPairing a a' f)
    · obtain ⟨u, hu⟩ := hu
      rw [← hu, ← Units.val_neg, Ring.inverse_unit, Ring.inverse_unit, inv_neg, Units.val_neg]
    · rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ (mt (IsUnit.neg_iff _).1
          hu), neg_zero]
  rw [normalised, normalised, map_neg, hinv, h, neg_smul, smul_neg, neg_neg]

/-- Maps homotopic up to sign have one normalised class. -/
theorem normalised_congr {f g : D.bracket ℤ hD ⟶ D'.bracket ℤ hD'}
    (h : Nonempty (Homotopy f g) ∨ Nonempty (Homotopy f (-g))) :
    normalised a a' f = normalised a a' g := by
  have key : ∀ {g}, Homotopy f g → normalised a a' f = normalised a a' g := fun {g} h => by
    rw [normalised, normalised, colourPairing_eq_of_homotopy a a' h, gaussianClass_eq_of_homotopy h]
  exact h.elim (fun ⟨h⟩ => key h) fun ⟨h⟩ => (key h).trans (normalised_neg g)

/-- Where values multiply, normalised classes compose. -/
theorem normalised_comp (f : D.bracket ℤ hD ⟶ D'.bracket ℤ hD')
    (g : D'.bracket ℤ hD' ⟶ D''.bracket ℤ hD'')
    (h : colourPairing a a'' (f ≫ g) = colourPairing a a' f * colourPairing a' a'' g) :
    normalised a a'' (f ≫ g) = normalised a a' f ≫ normalised a' a'' g := by
  rw [normalised, normalised, normalised, gaussianClass_comp, h, Ring.mul_inverse_rev,
      Linear.smul_comp,
    Linear.comp_smul, smul_smul, mul_comm]

end Canon.VirtualTangleDiagram

end
