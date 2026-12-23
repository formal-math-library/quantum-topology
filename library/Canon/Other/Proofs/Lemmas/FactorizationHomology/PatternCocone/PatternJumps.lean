import Canon.Other.Proofs.Lemmas.Category.Pattern.JumpTwoPoints
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternValue

/-!
# The jumps of an algebra of a gluing pattern

When the copies of the coend algebra in an algebra are exchanged by the crossings of the pattern,
their jumps satisfy the laws which make the values of families of points functorial.

## Main results

* `Canon.GluingPattern.jumpsExchange_jumpIso`
-/

open CategoryTheory Limits MonoidalCategory MonObj

noncomputable section

namespace Canon.GluingPattern

open CoendAlgebra

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [IsLocallyFinitelyPresentable.{v} C] [∀ X : C, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
  {F : CoendAlgebra C} {a : Mon C} {n : ℕ} {P : GluingPattern n} {e : Fin n → (F.toMon ⟶ a)}
  (hd : ∀ x : C, IsFinitelyPresentable.{v} x → Nonempty (HasLeftDual x))

/-- The jumps of exchanged copies of the coend algebra exchange. -/
theorem jumpsExchange_jumpIso
    (he : ∀ i j, i < j → ∃ X, P.IsCrossing F i j X ∧
      ((e j).hom ⊗ₘ (e i).hom) ≫ μ[a.X] = X ≫ ((e i).hom ⊗ₘ (e j).hom) ≫ μ[a.X]) :
    P.JumpsExchange fun p => jumpIso (e p) hd where
  two _ _ hpq := fun x y => jumpIso_two_points he hd hpq x y
  one p := fun x y => jumpIso_two_points_same hd p x y

end Canon.GluingPattern

end
