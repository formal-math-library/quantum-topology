/-
Pull-backs of the classes of singular cocycles.
-/
import Canon.AlgebraicGeometry.Moduli.IntersectionData
import Canon.Lemmas.RelativeCohomology.TriadCup
import Canon.Lemmas.SingularCohomology.Basic

/-!
# Pull-backs of classes of cocycles

The pull-back of the class of a cocycle is the class of the pulled back cocycle, so it vanishes
when the map goes into a set on which the cocycle vanishes.

## Main results

* `StableMappingClass.Moduli.pullback_of_mk`: the pull-back of the class of a cocycle.
* `StableMappingClass.Moduli.pullback_of_mk_eq_zero`: its vanishing.
-/

open AlgebraicTopology DirectSum Set

universe u

noncomputable section

namespace StableMappingClass.Moduli

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}

/-- The pull-back of the class of a cocycle is the class of its pull-back. -/
theorem pullback_of_mk (f : C(X, Y)) (φ : singularCocyclesB ℂ Y ℂ k) :
    ComplexCohomology.pullback f (ComplexCohomology.of k (Submodule.Quotient.mk φ)) =
      ComplexCohomology.of k (Submodule.Quotient.mk (singularCocycleMap ℂ ℂ k f φ)) :=
  singularCohomologyRingMap_of ℂ f k _

/-- A cocycle vanishing on a set pulls back to the class zero along a map into it. -/
theorem pullback_of_mk_eq_zero {A : Set Y} {T : singularCocyclesB ℂ Y ℂ k}
    (hT : IsVanishingOn T.1 A) {g : C(X, Y)} (hg : ∀ x, g x ∈ A) :
    ComplexCohomology.pullback g (ComplexCohomology.of k (Submodule.Quotient.mk T)) = 0 := by
  have h0 : singularCocycleMap ℂ ℂ k g T = 0 := Subtype.ext <| funext fun σ => hT _ fun t => by
    exact hg (SingularSimplex.toMap σ t)
  rw [pullback_of_mk, h0]
  exact map_zero (DirectSum.of (fun j => singularCohomologyB ℂ X ℂ j) k)

end StableMappingClass.Moduli
