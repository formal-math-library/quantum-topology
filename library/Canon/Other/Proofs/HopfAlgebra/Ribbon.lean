import Canon.Other.Proofs.Lemmas.HopfAlgebra.Quasitriangular
import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-!
# Ribbon elements and pivotal elements

Ribbon elements of quasitriangular Hopf algebras, pivotal elements, and the balanced element
`u v⁻¹` of a ribbon element.
-/

open scoped TensorProduct
open Coalgebra HopfAlgebra

namespace Canon

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- A pivotal element: a group-like element `g` whose conjugation is the square of the antipode,
`g x = S²(x) g`.




-/
structure IsPivotalElement (k : Type*) {H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
    (g : H) : Prop where
  isGroupLikeElem : IsGroupLikeElem k g
  mul_eq : ∀ x : H, g * x = antipode k (antipode k x) * g

/-- A ribbon element for a universal R-matrix `R`: a central `v` with `v² = u S(u)`, `S(v) = v`,
`ε(v) = 1` and `R₂₁ R Δ(v) = v ⊗ v`.



-/
structure IsRibbonElement (R : H ⊗[k] H) (v : H) : Prop where
  isUniversalRMatrix : IsUniversalRMatrix R
  mem_center : ∀ x : H, v * x = x * v
  mul_self : v * v = drinfeldElement R * antipode k (drinfeldElement R)
  antipode_eq : antipode k v = v
  counit_eq : counit (R := k) v = 1
  monodromy_mul_comul : monodromy R * comul v = v ⊗ₜ[k] v

namespace IsRibbonElement

variable {R : H ⊗[k] H} {v : H}

/-- A ribbon element is invertible. -/
theorem isUnit (hv : IsRibbonElement R v) : IsUnit v := by
  obtain ⟨u, hu⟩ := hv.isUniversalRMatrix.isUnit_drinfeldElement
  have hSu : IsUnit (antipode k (u : H)) :=
    ⟨⟨antipode k (u : H), antipode k ((u⁻¹ : Hˣ) : H),
      by rw [← antipode_mul_antidistrib, Units.inv_mul, antipode_one],
      by rw [← antipode_mul_antidistrib, Units.mul_inv, antipode_one]⟩, rfl⟩
  have h : IsUnit (v * v) := by
    rw [hv.mul_self, ← hu]
    exact u.isUnit.mul hSu
  exact ((Commute.refl v).isUnit_mul_iff.1 h).1

end IsRibbonElement

/-- The balanced element `u v⁻¹` of a ribbon element `v`.


-/
noncomputable def balancedElement {R : H ⊗[k] H} {v : H} (hv : IsRibbonElement R v) : H :=
  drinfeldElement R * (hv.isUnit.unit⁻¹ : Hˣ)

end Canon
