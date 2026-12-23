/-
Polynomial sections of the regular elements are conjugate.
-/
import Canon.Lemmas.StatementNotions.Transporter.Frame
import Canon.Lemmas.StatementNotions.Transporter.Integration
import Canon.Lemmas.StatementNotions.Transporter.Path

/-!
# Slices of the regular elements are conjugate by a polynomial family

Let `κ` be a polynomial map from the vector space of a Kostant slice `e + ker (ad f)` to the Lie
algebra, with regular values, such that the invariant functions have the same values at `κ v` and
at `e + v`.  Then `κ v` is the conjugate of `e + v` by an element `g v` of the group that depends
polynomially on `v`.

## Main results

* `StatementNotions.exists_transporter`: the family `g`.
-/

noncomputable section

open HopfAlgebra LieAlgebra Module WithConv

universe u

namespace StatementNotions

open FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [IsKilling k (PointDerivation k H)] {e h f : PointDerivation k H} (t : IsSl2Triple h e f)
  (he : finrank k (LinearMap.ker (ad k (PointDerivation k H) e)) = rank k (PointDerivation k H))

include t he

/-- **Slices of the regular elements are conjugate by a polynomial family.** -/
theorem exists_transporter {κ : SliceSpace f → PointDerivation k H} (hκ : IsPolynomialMap k κ)
    (hreg : ∀ v, finrank k (LinearMap.ker (ad k (PointDerivation k H) (κ v))) =
      rank k (PointDerivation k H))
    (hP : ∀ P ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions, ∀ v,
      P (κ v) = P (e + v)) :
    ∃ g : SliceSpace f → WithConv (H →ₐ[k] k), IsPolynomialFamily g ∧
      ∀ v : SliceSpace f, lieAdjointRepresentation k H (g v) (e + v) = κ v := by
  obtain ⟨X, _, _, _, φ, ι, _, R, _, F, b, y, rfl, hF⟩ := exists_isPrincipalFrame t he
  obtain ⟨g, m, hg, hm0, hm1, hmreg, hmP⟩ := exists_path t he hκ hreg hP
  obtain ⟨a, ha, τ, hτ, hτ0, n, v, hv, x₀, hx₀⟩ := exists_frame hF t he hmreg hmP
  obtain ⟨g', hg', hg'm⟩ := exists_polynomialFamily a hτ hτ0 v hv hx₀
  refine ⟨fun v ↦ (g v)⁻¹ * g' v, hg.inv.mul hg', fun v ↦ ?_⟩
  rw [map_mul, Module.End.mul_apply, ← hm0, hg'm m ha, hm1, Representation.inv_self_apply]

end StatementNotions
