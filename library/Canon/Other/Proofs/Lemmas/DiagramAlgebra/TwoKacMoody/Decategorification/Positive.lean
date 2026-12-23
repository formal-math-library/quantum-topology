import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.DividedPowerClasses
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Injective
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.IntegralFormHom

/-!
# The integral form of the positive part and the classes of the quiver Hecke category

If the classes of the divided powers in the quiver Hecke category satisfy the higher Serre
relations, they define a ring morphism out of the integral form of the positive part of the
enveloping algebra, for any generalised Cartan matrix.

## Main statements

* `Canon.exists_quiverHecke_dividedPower_ringHom`: the ring morphism, on divided powers.
-/

noncomputable section

namespace Canon

universe u

variable {I : Type u} {C : GeneralizedCartanMatrix I} {k : Type*} [CommRing k]
  (P : TwoKacMoodyParameters C k)

/-- The classes of divided powers define a ring morphism from the integral form of the positive
part to the ring of classes of the quiver Hecke category. -/
theorem exists_quiverHecke_dividedPower_ringHom
    (hB : C.IsDividedFamily (quiverHeckeDividedClass P)) :
    ∃ φ : PositiveEnvelopingAlgebra.integralForm C →+* (quiverHeckeCategory P).MonoidalK0Ring,
      ∀ (i : I) (r : ℕ), 1 ≤ r → ∀ h,
        φ ⟨PositiveEnvelopingAlgebra.dividedPower i r, h⟩ =
          TwoPresentation.K0.of (quiverHeckeDividedPower P i r) :=
  (DividedPresentation.exists_integralFormHom (DividedPresentation.injective_toEnveloping C) hB).imp
      fun _ hφ i r _ h => hφ i r h

end Canon

end
