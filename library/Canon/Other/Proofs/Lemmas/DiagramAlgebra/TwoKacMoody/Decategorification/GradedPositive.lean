import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Universal.FormRelations
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.GradedClasses

/-!
# The integral form of `f` and the classes of the graded quiver Hecke category

The relations of `_A f` hold among the classes of projectives over the KLR algebras over any
commutative ring, hence among the classes of divided powers in the graded quiver Hecke category.

## Main statements

* `Canon.exists_gradedQuiverHecke_dividedPower_algHom`: the algebra map from `_A f` to the ring of
  classes of the graded quiver Hecke category, on divided powers.
-/

noncomputable section

namespace Canon

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)

open KLR NegativeHalf

/-- The classes of divided powers define an algebra map from `_A f` to the ring of classes of the
graded quiver Hecke category. -/
theorem exists_gradedQuiverHecke_dividedPower_algHom :
    ∃ φ : integralForm D →ₐ[LaurentPolynomial ℤ]
        (gradedQuiverHeckeCategory P).MonoidalK0Ring,
      ∀ (i : I) (r : ℕ), 1 ≤ r → ∀ h, φ ⟨dividedPower i r, h⟩ =
        TwoPresentation.K0.of (gradedQuiverHeckeDividedPower P i r) := by
  obtain ⟨φ, hφ⟩ := exists_gradedQuiverHecke_algHom P fun _ hc => KLR.wordsToK0_eq_zero P hc
  refine ⟨φ, fun i r _ h => ?_⟩
  have e : (⟨dividedPower i r, h⟩ : integralForm D) =
      ⟨dividedWord D [(i, r)], dividedWord_mem _⟩ := Subtype.ext (by simp [dividedWord])
  rw [e, hφ]
  exact mul_one _

end Canon

end
