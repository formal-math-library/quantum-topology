import Canon.Lemmas.StatementNotions.CommutingPairs.FiniteOrderDensity

/-!
# Regular translates of a fixed torus

Two commuting semisimple points of a connected reductive group fix a maximal torus.  Its translate
through one of them contains regular points: a general point of it stays regular if it is multiplied
with points of finite order of the torus.

## Main results

* `StatementNotions.GenusOne.exists_forall_exists_regular`: regular translates.
-/

noncomputable section

open AffineGroup StatementNotions.CommutingPairs
open HopfAlgebra hiding Points

namespace StatementNotions.GenusOne

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FiniteType ℂ H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ Y ι : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup Y] [Finite ι] {R : RootDatum ι Λ Y} [R.IsReduced]
  {φ₀ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}

/-- **Regular translates of a fixed torus**: the torus that two commuting semisimple points fix has
a translate through the second point whose translates by all points of finite order are regular. -/
theorem exists_forall_exists_regular (F : RootDecomposition φ₀ R) (hH : IsReductive ℂ H)
    {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    {φ : H →ₐc[ℂ] AddMonoidAlgebra ℂ X} {s t : Points ℂ H ℂ} (hst : Commute s t)
    (ht : Module.End.IsSemisimple (PointDerivation.adjoint (k := ℂ) t.hom))
    (hφ : IsFixedTorus s t φ) :
    ∃ τ₀, ∀ τ : Points ℂ (AddMonoidAlgebra ℂ X) ℂ, (∃ m, 0 < m ∧ τ ^ m = 1) →
      ∃ g σ, (∀ i, characterValue (R.root i) σ ≠ 1) ∧
        t * torusPoints φ τ₀ * torusPoints φ τ = g * torusPoints φ₀ σ * g⁻¹ := by
  obtain ⟨τ₀, h⟩ := exists_forall_isLieAbelian_fixedLie hH hst ht hφ
  refine ⟨τ₀, fun τ hτ ↦ ?_⟩
  obtain ⟨g, σ, hσ⟩ :=
    exists_conj_eq_torusPoints F hH (isSemisimple_adjoint_mul_torusPoints ht hφ (τ₀ * τ))
  refine ⟨g⁻¹, σ, characterValue_root_ne_one F (lie_eq_zero_of_conj (h τ hτ) hσ), ?_⟩
  rw [← hσ, map_mul]
  group

end StatementNotions.GenusOne

end
