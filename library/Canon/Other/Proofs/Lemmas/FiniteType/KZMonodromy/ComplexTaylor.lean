import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.ComplexConjugation
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.FormalConjugation

/-!
# The braid operators at a complex parameter and at a formal one

The Taylor coefficients at zero of the braid operators of the associator are the exchange after the
coefficients of the bracketed exchange of the KZ associator and `exp (ℏt/2)`, and the monodromy of
the Knizhnik–Zamolodchikov equations exists at every complex parameter.

## Main results

* `Canon.FiniteType.KZ.taylor_mat_assocBraid`: the Taylor coefficients of the braid operators.
* `Canon.FiniteType.KZ.exists_isMonodromy`: existence of the monodromy at every complex parameter.
-/

open scoped TensorProduct
open Canon.LinearExpansion (mat)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Canon.Jet.completeSpace_matrix

noncomputable section

namespace Canon.FiniteType.KZ

universe u

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {V : Type u} [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] [FiniteDimensional ℂ V] {n : ℕ} {t : g ⊗[ℂ] g}

/-- The Taylor coefficients of a braid operator of the associator are the exchange after those of
the bracketed exchange. -/
theorem taylor_mat_assocBraid {Φ : (PowerSeries (EnvelopingPower ℂ g 3))ˣ}
    (hΦ : Φ.val = associatorAt t kzSeries) {E : (PowerSeries (EnvelopingPower ℂ g 2))ˣ}
    (hE : E.val = halfExp t) (i : Fin n) (k : ℕ) :
    Jet.taylor (fun z => mat _ (assocBraid (n := n + 1) V t i z)) k =
      mat _ (exchange V (n := n + 1) i *
        placeAction g V (PowerSeries.coeff k (bracketedExchange Φ E (n + 1) i).val)) := by
  rw [show (fun z => mat _ (assocBraid (n := n + 1) V t i z)) =
      NilpotentODE.crossingAt (rateFamily (n := n + 1) V t) (exchangeMatrix V i) i from
    funext (mat_assocBraid i)]
  have h := congrArg (PowerSeries.coeff k)
    (C_exchangeMatrix_mul_bracketedExchange (V := V) i hΦ hE)
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map, PowerSeries.coeff_mk] at h
  rw [← h, map_mul]
  rfl

/-- The monodromy of the Knizhnik–Zamolodchikov equations of a symmetric invariant tensor exists at
every complex parameter. -/
theorem exists_isMonodromy (ht : IsQuasitriangularTensor t) (n : ℕ) (ℏ : ℂ) :
    ∃ ρ : BraidGroup n →* (Module.End ℂ (⨂[ℂ] _ : Fin n, V))ˣ, IsMonodromy t ℏ ρ :=
  let ⟨_, hρ⟩ := exists_isFormalMonodromy (V := V) ht n
  let ⟨μ, hμ, _⟩ := exists_isMonodromy_of_formal hρ
  ⟨μ ℏ, hμ ℏ⟩

end Canon.FiniteType.KZ
