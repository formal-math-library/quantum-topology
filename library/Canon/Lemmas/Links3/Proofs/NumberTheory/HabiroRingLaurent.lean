import Canon.Lemmas.Links3.Proofs.NumberTheory.HabiroRingSeries
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.HabiroExpansion
import Canon.Published3.HabiroRing.Laurent

/-!
# Laurent polynomials in the Habiro ring

The two maps from `ℤ[q, q⁻¹]` to the Habiro ring, `Canon.HabiroRing.mapLaurent` and
`Published3.CyclotomicCompletion.ofLaurent ℤ`, are the same under the identification of the two
copies of the Habiro ring that keeps the residues modulo `(q)_n`.

## Main result

* `Published3.Links.HabiroLaurent.cyclotomicCompletionEquiv_mapLaurent`.
-/

open LaurentPolynomial

namespace Published3.Links.HabiroLaurent

/-- **Laurent polynomials in the Habiro ring.**  The isomorphism of the two copies of the Habiro
ring carries the one map from `ℤ[q, q⁻¹]` to the other. -/
theorem cyclotomicCompletionEquiv_mapLaurent (g : ℤ[T;T⁻¹]) :
    cyclotomicCompletionEquiv ℤ (Canon.HabiroRing.mapLaurent g) =
      CyclotomicCompletion.ofLaurent ℤ g := by
  have hq : Units.map
      (cyclotomicCompletionEquiv ℤ : Canon.HabiroRing ℤ →* Polynomial.CyclotomicCompletion ℤ)
      (IsUnit.of_mul_eq_one _ (Canon.HabiroRing.exists_q_mul_eq_one (R := ℤ)).choose_spec).unit =
        CyclotomicCompletion.qUnit ℤ :=
    Units.ext (cyclotomicCompletionEquiv_q ℤ)
  induction g using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]
  | C_mul_T n a =>
    rw [Canon.HabiroRing.mapLaurent, CyclotomicCompletion.ofLaurent, map_mul, map_mul, map_mul,
      eval₂_C, eval₂_C, eval₂_T, eval₂_T, ← hq, ← map_zpow, eq_intCast, eq_intCast, map_intCast]
    rfl

end Published3.Links.HabiroLaurent
