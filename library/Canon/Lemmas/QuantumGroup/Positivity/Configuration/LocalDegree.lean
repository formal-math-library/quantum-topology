/-
Degrees from localisation sums.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Ring
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.NodeSum
import Canon.Lemmas.QuantumGroup.Positivity.Members.Integral

/-!
# Degrees from localisation sums

* `HodgeRiemann.Configuration.degree_eq_constantCoeff`: a polynomial sum gives the degree.
* `HodgeRiemann.Configuration.sum_eval_monic_div_prod_sub`: a monic polynomial summed over
  coordinates and divided by their differences.
-/

open Finset

namespace HodgeRiemann.Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V} {k : ℕ}

/-- A polynomial localisation sum gives the degree as its constant coefficient. -/
theorem degree_eq_constantCoeff {arr : Fin k → c.Arrow} {f : MvPolynomial c.Gen ℝ}
    {P : MvPolynomial (c.Param k) ℝ} (h : c.localSum arr f = algebraMap _ _ P) :
    c.degree arr f = MvPolynomial.constantCoeff P := by
  have hex : ∃ Q : MvPolynomial (c.Param k) ℝ, c.localSum arr f = algebraMap _ _ Q := ⟨P, h⟩
  rw [degree, dif_pos hex, IsFractionRing.injective (MvPolynomial (c.Param k) ℝ) (c.Scalar k)
    (hex.choose_spec.symm.trans h)]

/-- Configurations on the same parameters with equal localisation sums have equal degrees. -/
theorem degree_eq_of_localSum_eq {c' : Configuration X V} {arr : Fin k → c.Arrow}
    {arr' : Fin k → c'.Arrow} {f : MvPolynomial c.Gen ℝ} {f' : MvPolynomial c'.Gen ℝ}
    (h : c.localSum arr f = c'.localSum arr' f') : c.degree arr f = c'.degree arr' f' := by
  by_cases hp : ∃ P : MvPolynomial (c'.Param k) ℝ, c'.localSum arr' f' = algebraMap _ _ P
  · obtain ⟨P, hP⟩ := hp
    rw [degree_eq_constantCoeff (c := c) (P := P) (h.trans hP), degree_eq_constantCoeff hP]
  · rw [degree, degree, dif_neg, dif_neg hp]
    rintro ⟨P, hP⟩
    exact hp ⟨P, h.symm.trans hP⟩

theorem degree_eq_zero_of_localSum_eq_zero {arr : Fin k → c.Arrow} {f : MvPolynomial c.Gen ℝ}
    (h : c.localSum arr f = 0) : c.degree arr f = 0 := by
  rw [degree_eq_constantCoeff (P := 0) (by rw [h, map_zero]), map_zero]

open Classical in
/-- The sum of a monic polynomial over the coordinates left for a node, divided by their
differences. -/
theorem sum_eval_monic_div_prod_sub {s : Finset X} {P : Polynomial (c.Scalar k)} (hP : P.Monic)
    (hdeg : P.natDegree < s.card) :
    ∑ b ∈ s, P.eval (c.toScalar k (c.coord k b)) /
        c.toScalar k (∏ a ∈ s.erase b, (c.coord k b - c.coord k a)) =
      if P.natDegree + 1 = s.card then 1 else 0 := by
  have hv : Set.InjOn (fun x => c.toScalar k (c.coord k x)) s :=
    (injective_coord (IsFractionRing.injective _ _)).injOn
  simp only [map_prod, map_sub]
  have hN : (Lagrange.nodal s fun x => c.toScalar k (c.coord k x)).Monic := Lagrange.nodal_monic
  rw [QuantumGroup.Positivity.sum_eval_div_prod_sub hv P,
    (Polynomial.modByMonic_eq_self_iff hN).2 (by
      rw [Lagrange.degree_nodal, Polynomial.degree_eq_natDegree hP.ne_zero]
      exact_mod_cast hdeg)]
  split_ifs with h
  · rw [← h, Nat.add_sub_cancel, hP.coeff_natDegree]
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

end HodgeRiemann.Configuration
