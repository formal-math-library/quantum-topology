import Canon.Lemmas.Soergel.Monoidal

/-!
# Bimodule maps and the actions of polynomials

A linear map that commutes with the variables on one side commutes with all polynomials on that
side; in particular the variables of either side and the differential of a complex commute with
the actions of polynomials.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- A linear map that commutes with the left actions of the variables commutes with the left
actions of all polynomials. -/
theorem comp_lact (M N : BimoduleComplex k n) (g : M.carrier →ₗ[k] N.carrier)
    (hg : ∀ i m, g (M.xl i m) = N.xl i (g m)) (f : MvPolynomial (Fin n) k) (m : M.carrier) :
    g (lact M f m) = lact N f (g m) := by
  induction f using MvPolynomial.induction_on generalizing m with
  | C a => rw [lact_C, lact_C, map_smul]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | mul_X p j hp => rw [lact_mul_X, hp, hg, lact_mul_X]

/-- A linear map that commutes with the right actions of the variables commutes with the right
actions of all polynomials. -/
theorem comp_ract (M N : BimoduleComplex k n) (g : M.carrier →ₗ[k] N.carrier)
    (hg : ∀ i m, g (M.xr i m) = N.xr i (g m)) (f : MvPolynomial (Fin n) k) (m : M.carrier) :
    g (ract M f m) = ract N f (g m) := by
  induction f using MvPolynomial.induction_on generalizing m with
  | C a => rw [ract_C, ract_C, map_smul]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | mul_X p j hp => rw [ract_mul_X, hp, hg, ract_mul_X]

end BimoduleComplex

end Soergel
