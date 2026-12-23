import Canon.StatementNotions.AtiyahBottCurvature

/-!
# The curvature of the prequantum line bundle on the moduli space

The connection of the line bundle `L` on the moduli space of flat `SU(n)`-connections has the
curvature `-√-1 c ω` for the form `ω` of Atiyah and Bott and `c = 4πn / gcd(n, d)`.

## Main results

* `StatementNotions.prequantumCircleBundle_form_apply`
* `StatementNotions.hasAtiyahBottCurvature_div_gcd`
-/

open QuantumRep.SUn
open scoped Manifold Real

namespace StatementNotions

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- **The curvature of the line bundle on the moduli space** is `-√-1` times the multiple
`4πn / gcd(n, d)` of the form `ω` of Atiyah and Bott. -/
theorem prequantumCircleBundle_form_apply (m : irreducibleModuli g n d)
    (v w : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    @PrequantumCircleBundle.form _ _ _ _ _ _ _ _ _ _ Q.charted _ _ _ _ _ _ _ _
        (prequantumCircleBundle Q) m v w =
      4 * π * (n / n.gcd d.val : ℕ) * (moduliForm Q.two_le_genus n d).1 m v w :=
  (congrArg (2 * π * ·) (Q.symplecticForm_apply m v w)).trans
    ((mul_assoc _ _ _).symm.trans (congrArg (· * _)
      (show 2 * π * (2 * ((n / n.gcd d.val : ℕ) : ℝ)) = _ by ring)))

/-- On the velocities of curves of representations the factor is the same. -/
theorem hasAtiyahBottCurvature_div_gcd :
    HasAtiyahBottCurvature Q (4 * π * (n / n.gcd d.val : ℕ)) := fun γ γ' hγ hγ' h =>
  (prequantumCircleBundle_form_apply Q _ _ _).trans
    (congrArg (4 * π * ((n / n.gcd d.val : ℕ) : ℝ) * ·)
      ((moduliForm Q.two_le_genus n d).2.2 γ γ' hγ hγ' h))

end StatementNotions
