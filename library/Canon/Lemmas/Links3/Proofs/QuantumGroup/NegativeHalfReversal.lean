import Canon.Lemmas.Links3.Proofs.QuantumGroup.NegativeHalf
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Star
import Canon.Published3.QuantumGroup.PositiveHalfSymmetry

/-!
# The antiautomorphism of the half of a quantum group

`Canon.NegativeHalf` is the algebra over `ℚ(q)` presented by the quantum Serre relations, which is
the official positive half at the parameter `q`. The isomorphism that matches the generators
carries the antiautomorphism of the proofs that fixes them to the official `σ`.

## Main definitions and results

* `Reversal.halfEquiv`, `Reversal.halfEquiv_theta`: the isomorphism.
* `Reversal.sigma_halfEquiv`: the antiautomorphism as a homomorphism to the opposite algebra.
* `Reversal.halfEquiv_rev`: the antiautomorphism as a linear map.
-/

noncomputable section

namespace Published3.Links.Reversal

open _root_.QuantumGroup Published3.QuantumGroup RootDatum MulOpposite

variable {I : Type*} (D : Canon.CartanDatum I)

/-- The two forms of the quantum Serre relations at the parameter `q`. -/
private theorem quantumSerre_eq_zero_iff {A : Type*} [Ring A] [Algebra (RatFunc ℚ) A] (x : I → A)
    (i j : I) : D.quantumSerre Canon.qVar x i j = 0 ↔
      qSerre (RatFunc ℚ) (genericParameter ℚ ^ (cartanDatum D).d i) ((cartanDatum D).serreExp i j)
        (x i) (x j) = 0 :=
  Eq.congr_left (otherQuantumSerre_eq (cartanDatum D) x i j)

/-- The algebra presented by the quantum Serre relations over `ℚ(q)` is the official positive
half at the parameter `q`. -/
def halfEquiv : Canon.NegativeHalf D ≃ₐ[RatFunc ℚ]
    PositiveHalf (RatFunc ℚ) (genericParameter ℚ) (cartanDatum D) :=
  AlgEquiv.ofAlgHom
    (Canon.NegativeHalf.lift (PositiveHalf.theta _ _ _) fun i j hij =>
      (quantumSerre_eq_zero_iff D _ i j).2 (PositiveHalf.qSerre_theta _ _ hij))
    (PositiveHalf.lift _ _ _ Canon.NegativeHalf.theta fun i j hij =>
      (quantumSerre_eq_zero_iff D _ i j).1 (Canon.NegativeHalf.quantumSerre_theta hij))
    (PositiveHalf.hom_ext fun i => by
      rw [AlgHom.comp_apply, PositiveHalf.lift_theta, Canon.NegativeHalf.lift_theta,
        AlgHom.id_apply])
    (Canon.NegativeHalf.algHom_ext fun i => by
      rw [AlgHom.comp_apply, Canon.NegativeHalf.lift_theta, PositiveHalf.lift_theta,
        AlgHom.id_apply])

/-- The isomorphism matches the generators. -/
theorem halfEquiv_theta (i : I) :
    halfEquiv D (Canon.NegativeHalf.theta i) = PositiveHalf.theta _ _ (cartanDatum D) i :=
  Canon.NegativeHalf.lift_theta _ _ i

/-- **The antiautomorphism that fixes the generators**, as a homomorphism to the opposite
algebra. -/
theorem sigma_halfEquiv (x : Canon.NegativeHalf D) :
    PositiveHalf.sigma _ _ (cartanDatum D) (halfEquiv D x) =
      op (halfEquiv D (unop (Canon.NegativeHalf.revHom D x))) := by
  refine DFunLike.congr_fun
    (f := (PositiveHalf.sigmaHom _ _ (cartanDatum D)).comp (halfEquiv D).toAlgHom)
    (g := (AlgHom.op (halfEquiv D).toAlgHom).comp (Canon.NegativeHalf.revHom D))
    (Canon.NegativeHalf.algHom_ext fun i => ?_) x
  change PositiveHalf.sigmaHom _ _ _ (halfEquiv D (Canon.NegativeHalf.theta i)) =
    op (halfEquiv D (unop (Canon.NegativeHalf.revHom D (Canon.NegativeHalf.theta i))))
  rw [Canon.NegativeHalf.revHom, Canon.NegativeHalf.lift_theta, unop_op, halfEquiv_theta,
    PositiveHalf.sigmaHom, PositiveHalf.lift_theta]

/-- **The antiautomorphism that fixes the generators**, as a linear map. -/
theorem halfEquiv_rev (x : Canon.NegativeHalf D) :
    halfEquiv D (Canon.NegativeHalf.rev D x) =
      unop (PositiveHalf.sigma _ _ (cartanDatum D) (halfEquiv D x)) :=
  (congrArg unop (sigma_halfEquiv D x)).symm

end Published3.Links.Reversal
