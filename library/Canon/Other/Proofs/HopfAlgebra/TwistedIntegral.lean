import Canon.Other.Proofs.HopfAlgebra.Dual
import Canon.Other.Proofs.HopfAlgebra.Integral
import Canon.Other.Proofs.Lemmas.HopfAlgebra.AntipodeBijective

/-!
# Twisted integrals and the tilt of a finite-dimensional Hopf algebra

An integral pair is a right integral `μ` on `H` and a right cointegral `e` in `H` with `μ(e) = 1`.
It determines a group-like element `a` of `H` and one, `α`, of the dual. Their powers turn `μ` and
`e` into the families of twisted integrals and cointegrals of Kuperberg, and `α` together with the
square of the antipode gives the tilt, which is the identity exactly for balanced Hopf algebras.
-/

noncomputable section

open scoped TensorProduct

namespace Canon

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- A right cointegral of `H`: an element `e` with `e x = ε(x) e` for all `x`.


-/
def IsRightCointegral (k : Type*) {H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (e : H) :
    Prop :=
  ∀ x : H, e * x = Coalgebra.counit (R := k) x • e

/-- A right integral `μ` on `H` and a right cointegral `e` in `H` with `μ(e) = 1`.


-/
structure IntegralPair (k : Type*) (H : Type*) [Field k] [Ring H] [HopfAlgebra k H] where
  /-- The right integral `μ`. -/
  integral : H →ₗ[k] k
  /-- The right cointegral `e`. -/
  cointegral : H
  isRightIntegral_integral : IsRightIntegral integral
  isRightCointegral_cointegral : IsRightCointegral k cointegral
  integral_cointegral : integral cointegral = 1

/-- The integer power of a group-like element `g` of a Hopf algebra, whose inverse is `S g`. -/
def groupLikePower (k : Type*) {A : Type*} [Field k] [Ring A] [HopfAlgebra k A] (g : A) :
    ℤ → A
  | .ofNat n => g ^ n
  | .negSucc n => HopfAlgebra.antipode k g ^ (n + 1)

variable (k H) in
/-- The integer powers of the antipode of a finite-dimensional Hopf algebra. -/
def antipodePower [FiniteDimensional k H] (n : ℤ) : H →ₗ[k] H :=
  ((LinearEquiv.ofBijective (HopfAlgebra.antipode k (A := H)) antipode_bijective) ^ n :
    H ≃ₗ[k] H).toLinearMap

namespace IntegralPair

/-- The phase element `a = ∑ e₍₁₎ μ(e₍₂₎)` of an integral pair. -/
def phaseElement (P : IntegralPair k H) : H :=
  TensorProduct.rid k H (P.integral.lTensor H (Coalgebra.comul P.cointegral))

/-- The dual phase element `α : x ↦ μ(x e)`, an element of the dual algebra. -/
def dualPhaseElement (P : IntegralPair k H) : DualHopf k H :=
  DualHopf.toDual.symm (P.integral ∘ₗ LinearMap.mulRight k P.cointegral)

/-- The power `α ^ m` of the dual phase element, as a functional on `H`. -/
def dualPhasePower [FiniteDimensional k H] (P : IntegralPair k H) (m : ℤ) : H →ₗ[k] k :=
  DualHopf.toDual (groupLikePower k P.dualPhaseElement m)

/-- The integral `μ_{m - 1/2} : x ↦ μ(x a ^ m)` of Kuperberg, `a` the group-like phase element of
the integral pair `μ`, `e`: `m = 0` gives `μ` itself and `m = 1` a left integral.


-/
def twistedIntegral (P : IntegralPair k H) (m : ℤ) : H →ₗ[k] k :=
  P.integral ∘ₗ LinearMap.mulRight k (groupLikePower k P.phaseElement m)

/-- The cointegral `e_{m - 1/2} = ∑ e₍₁₎ α ^ m (e₍₂₎)` of Kuperberg, `α` the group-like dual phase
element of the integral pair `μ`, `e`: `m = 0` gives `e` itself and `m = 1` a left cointegral.


-/
def twistedCointegral [FiniteDimensional k H] (P : IntegralPair k H) (m : ℤ) : H :=
  TensorProduct.rid k H ((P.dualPhasePower m).lTensor H (Coalgebra.comul P.cointegral))

/-- The power `T ^ m` of the tilt `T : x ↦ ∑ α(x₍₁₎) S⁻²(x₍₂₎) α⁻¹(x₍₃₎)` of a
finite-dimensional Hopf algebra, `α` the dual phase element of an integral pair: the map
`x ↦ ∑ α ^ m (x₍₁₎) S ^ (-2 m) (x₍₂₎) α ^ (-m) (x₍₃₎)`.


-/
def tiltPower [FiniteDimensional k H] (P : IntegralPair k H) (m : ℤ) : H →ₗ[k] H :=
  antipodePower k H (-2 * m) ∘ₗ (TensorProduct.lid k H).toLinearMap ∘ₗ
    TensorProduct.map (P.dualPhasePower m)
      ((TensorProduct.rid k H).toLinearMap ∘ₗ (P.dualPhasePower (-m)).lTensor H ∘ₗ
        Coalgebra.comul) ∘ₗ
    Coalgebra.comul

end IntegralPair

end Canon

end
