import Canon.Lemmas.AffineGroup.Torsor.BaseChange
import Canon.Lemmas.InvariantTheory.Comodule.Integral
import Canon.Lemmas.SatakeTheory.RankOne.AffineGroup.GeneralLinearQuotient
import Canon.Lemmas.SatakeTheory.RankOne.RingTheory.SmoothSource

/-!
# Frames

Let `c` be an `n × n` matrix of coefficients of `G = Spec H`.  A frame of size `N` is a pair of an
`N × n` matrix `a` and an `n × N` matrix `b` with `b a = 1`; `G` acts freely on their scheme by
`(a, b) ↦ (a c, c⁻¹ b)`.  If `G` is linearly reductive this scheme is a torsor over an affine
quotient, which is smooth, and every affine torsor has an equivariant map to one of these schemes,
whether or not the vector bundle that it defines is free.
-/

noncomputable section

open TensorProduct Coalgebra MvPolynomial

universe u

namespace SatakeTheory.RankOne

/-- A free action of a linearly reductive group makes an affine scheme a torsor over the spectrum
of the invariants. -/
theorem RightComodule.IsAlgebraCoaction.isTorsor_invariantSubalgebra {k H A : Type*} [Field k]
    [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A] {P : RightComodule k H A}
    (hP : P.IsAlgebraCoaction) {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    (hfree : Function.Surjective hP.shear) : hP.IsTorsor hP.invariantSubalgebra := by
  refine ⟨fun b ↦ b.2, hP.faithfullyFlat hμ hfree, ?_⟩
  convert hP.bijective_shear hμ hfree using 1
  funext z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => exact (hP.relShear_tmul _ a b).trans (hP.shear_tmul a b).symm
  | add x y hx hy => simp only [map_add, hx, hy]

end SatakeTheory.RankOne
