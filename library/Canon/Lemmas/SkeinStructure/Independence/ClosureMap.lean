/-
Independence of the ordered products of the slope power sums from the closure of braids.
-/
import Canon.Lemmas.SkeinStructure.Independence.OrderedProducts
import Canon.Lemmas.SkeinStructure.Meridian.ClosureEigen

/-!
# Independence from the closure map of the Hecke algebras

If the symmetric functions embed in the skein of the solid torus, `h₁` going to the core and each
Schur function to the closed idempotent `Q_μ` of its diagram,
then the slope power sums have independent ordered products, `s` being of infinite order.

## Main results

* `SkeinStructure.linearIndependent_slopePowerSum_of_closureMap`: the independence.
-/

noncomputable section

namespace SkeinStructure

open Homfly Homfly.FramedAnnulus SymmetricFunction Braid

variable {K : Type*} [Field K] {v s : Kˣ}

/-- The ordered products of the slope power sums are independent when an injective homomorphism
carries the Schur functions to the closed idempotents. -/
theorem linearIndependent_slopePowerSum_of_closureMap [CharZero K]
    (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1)
    (τ : ∀ n, SkeinAlgebra K ((1⁻¹ : Kˣ) : K) ((s : K) - ↑s⁻¹) n →ₗ[K] AnnulusAlgebra v s)
    (hτ : ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
      τ n (SkeinAlgebra.ofBraid _ _ (BraidGroup.mk n (FreeGroup.mk w))) = closure _ _ _ w)
    {ι : MvPolynomial ℕ K →ₐ[K] AnnulusAlgebra v s} (hι : Function.Injective ι)
    (hcore : ι (complete K 1) = closure _ _ _ (n := 1) [])
    (hschur : ∀ μ : YoungDiagram, IsIdempotentClosure v s μ (ι (schur K μ)))
    {W : ℤ × ℤ → TorusAlgebra v s} (hP : ∀ x Q, TorusAlgebra.IsSlopePowerSum v s x Q → Q = W x)
    (hW : ∀ x y, W x * W y - W y * W x =
      EllipticHall.qDiff s (EllipticHall.det x y) • W (x + y))
    (r : ℤ × ℤ → ℤ × ℤ → Prop) [Std.Antisymm r] :
    LinearIndependent K fun l : {l : List (ℤ × ℤ) // l.Pairwise r ∧ (0 : ℤ × ℤ) ∉ l} =>
      (l.1.map W).prod :=
  linearIndependent_orderedProducts (q := s ^ (-2 : ℤ)) hs
    (fun n hn h => hs ((-2) * n) (by omega) (by rw [zpow_mul, h])) hW
    (hP _ _ (isSlopePowerSum_decorate_one v s hs)).symm hι hcore
    (neg_ne_zero.2 (mul_ne_zero (EllipticHall.qDiff_ne_zero s hs one_ne_zero) (Units.ne_zero v)))
    (Meridian.boundaryAction_meridian_schur τ hτ hs hP hW ι hcore hschur) r

end SkeinStructure
