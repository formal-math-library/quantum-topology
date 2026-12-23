/-
Basic rules of the threaded curves of the torus, and the reduction of the product-to-sum formula
to its two basic cases.
-/
import Canon.Skein.TorusThreaded
import Canon.Lemmas.Skein.TorusProductToSum
import Canon.Lemmas.Torus.CircleCurve

/-!
# Rules of the threaded curves of the torus

The element `(p, q)_T` of the skein algebra of the torus is the class of the curve of slope
`(p, q)` when `p` and `q` are coprime, it is `2` for the pair `(0, 0)`, it does not change when
the pair is replaced by its opposite, and on the multiple `n • u` of a coprime pair `u` it is
the Chebyshev polynomial `T_n` of the class of the curve of slope `u`.

The product-to-sum formula for all pairs follows from the one-crossing and the two-crossing
products of curves whose slopes form a basis of determinant `1`.
-/

open Polynomial

noncomputable section

namespace Skein

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- Opposite slopes give the same curve of the torus. -/
theorem torusCurve_neg_neg (p q : ℤ) : torusCurve (-p) (-q) = torusCurve p q :=
  Torus.range_slopeMap_neg p q

/-- The threaded element is the abstract threaded element of the family of classes of slope
curves. -/
theorem torusThreaded_eq_thr (v : ℤ × ℤ) :
    torusThreaded R A v = TorusProductToSum.thr R
      (fun w : ℤ × ℤ => curveClass Surface.torusOrientation R A (torusCurve w.1 w.2)) v :=
  rfl

/-- On the multiple `n • u` of a coprime pair `u`, the threaded element is the Chebyshev
polynomial `T_n` of the class of the curve of slope `u`. -/
theorem torusThreaded_zsmul {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) (n : ℤ) :
    torusThreaded R A (n • u) =
      aeval (curveClass Surface.torusOrientation R A (torusCurve u.1 u.2))
        (Chebyshev.C R n) :=
  (torusThreaded_eq_thr R A _).trans <| TorusProductToSum.thr_zsmul
    (c := fun w : ℤ × ℤ => curveClass Surface.torusOrientation R A (torusCurve w.1 w.2))
    (fun v _ => by simp only [Prod.fst_neg, Prod.snd_neg, torusCurve_neg_neg]) hu n

/-- For a coprime pair, the threaded element is the class of the curve of that slope. -/
theorem torusThreaded_of_isCoprime {p q : ℤ} (h : IsCoprime p q) :
    torusThreaded R A (p, q) = curveClass Surface.torusOrientation R A (torusCurve p q) :=
  (torusThreaded_eq_thr R A _).trans <| TorusProductToSum.thr_primitive
    (c := fun w : ℤ × ℤ => curveClass Surface.torusOrientation R A (torusCurve w.1 w.2))
    (fun v _ => by simp only [Prod.fst_neg, Prod.snd_neg, torusCurve_neg_neg])
    (u := (p, q)) h

/-- Opposite pairs give the same threaded element: `(-p, -q)_T = (p, q)_T`. -/
theorem torusThreaded_neg (v : ℤ × ℤ) : torusThreaded R A (-v) = torusThreaded R A v :=
  (torusThreaded_eq_thr R A _).trans <| TorusProductToSum.thr_neg
    (c := fun w : ℤ × ℤ => curveClass Surface.torusOrientation R A (torusCurve w.1 w.2))
    (fun v _ => by simp only [Prod.fst_neg, Prod.snd_neg, torusCurve_neg_neg]) v

/-- The product-to-sum formula for all pairs of integers follows from its two basic cases for
the curves of a basis of determinant `1`: the product of two curves crossing once, and the
product of the two curves obtained by resolving that crossing, which cross twice. -/
theorem torusThreaded_mul_torusThreaded_of_basis
    (hB : ∀ p q r s : ℤ, p * s - q * r = 1 →
      curveClass Surface.torusOrientation R A (torusCurve p q) *
          curveClass Surface.torusOrientation R A (torusCurve r s) =
        (A : R) • curveClass Surface.torusOrientation R A (torusCurve (p + r) (q + s)) +
          ((A⁻¹ : Rˣ) : R) • curveClass Surface.torusOrientation R A (torusCurve (p - r) (q - s)))
    (hC : ∀ p q r s : ℤ, p * s - q * r = 1 →
      curveClass Surface.torusOrientation R A (torusCurve (p + r) (q + s)) *
          curveClass Surface.torusOrientation R A (torusCurve (p - r) (q - s)) =
        ((A ^ (-2 : ℤ) : Rˣ) : R) •
            (curveClass Surface.torusOrientation R A (torusCurve p q) ^ 2 - 2) +
          ((A ^ (2 : ℤ) : Rˣ) : R) •
            (curveClass Surface.torusOrientation R A (torusCurve r s) ^ 2 - 2))
    (p q r s : ℤ) :
    torusThreaded R A (p, q) * torusThreaded R A (r, s) =
      ((A ^ (p * s - q * r) : Rˣ) : R) • torusThreaded R A (p + r, q + s) +
        ((A ^ (-(p * s - q * r)) : Rˣ) : R) • torusThreaded R A (p - r, q - s) :=
  TorusProductToSum.product_to_sum A
    (fun w : ℤ × ℤ => curveClass Surface.torusOrientation R A (torusCurve w.1 w.2))
    (fun p q _ => by simp only [torusCurve_neg_neg]) hB hC p q r s

end Skein
