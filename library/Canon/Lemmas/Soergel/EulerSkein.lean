import Canon.Lemmas.Soergel.EulerSeries
import Canon.Lemmas.Soergel.RouquierModel

/-!
# The skein relation for the Euler characteristics of the models of Rouquier complexes

The Hochschild homology of the terms of the models of the Rouquier complexes of the braid words
`x σᵢ y` and `x σᵢ⁻¹ y` splits into that of the model of `x y`, in shifted degrees, and a common
summand.  By the skein relation for complexes with finite pieces in a band
(`Soergel.eulerCharacteristic_skein`) the Euler characteristics of the triply graded homology of
the three models satisfy `a χ(x σᵢ y) - a⁻¹ χ(x σᵢ⁻¹ y) = (q - q⁻¹) χ(x y)`
(`Soergel.eulerCharacteristic_rouquierModel_skein`).
-/

namespace Soergel

open LaurentPolynomial BimoduleComplex

/-- **The skein relation for the Euler characteristics of the models of Rouquier complexes**, in
the normalisation with exponent `w + 1`, `w - 1` and `w` for the words `x σᵢ y`, `x σᵢ⁻¹ y` and
`x y`: `a χ(x σᵢ y) - a⁻¹ χ(x σᵢ⁻¹ y) = (q - q⁻¹) χ(x y)`. -/
theorem eulerCharacteristic_rouquierModel_skein {K : Type} [Field K] {n : ℕ}
    (x y : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) (w : ℤ) :
    HahnSeries.C (T 1) * eulerCharacteristic (rouquierModel K n (x ++ (i, true) :: y)) (w + 1) -
        HahnSeries.C (T (-1)) *
          eulerCharacteristic (rouquierModel K n (x ++ (i, false) :: y)) (w - 1) =
      (HahnSeries.single 1 (1 : LaurentPolynomial ℤ) - HahnSeries.single (-1) 1) *
        eulerCharacteristic (rouquierModel K n (x ++ y)) w := by
  have hp : PieceBound (rouquierModel K n (x ++ (i, true) :: y))
      ((x.length : ℤ) + y.length + 1) := by
    refine (pieceBound_rouquierModel (k := K) (x ++ (i, true) :: y)).mono ?_
    rw [List.length_append, List.length_cons]
    push_cast
    omega
  have hm : PieceBound (rouquierModel K n (x ++ (i, false) :: y))
      ((x.length : ℤ) + y.length + 1) := by
    refine (pieceBound_rouquierModel (k := K) (x ++ (i, false) :: y)).mono ?_
    rw [List.length_append, List.length_cons]
    push_cast
    omega
  have h0 : PieceBound (rouquierModel K n (x ++ y)) ((x.length : ℤ) + y.length + 1) := by
    refine (pieceBound_rouquierModel (k := K) (x ++ y)).mono ?_
    rw [List.length_append]
    push_cast
    omega
  have hB := pieceBound_modelOn_bfun (k := K) x y (lo n i) (hi n i)
  refine eulerCharacteristic_skein _ _ _ _ w hp.finite hp.eq_bot hm.finite hm.eq_bot h0.finite
    h0.eq_bot fun i' p b => ?_
  obtain ⟨e1⟩ := nonempty_hochschildHomology_rouquierModel_pos (k := K) x y i i' p b
  obtain ⟨e2⟩ := nonempty_hochschildHomology_rouquierModel_neg (k := K) x y i i' p b
  have f1 := finite_hochschildHomology _ i' p b (hB.finite p b)
  have f2 := finite_hochschildHomology _ i' (p + 1) (b + -1) (h0.finite _ _)
  have f3 := finite_hochschildHomology _ i' (p + -1) (b + 1) (h0.finite _ _)
  rw [e1.finrank_eq, e2.finrank_eq, Module.finrank_prod, Module.finrank_prod, ← sub_eq_add_neg,
    ← sub_eq_add_neg]
  push_cast
  ring

end Soergel
