import Canon.Lemmas.Soergel.MellitComplex
import Canon.Lemmas.Soergel.SymmetricBalanced

/-!
# Mellit's homology of the polynomial ring

On page 2 of his paper Mellit computes `HH(R_n) = (1 - a) ^ (n - 1) R_n` for the polynomial ring
`R_n` in `n` variables: in Hochschild degree `j` there are `(n - 1).choose j` copies of `R_n`, each
with the internal degree lowered by that of the elements of `Λ^j V`. The triply graded homology
`HHH(R_n)` is the same.

## Main results

* `Supplements.Mellit.nonempty_linearEquiv_hochschildCohomology_regular`: the value of `HH(R_n)`.
* `Supplements.Mellit.nonempty_linearEquiv_mellitHHH_regular`: the value of `HHH(R_n)`.
-/

open Soergel Soergel.BimoduleComplex

namespace Supplements.Mellit

variable (k : Type) [CommRing k] (n : ℕ) (a : ℤ) (j : ℕ)

/-- The families of polynomials of degree `a + 2 j` indexed by the `j`-element sets of all the
variables but one are those indexed by the numbers below `(n - 1).choose j`. -/
noncomputable def piecesEquiv :
    ({I : Finset (Fin (n - 1)) // (I.card : ℤ) = j} →
        ((regular k n).restrictVariables (Fin.castLE (Nat.sub_le n 1))).piece (a + 2 * j) 0) ≃ₗ[k]
      (Fin ((n - 1).choose j) → polyPiece k n (a + 2 * j)) :=
  let e : ((regular k n).restrictVariables (Fin.castLE (Nat.sub_le n 1))).piece (a + 2 * j) 0 ≃ₗ[k]
      polyPiece k n (a + 2 * j) := LinearEquiv.ofEq _ _ (regular_piece_zero k n _)
  (LinearEquiv.piCongrRight fun _ => e).trans (LinearEquiv.funCongrLeft k _
    (Fintype.equivFinOfCardEq (card_finset_card_eq (n - 1) j)).symm)

/-- **Mellit's `HH(R_n) = (1 - a) ^ (n - 1) R_n`.** In Hochschild degree `j` the Hochschild
cohomology of the polynomial ring `R_n` in `n` variables is the sum of `(n - 1).choose j` copies of
`R_n` with the internal degree lowered by `2 j`: its part of internal degree `a` consists of the
families of `(n - 1).choose j` polynomials of degree `a + 2 j`, where every variable has
degree two. -/
theorem nonempty_linearEquiv_hochschildCohomology_regular :
    Nonempty (hochschildCohomology (regular k n) a j 0 ≃ₗ[k]
      (Fin ((n - 1).choose j) → polyPiece k n (a + 2 * j))) :=
  let M := (regular k n).restrictVariables (Fin.castLE (Nat.sub_le n 1))
  ⟨(cohomologyEquiv (regular k n) a j 0).symm.trans <|
    ((regular k n).mellitHochschildCohomologyEquiv (fun f _ => lact_eq_ract_regular k n f) a j
      0).trans <|
    (M.hochschildCohomologyEquivOfKoszulD (M.koszulD_eq_zero_of_xl_eq_xr fun _ => rfl) a j
      0).trans <|
    (M.hochschildCochainEquiv a j 0).trans (piecesEquiv k n a j)⟩

/-- **Mellit's `HHH(R_n) = (1 - a) ^ (n - 1) / (1 - t) ^ n`.** The triply graded homology of the
polynomial ring `R_n` in `n` variables, the bimodule of the trivial braid on `n` strands, consists
in Hochschild degree `j` of `(n - 1).choose j` copies of `R_n` with the internal degree lowered by
`2 j`. -/
theorem nonempty_linearEquiv_mellitHHH_regular :
    Nonempty (mellitHHH (regular k n) a j 0 ≃ₗ[k]
      (Fin ((n - 1).choose j) → polyPiece k n (a + 2 * j))) :=
  ⟨(mellitHHHEquiv (regular k n) (fun f _ => lact_eq_ract_regular k n f) a j 0).trans <|
    (HHH.equivOfSymmetric _ (fun _ => rfl) rfl a j 0).trans (piecesEquiv k n a j)⟩

end Supplements.Mellit
