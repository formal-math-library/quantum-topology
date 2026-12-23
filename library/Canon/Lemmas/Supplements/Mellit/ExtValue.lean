import Canon.Lemmas.Supplements.Mellit.LiteralExt
import Canon.Lemmas.Supplements.Mellit.Regular

/-!
# Mellit's value for the polynomial ring is not an `Ext` over the square over `R^S`

Let `R^S` be the symmetric polynomials in `R = k[x_1, …, x_n]`. Mellit's paper has
`HH(R_n) = (1 - a) ^ (n - 1) R_n`, so for two or more variables the Hochschild cohomology of degree one
of `R` is not zero. The `Ext` of degree one of `R` by `R` over `R ⊗_{R^S} R` is zero. So the value of
the paper is that of the complex with terms `Λ^p V ⊗ R ⊗_{R^S} R`, and not that of this `Ext`.

## Main results

* `Supplements.Mellit.nontrivial_hochschildCohomology_and_subsingleton_ext`.
-/

open Soergel

namespace Supplements.Mellit

/-- For two or more variables the Hochschild cohomology of degree one of `R` is not zero, as in
Mellit's `HH(R_n) = (1 - a) ^ (n - 1) R_n`, while the `Ext` of degree one of `R` by `R` over
`R ⊗_{R^S} R` is zero. -/
theorem nontrivial_hochschildCohomology_and_subsingleton_ext (k : Type) [CommRing k] [Nontrivial k]
    {n : ℕ} (hn : 2 ≤ n) :
    Nontrivial (hochschildCohomology (regular k n) (-2) 1 0) ∧
      Subsingleton (CategoryTheory.Abelian.Ext (unitModule k n) (unitModule k n) 1) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_hochschildCohomology_regular k n (-2) 1
  have : Nonempty (Fin ((n - 1).choose 1)) := ⟨⟨0, by rw [Nat.choose_one_right]; omega⟩⟩
  have : Nontrivial (polyPiece k n (-2 + 2 * (1 : ℕ))) :=
    ⟨⟨.C 1, C_mem_polyPiece k n 1⟩, 0, fun h => one_ne_zero (α := MvPolynomial (Fin n) k)
      (congrArg Subtype.val h)⟩
  exact ⟨e.toEquiv.nontrivial, subsingleton_ext_one_unitModule k n⟩

end Supplements.Mellit
