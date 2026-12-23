import Canon.Lemmas.AlgebraicGeometry.GluedSpectra
import Canon.Lemmas.OblomkovRozansky.QuotientFunctions

/-!
# The free flag Hilbert scheme as a scheme

The quotient of the stable triples by the free action of `B` is glued from the spectra of the rings
of the functions on the intersections of charts that `B` fixes.

## Main definitions

* `OblomkovRozansky.freeHilbertScheme n`: the free flag Hilbert scheme.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MatrixFactorization

namespace OblomkovRozansky

open FreeTriple

variable {n : ℕ}

instance : SemilatticeSup (ChartSet n) :=
  Subtype.semilatticeSup fun _ _ hJ _ => hJ.mono Finset.subset_union_left

variable (n) in
/-- The functions on the charts of the quotient and their intersections. -/
def quotientRings : ChartSet n ⥤ CommRingCat.{0} where
  obj J := .of (quotientFunctions J.1)
  map h := CommRingCat.ofHom (quotientRestrict (leOfHom h)).toRingHom

/-- The function that cuts the charts of `K` out of those of `J`. -/
def chartOverlap (J K : ChartSet n) : (quotientRings n).obj J :=
  overlap J.1 K.1

theorem overlap_mul (I J K : Finset (ChartIndex n)) :
    overlap I (J ∪ K) * overlap I (J ∩ K) = overlap I J * overlap I K := by
  refine Subtype.ext (funext fun p => ?_)
  show (overlap I (J ∪ K)).1 p * (overlap I (J ∩ K)).1 p = (overlap I J).1 p * (overlap I K).1 p
  simp only [overlap_apply]
  rw [div_mul_div_comm, div_mul_div_comm, ← mul_pow, ← mul_pow, ← pow_add, ← pow_add,
    Finset.card_union_add_card_inter, ← map_mul, ← map_mul]
  congr 3
  exact Finset.prod_union_inter

instance : GluedSpectra.IsAtlas (quotientRings n) chartOverlap where
  away {J _} h := isLocalization_quotientFunctions (leOfHom h) J.2
  dvd {I J K} _ _ := ⟨overlap I.1 (J.1 ∩ K.1), (overlap_mul I.1 J.1 K.1).symm⟩

variable (n) in
/-- The free flag Hilbert scheme: the quotient of the stable triples by the free action of `B`
(`FreeHilbertQuotient.exists_quotient`: the quotient map, its fibres and its universal property).

See more: oblomkov-rozansky-knot-homology-sheaves p.6; the affine charts p.15
Convention: the quotient by the free action is glued from the spectra of the rings of `B`-invariant functions on the charts. -/
abbrev freeHilbertScheme : Scheme.{0} :=
  GluedSpectra.glued (quotientRings n)

end OblomkovRozansky
