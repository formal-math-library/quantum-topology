import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Translation
import Canon.Lemmas.MainEquivalence.CasselmanShalika.AlcoveOrbits

/-!
# Products of monomial root points and a translation

For affine roots `(i_a, n_a)` and elements `c_a` of an algebra the loop
`x_(i_1) (c_1 t^(n_1)) ⋯ x_(i_d) (c_d t^(n_d)) t^l` over this algebra.  With the variables of a
polynomial ring it is a family of loops over an affine space, of which all others are values.

## Main definitions

* `HopfAlgebra.CellDatum.monomialLoop`, `HopfAlgebra.CellDatum.cellLoop`.

## Main results

* `HopfAlgebra.CellDatum.map_cellLoop`: the values.
* `HopfAlgebra.CellDatum.tpow_mul_cellLoop`: translations.
-/

universe u

noncomputable section

open AlgebraicGeometry (LoopGroup ArcGroup constantLoop)
open Multiplicative (ofAdd)
open LaurentSeries (mapCoeffAlgHom)

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)
  {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] {d : ℕ}
  (r : Fin d → ι × ℤ) (l : Y) (c : Fin d → R)

/-- The product of the monomial root points of a list of affine roots with given coefficients. -/
def monomialLoop : LoopGroup k H R :=
  (List.ofFn fun a => D.x (r a).1 (HahnSeries.single (r a).2 (c a))).prod

/-- Its product with a translation. -/
def cellLoop : LoopGroup k H R :=
  D.monomialLoop r c * constantLoop k H (.of k R) (D.tpow (ofAdd l))

/-- Monomials over another algebra. -/
theorem mapCoeff_single (f : R →ₐ[k] S) (n : ℤ) (x : R) :
    mapCoeffAlgHom f (HahnSeries.single n x : LaurentSeries R) = HahnSeries.single n (f x) := by
  ext m
  simp [HahnSeries.coeff_single, LaurentSeries.coeff_mapCoeffAlgHom, apply_ite f]

/-- The values of a family of products. -/
theorem map_monomialLoop (f : R →ₐ[k] S) :
    pointsMap k H (mapCoeffAlgHom f) (D.monomialLoop r c) = D.monomialLoop r (f ∘ c) := by
  rw [monomialLoop, monomialLoop, map_list_prod, List.map_ofFn]
  exact congrArg (fun v => (List.ofFn v).prod) (funext fun a =>
    (D.map_x _ _ _).trans (congrArg _ (mapCoeff_single f _ _)))

/-- The values of a family of loops. -/
theorem map_cellLoop (f : R →ₐ[k] S) :
    pointsMap k H (mapCoeffAlgHom f) (D.cellLoop r l c) = D.cellLoop r l (f ∘ c) := by
  rw [cellLoop, cellLoop, map_mul, map_monomialLoop]
  exact congrArg _ (AlgebraicGeometry.map_constantLoop k H (CommAlgCat.ofHom f) _)

/-- Over the ground field these are points of the subgroup of the affine roots. -/
theorem monomialLoop_mem_monomials {A : Set (ι × ℤ)} (h : ∀ a, r a ∈ A) (c : Fin d → k) :
    D.monomialLoop r c ∈ D.monomials A :=
  Subgroup.list_prod_mem _ (by
    simp only [List.mem_ofFn, forall_exists_index]
    rintro _ a rfl
    exact monomialRoot_le_monomials (h a) ⟨c a, rfl⟩)

/-- A translation carries a monomial root point to one of another degree. -/
theorem tpow_mul_x (y : Y) (i : ι) (n : ℤ) (x : R) :
    constantLoop k H (.of k R) (D.tpow (ofAdd y)) * D.x i (HahnSeries.single n x) =
      D.x i (HahnSeries.single (n + D.P.root' i y) x) *
        constantLoop k H (.of k R) (D.tpow (ofAdd y)) := by
  let t := ((mapCoeffAlgHom (Algebra.ofId k R) : LaurentSeries k →* LaurentSeries R)).comp
    (cocharacterPoint (D.P.toLinearMap.flip y) (LaurentSeries.unitT k))
  have e : constantLoop k H (.of k R) (D.tpow (ofAdd y)) = D.tor t := D.map_tor _ _
  rw [e, ← mul_inv_eq_iff_eq_mul, D.tor_x]
  congr 1
  have h : t (ofAdd (D.P.root i)) = HahnSeries.single (D.P.root' i y) 1 := by
    change mapCoeffAlgHom (Algebra.ofId k R) (((LaurentSeries.unitT k) ^ D.P.root' i y :
      (LaurentSeries k)ˣ) : LaurentSeries k) = _
    rw [LaurentSeries.coe_unitT_zpow, mapCoeff_single, map_one]
  rw [h, HahnSeries.single_mul_single, one_mul, add_comm]

/-- **Translations** of such loops. -/
theorem tpow_mul_cellLoop (y : Y) :
    constantLoop k H (.of k R) (D.tpow (ofAdd y)) * D.cellLoop r l c =
      D.cellLoop (fun a => ((r a).1, (r a).2 + D.P.root' (r a).1 y)) (l + y) c := by
  have key (L : List (Fin d)) : constantLoop k H (.of k R) (D.tpow (ofAdd y)) *
      (L.map fun a => D.x (r a).1 (HahnSeries.single (r a).2 (c a))).prod =
      (L.map fun a => D.x (r a).1 (HahnSeries.single ((r a).2 + D.P.root' (r a).1 y) (c a))).prod *
        constantLoop k H (.of k R) (D.tpow (ofAdd y)) := by
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mul_assoc, D.tpow_mul_x,
        mul_assoc, ih, mul_assoc]
  rw [cellLoop, cellLoop, monomialLoop, monomialLoop, List.ofFn_eq_map, List.ofFn_eq_map,
    ← mul_assoc, key, mul_assoc]
  refine congrArg _ ?_
  rw [add_comm, ofAdd_add, map_mul]
  exact (map_mul (pointsMap k H (mapCoeffAlgHom (Algebra.ofId k R))) _ _).symm

end HopfAlgebra.CellDatum
