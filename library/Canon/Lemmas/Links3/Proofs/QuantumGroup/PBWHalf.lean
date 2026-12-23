/-
The monomials in divided powers of root vectors, read in Lusztig's algebra `f`.
-/
import Canon.Bridge.Proofs.QuantumGroup.Halves
import Canon.Lemmas.SharedLemmasB.Proofs.ReducedWord
import Canon.Lemmas.Links3.Proofs.QuantumGroup.LusztigBialgebra
import Canon.Lemmas.Links3.Proofs.QuantumGroup.RootVector
import Canon.Lemmas.QuantumGroup.LusztigPBW.Opposition
import Canon.Lemmas.QuantumGroup.LusztigPBW.Orthogonal
import Canon.Lemmas.QuantumGroup.OfUq.Injective
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralDual.Orthogonality

/-!
# The PBW monomials of Lusztig's algebra `f`

The proofs read in `f` the monomials `E^(n)` of Habiro and Lê, products in decreasing order of the
divided powers of the root vectors of the operators `T_i`.  The official PBW monomials are those of
Lusztig, with the inverse operators and the order of the word.  For a longest word `(i₁, …, iₜ)`
both versions give the same set, with the official one taken at the word `(iₜ*, …, i₁*)`, where `*`
is the opposition involution.  For every reduced word the anti-automorphism of `f` that fixes the
generators exchanges the two sets.

## Main results

* `Published3.Links.PBWHalf.toUqPos_ofOther_pbwHalf`
* `Published3.Links.PBWHalf.image_range_pbwHalf`: the two sets for a longest word.
* `Published3.Links.PBWHalf.star_image_pbwMonomials`: the two sets for a reduced word.
-/

namespace Published3.Links.PBWHalf

open Finsupp QuantumGroup
open QuantumGroup.LusztigFree (vParameter)

variable {I : Type*} {C : CartanDatum I}

/-- The bar involution of `ℚ(q)` exchanges `q⁻¹` and `q`. -/
theorem map_ratFuncBar_vParameter :
    Units.map (ratFuncBar : RatFunc ℚ →* RatFunc ℚ) vParameter = genericParameter ℚ :=
  Units.ext (by simp)

/-- The map `barEmbedding` of the proofs is the official map `x ↦ x⁺`, followed by the change of
the parameter `q⁻¹` to `q`. -/
theorem genericEquiv_fieldChange_toUqPos (x : Canon.NegativeHalf C.toOther) :
    Uq.genericEquiv C (Uq.fieldChange ratFuncBar _ _ _ map_ratFuncBar_vParameter
      (LusztigAlgebraB.toUqPos C (LusztigAlgebraB.ofOther C x))) =
      Canon.NegativeHalf.barEmbedding C.toOther x := by
  induction x using LusztigBialgebra.induction_theta_mul with
  | one => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul c a ha =>
    rw [map_smul, map_smul, Uq.fieldChange_smul, map_smul, ha,
      Canon.NegativeHalf.barEmbedding_smul]
    rfl
  | theta_mul i a ha =>
    have h : LusztigAlgebraB.toUqPos C (LusztigAlgebraB.theta C i) =
        Uq.E (RatFunc ℚ) vParameter (QuantumGroup.RootDatum.rootLattice C) i :=
      FreeAlgebra.lift_ι_apply _ i
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, ha, LusztigAlgebraB.ofOther_theta, h,
      Uq.fieldChange_E, Uq.genericEquiv_E, Canon.NegativeHalf.barEmbedding_theta]

variable [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) {w : List I}

include hC

/-- The element of `f` that the proofs attach to a reduced word and exponents `n` is sent by
`x ↦ x⁺` to the monomial `E^(n)`. -/
theorem toUqPos_ofOther_pbwHalf (hw : C.IsReducedWord w) (n : Fin w.length → ℕ) :
    LusztigAlgebraB.toUqPos C (LusztigAlgebraB.ofOther C
        (Canon.NegativeHalf.pbwHalf C.toOther w n)) =
      Uq.posDividedMonomial (RatFunc ℚ) vParameter C w n := by
  have hq := LusztigAlgebraB.inv_mk0_X_pow_ne_one
  refine Uq.fieldChange_injective map_ratFuncBar_vParameter hC hq
    ((Uq.genericEquiv C).injective ?_)
  rw [genericEquiv_fieldChange_toUqPos, Canon.NegativeHalf.barEmbedding_pbwHalf
    (C.isFiniteType_toOther hC) ((SharedLemmasB.isReducedWord_toOther_iff C w).2 hw)]
  refine (RootVector.otherEquiv_posDividedMonomial C (genericParameter ℚ) w n).symm.trans
    (congrArg _ ?_)
  rw [Uq.posDividedMonomial, Uq.posDividedMonomial, map_list_prod, List.map_reverse, List.map_ofFn]
  congr 3
  funext r
  rw [Function.comp_apply, Uq.fieldChange_dividedPower, map_pow, map_ratFuncBar_vParameter,
    Uq.posRootVector, Uq.posRootVector, Uq.fieldChange_rootVectorE map_ratFuncBar_vParameter hq]

/-- **The PBW monomials of a longest word.**  The set of the proofs for a longest word `w` is the
official set for the word `w` read backwards with the opposition involution `σ` applied to its
letters. -/
theorem image_range_pbwHalf (hw : C.IsLongestWord w) {σ : I → I}
    (hσ : ∀ i, C.wordProd w (single i 1) = -single (σ i) 1) :
    LusztigAlgebraB.ofOther C '' Set.range (Canon.NegativeHalf.pbwHalf C.toOther w) =
      LusztigAlgebraB.pbwMonomials C (w.map σ).reverse := by
  refine (LusztigAlgebraB.toUq_injective hC).image_injective ?_
  rw [LusztigAlgebraB.image_toUq_pbwMonomials_reverse_map hC hw hσ, ← Set.range_comp,
    ← Set.range_comp]
  exact congrArg _ (funext (toUqPos_ofOther_pbwHalf hC hw.1))

/-- **The PBW monomials of a reduced word.**  The anti-automorphism of `f` that fixes the generators
carries the official set of a reduced word onto the set of the proofs. -/
theorem star_image_pbwMonomials (hw : C.IsReducedWord w) :
    LusztigAlgebraB.star C '' LusztigAlgebraB.pbwMonomials C w =
      LusztigAlgebraB.ofOther C '' Set.range (Canon.NegativeHalf.pbwHalf C.toOther w) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨n, hn⟩ := (LusztigAlgebraB.mem_pbwMonomials_iff_toUq_star hC w y).1 hy
    exact ⟨_, ⟨n, rfl⟩, LusztigAlgebraB.toUq_injective hC
      ((toUqPos_ofOther_pbwHalf hC hw n).trans hn.symm)⟩
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨LusztigAlgebraB.star C _,
      (LusztigAlgebraB.mem_pbwMonomials_iff_toUq_star hC w _).2 ⟨n, ?_⟩,
      LusztigAlgebraB.star_star C _⟩
    rw [LusztigAlgebraB.star_star]
    exact toUqPos_ofOther_pbwHalf hC hw n

end Published3.Links.PBWHalf
