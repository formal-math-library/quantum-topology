/-
The ordered monomials in divided powers of root vectors, from the generic quantum group to the
h-adic one.
-/
import Canon.Lemmas.QuantumGroup.UhIntegral.RootVector
import Canon.QuantumGroup.PBW

/-!
# The monomials `E^(n)`, `F^(m)` of `U_h(𝔤)` come from the generic quantum group

Let `k` be a field of characteristic zero and `t` a power series with nonzero constant
coefficient.  The homomorphism of fields `ℚ(X) → Frac k⟦h⟧` with `X⁻¹ ↦ e^{t h}` induces a ring
homomorphism from the quantum group over `ℚ(X)` at the parameter `v = X⁻¹` to the quantum group
over `Frac k⟦h⟧` at `e^{t h}`, which the comparison map `UhB.ofUq` carries on to
`Frac k⟦h⟧ ⊗ U_h(𝔤)`.  The composite sends the generators to the generators, and it sends the
ordered monomials in the divided powers of the root vectors of a word to the monomials of the
same name in `U_h(𝔤)`.

## Main results

* `QuantumGroup.UhB.ofUq_fieldChange_posDividedMonomial`: the image of `E^(n)`.
* `QuantumGroup.UhB.ofUq_fieldChange_negDividedMonomial`: the image of `F^(m)`.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] [Algebra ℚ k] {C : CartanDatum I}
  {t : k⟦X⟧}

/-- The change of the ground field `ℚ(X) → Frac k⟦X⟧` with `X⁻¹ ↦ e^{t h}`, followed by the
comparison map to `U_h(𝔤)`, carries the monomials `E^(n)` of a word in the generic quantum group
at the parameter `v = X⁻¹` to the monomials `E^(n)` of `U_h(𝔤)`. -/
theorem ofUq_fieldChange_posDividedMonomial (ht : constantCoeff t ≠ 0) (w : List I)
    (n : Fin w.length → ℕ) :
    ofUq k C t ht (Uq.fieldChange (genericHom k t ht) LusztigFree.vParameter (qFrac k t)
        (RootDatum.rootLattice C) (map_genericHom_vParameter ht)
        (Uq.posDividedMonomial (RatFunc ℚ) LusztigFree.vParameter C w n)) =
      Hadic.fracMk k (UhB k C t) (UhB.posDividedMonomial k C t w n) := by
  have h1 : Uq.fieldChange (genericHom k t ht) LusztigFree.vParameter (qFrac k t)
        (RootDatum.rootLattice C) (map_genericHom_vParameter ht)
        (Uq.posDividedMonomial (RatFunc ℚ) LusztigFree.vParameter C w n) =
      pbwDividedE (qFrac k t) C (Uq.E _ _ (RootDatum.rootLattice C))
        (Uq.F _ _ (RootDatum.rootLattice C))
        (fun i => Uq.K _ _ (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => Uq.K _ _ (RootDatum.rootLattice C) (Finsupp.single i (-1))) w n := by
    unfold Uq.posDividedMonomial pbwDividedE Uq.posRootVector
    rw [map_list_prod, List.map_reverse, List.map_ofFn]
    congr 3
    funext r
    rw [Function.comp_apply, Uq.fieldChange_dividedPower,
      Uq.fieldChange_rootVectorE _ LusztigAlgebraB.inv_mk0_X_pow_ne_one, map_pow,
      map_genericHom_vParameter]
  rw [h1]
  exact (map_pbwDividedE_eq k C t (Hadic.fracMk k (UhB k C t)) (ofUq k C t ht) _ _ _ _ _ _ _ _
    (fun i => (ofUq_E ht i).symm) (fun i => (ofUq_F ht i).symm)
    (fun i => (ofUq_K_single ht i).symm) (fun i => (ofUq_K_single_neg ht i).symm) w n).symm

/-- The change of the ground field `ℚ(X) → Frac k⟦X⟧` with `X⁻¹ ↦ e^{t h}`, followed by the
comparison map to `U_h(𝔤)`, carries the monomials `F^(m)` of a word in the generic quantum group
at the parameter `v = X⁻¹` to the monomials `F^(m)` of `U_h(𝔤)`. -/
theorem ofUq_fieldChange_negDividedMonomial (ht : constantCoeff t ≠ 0) (w : List I)
    (m : Fin w.length → ℕ) :
    ofUq k C t ht (Uq.fieldChange (genericHom k t ht) LusztigFree.vParameter (qFrac k t)
        (RootDatum.rootLattice C) (map_genericHom_vParameter ht)
        (Uq.negDividedMonomial (RatFunc ℚ) LusztigFree.vParameter C w m)) =
      Hadic.fracMk k (UhB k C t) (UhB.negDividedMonomial k C t w m) := by
  have h1 : Uq.fieldChange (genericHom k t ht) LusztigFree.vParameter (qFrac k t)
        (RootDatum.rootLattice C) (map_genericHom_vParameter ht)
        (Uq.negDividedMonomial (RatFunc ℚ) LusztigFree.vParameter C w m) =
      pbwDividedF (qFrac k t) C (Uq.E _ _ (RootDatum.rootLattice C))
        (Uq.F _ _ (RootDatum.rootLattice C))
        (fun i => Uq.K _ _ (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => Uq.K _ _ (RootDatum.rootLattice C) (Finsupp.single i (-1))) w m := by
    unfold Uq.negDividedMonomial pbwDividedF Uq.negRootVector
    rw [map_list_prod, List.map_reverse, List.map_ofFn]
    congr 3
    funext r
    rw [Function.comp_apply, Uq.fieldChange_dividedPower,
      Uq.fieldChange_rootVectorF _ LusztigAlgebraB.inv_mk0_X_pow_ne_one, map_pow,
      map_genericHom_vParameter]
  rw [h1]
  exact (map_pbwDividedF_eq k C t (Hadic.fracMk k (UhB k C t)) (ofUq k C t ht) _ _ _ _ _ _ _ _
    (fun i => (ofUq_E ht i).symm) (fun i => (ofUq_F ht i).symm)
    (fun i => (ofUq_K_single ht i).symm) (fun i => (ofUq_K_single_neg ht i).symm) w m).symm

end UhB

end QuantumGroup
