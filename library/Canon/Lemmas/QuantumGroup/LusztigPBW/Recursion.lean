/-
Recursion of the PBW monomials of Lusztig's algebra `f` along a reduced word.
-/
import Canon.Lemmas.QuantumGroup.LusztigPositive
import Canon.Lemmas.QuantumGroup.LusztigBridge.Braid
import Canon.Lemmas.QuantumGroup.LusztigPBW.BraidSubstInv
import Canon.Lemmas.Crystal.LusztigString

/-!
# Recursion of the PBW monomials of `f`

Let `C` be a Cartan datum of finite type, `f` Lusztig's algebra over `ℚ(q)`, identified by
`LusztigAlgebraB.toUq` with the positive part of the quantum group `U` at `v = q⁻¹`, and
`τ_i = LusztigAlgebraB.braidInv hC i` the operator of `f` that is Lusztig's `T'_{i,-1}` on the
kernel of `r_i`.  The PBW monomials of a word `w = (i_1, …, i_N)` are the elements
`θ_{i_1}^(c_1) · τ_{i_1}(θ_{i_2}^(c_2)) · τ_{i_1} τ_{i_2}(θ_{i_3}^(c_3)) ⋯`.

* `LusztigAlgebraB.eq_one_of_mem_pbwMonomials_nil`: the only PBW monomial of the empty word
  is `1`.
* `LusztigAlgebraB.derRight_eq_zero_of_mem_pbwMonomials`: if `i :: u` is a reduced word, the PBW
  monomials of `u` lie in the kernel of `r_i`.
* `LusztigAlgebraB.mem_pbwMonomials_cons_iff`: if `i :: u` is a reduced word, the PBW monomials
  of `i :: u` are the products `θ_i^(c) · τ_i p'` with `p'` a PBW monomial of `u`.

The proofs take place in `U`, where the ordered products of Lusztig's root vectors are the
images under the anti-involution `σ` of the monomials of the operators `T_i`
(`Uq.prod_dividedPower_rootVectorInv_eq_sigma`) and satisfy the recursion
`Uq.prod_dividedPower_rootVectorInv_cons`.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

open Finsupp

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

omit [DecidableEq I] in
/-- The PBW monomials of `f` attached to a word are the elements whose image in `U` is an
ordered product of divided powers of the root vectors of the word, with the torus elements of
`U` written on the basis of the root lattice. -/
theorem mem_pbwMonomials_iff_single (hC : C.IsFiniteType) (u : List I) (p : LusztigAlgebraB C) :
    p ∈ pbwMonomials C u ↔ ∃ c : Fin u.length → ℕ, toUq hC p =
      (List.ofFn fun r : Fin u.length =>
        dividedPowerB ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ ^ C.d (u.get r))
          (rootVectorInv (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
            inv_mk0_X_pow_ne_one C
            (Uq.E (RatFunc ℚ) _ (RootDatum.rootLattice C))
            (Uq.F (RatFunc ℚ) _ (RootDatum.rootLattice C))
            (fun j => Uq.K (RatFunc ℚ) _ (RootDatum.rootLattice C) (single j 1))
            (fun j => Uq.K (RatFunc ℚ) _ (RootDatum.rootLattice C) (single j (-1))) u r)
          (c r)).prod := by
  rw [mem_pbwMonomials_iff hC]
  simp only [LatticeDatum.rootLattice_root, ← single_neg]

/-- The only PBW monomial of the empty word is `1`. -/
theorem eq_one_of_mem_pbwMonomials_nil (hC : C.IsFiniteType) {p : LusztigAlgebraB C}
    (hp : p ∈ pbwMonomials C []) : p = 1 := by
  obtain ⟨c, hc⟩ := (mem_pbwMonomials_iff hC [] p).mp hp
  refine toUq_injective hC ?_
  rw [hc, map_one]
  rfl

/-- If `i :: u` is a reduced word, the PBW monomials of `u` lie in the kernel of Lusztig's
`r_i`: they are the images under `*` of elements of the kernel of `_i r`. -/
theorem derRight_eq_zero_of_mem_pbwMonomials (hC : C.IsFiniteType) {i : I} {u : List I}
    (hu : C.IsReducedWord (i :: u)) {p : LusztigAlgebraB C} (hp : p ∈ pbwMonomials C u) :
    derRight C i p = 0 := by
  obtain ⟨c, hc⟩ := (mem_pbwMonomials_iff_single hC u p).mp hp
  rw [Uq.prod_dividedPower_rootVectorInv_eq_sigma] at hc
  obtain ⟨hpos, hder⟩ := Uq.pbwDividedE_mem_kerL hC inv_mk0_X_pow_ne_one hu c
  rw [← range_toUq hC] at hpos
  obtain ⟨y, hy⟩ := hpos
  rw [AlgHom.toLinearMap_apply] at hy
  rw [← hy, ← toUq_star] at hc
  have hy0 : der C i y = 0 := by
    refine toUq_injective hC ?_
    rw [toUq_der, hy, map_zero]
    exact hder
  rw [toUq_injective hC hc, derRight_star, hy0, map_zero]

/-- The image in `U` of the product `θ_i^(c) · τ_i p'`, for `p'` in the kernel of `r_i`, is
`E_i^(c) · σ T_i σ (p')`. -/
theorem toUq_dividedPower_theta_mul_braidInv (hC : C.IsFiniteType) (i : I) (c : ℕ)
    {p' : LusztigAlgebraB C} (hp' : derRight C i p' = 0) :
    toUq hC (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) c * braidInv hC i p') =
      dividedPowerB ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ ^ C.d i)
          (Uq.E (RatFunc ℚ) _ (RootDatum.rootLattice C) i) c *
        Uq.sigma (RatFunc ℚ) _ (RootDatum.rootLattice C)
          (Uq.braid (RatFunc ℚ) _ hC inv_mk0_X_pow_ne_one i
            (Uq.sigma (RatFunc ℚ) _ (RootDatum.rootLattice C) (toUq hC p'))) := by
  rw [map_mul, toUq_dividedPower, toUq_theta, toUq_braidInv hC i hp', inv_pow, dividedPower_inv]

/-- **Recursion of the PBW monomials.**  If `i :: u` is a reduced word, the PBW monomials of
`i :: u` are the products `θ_i^(c) · τ_i p'` of a divided power of `θ_i` and the image under
`τ_i = T'_{i,-1}` of a PBW monomial `p'` of `u`. -/
theorem mem_pbwMonomials_cons_iff (hC : C.IsFiniteType) {i : I} {u : List I}
    (hu : C.IsReducedWord (i :: u)) (p : LusztigAlgebraB C) :
    p ∈ pbwMonomials C (i :: u) ↔ ∃ (c : ℕ) (p' : LusztigAlgebraB C), p' ∈ pbwMonomials C u ∧
      p = dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) c * braidInv hC i p' := by
  constructor
  · intro hp
    obtain ⟨c, hc⟩ := (mem_pbwMonomials_iff_single hC (i :: u) p).mp hp
    rw [Uq.prod_dividedPower_rootVectorInv_cons hC inv_mk0_X_pow_ne_one,
      Uq.prod_dividedPower_rootVectorInv_eq_sigma] at hc
    obtain ⟨hpos, -⟩ := Uq.pbwDividedE_mem_kerL hC inv_mk0_X_pow_ne_one hu fun r => c r.succ
    rw [← range_toUq hC] at hpos
    obtain ⟨y, hy⟩ := hpos
    rw [AlgHom.toLinearMap_apply] at hy
    have hmem : star C y ∈ pbwMonomials C u := by
      rw [mem_pbwMonomials_iff_single hC]
      exact ⟨fun r => c r.succ, by
        rw [toUq_star, hy, Uq.prod_dividedPower_rootVectorInv_eq_sigma]⟩
    refine ⟨c 0, star C y, hmem, toUq_injective hC ?_⟩
    rw [toUq_dividedPower_theta_mul_braidInv hC i (c 0)
      (derRight_eq_zero_of_mem_pbwMonomials hC hu hmem), toUq_star, hy, hc]
  · rintro ⟨c, p', hp', rfl⟩
    obtain ⟨c', hc'⟩ := (mem_pbwMonomials_iff_single hC u p').mp hp'
    rw [mem_pbwMonomials_iff_single hC]
    refine ⟨Fin.cons c c', ?_⟩
    rw [toUq_dividedPower_theta_mul_braidInv hC i c
      (derRight_eq_zero_of_mem_pbwMonomials hC hu hp'), hc',
      Uq.prod_dividedPower_rootVectorInv_cons hC inv_mk0_X_pow_ne_one]
    simp only [Fin.cons_zero, Fin.cons_succ]

end LusztigAlgebraB

end QuantumGroup
