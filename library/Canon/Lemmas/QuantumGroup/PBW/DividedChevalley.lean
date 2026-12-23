/-
The monomials in divided powers of the root vectors `F_γ` as images of those of the `E_γ` under
the Chevalley involution.
-/
import Canon.QuantumGroup.PBW
import Canon.Lemmas.QuantumGroup.RMatrix.Transport
import Canon.Lemmas.QuantumGroup.DividedPower

/-!
# The monomials `F^(m)` and the Chevalley involution

In finite type and for `q` not a root of unity, each root vector `F_r` of a word is a unit
multiple of the image `ω (E_r)` of the root vector `E_r` under the Chevalley involution
(`QuantumGroup.Uq.rootVectorF_eq_zpow_smul_chevalleyHom_rootVectorE`).  Taking divided powers and
ordered products gives the same statement for the monomials of the PBW bases:

* `QuantumGroup.Uq.negDividedMonomial_eq_smul_chevalleyHom`: `F^(m) = c_m • ω (E^(m))`, with
  `c_m` the product of the `m_r`-th powers of the units of the positions;
* `QuantumGroup.Uq.exists_negDividedMonomial_eq_zpow_smul_chevalleyHom`: `c_m` is a sign times a
  power of `q`.
-/

namespace QuantumGroup

namespace Uq

open Finsupp

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I}

/-- **The monomials `F^(m)` and the Chevalley involution.**  In finite type and for `q` not a
root of unity, for every word `w` the ordered monomial `F^(m)` in the divided powers of the root
vectors `F_r` is the image under the Chevalley involution `ω` of the monomial `E^(m)` with the
same exponents, times the unit `∏_r ((-1)^(ht γ_r - 1) q^(h_d (γ_r) - d_(i_r))) ^ m_r`, where
`γ_r` is the root of the position `r`, `i_r` its letter, `ht` the height and
`h_d (γ) = ∑_j d_j γ_j`. -/
theorem negDividedMonomial_eq_smul_chevalleyHom (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (w : List I) (m : Fin w.length → ℕ) :
    negDividedMonomial k q C w m =
      ((∏ r : Fin w.length, ((-1) ^ (height (C.wordRoot w r) - 1) *
          q ^ (C.dHeight (C.wordRoot w r) - (C.d (w.get r) : ℤ))) ^ m r : kˣ) : k) •
        chevalleyHom k q (RootDatum.rootLattice C) (posDividedMonomial k q C w m) := by
  have h := prod_map_units_smul_map (chevalleyHom k q (RootDatum.rootLattice C))
    (List.ofFn fun r : Fin w.length => (((-1) ^ (height (C.wordRoot w r) - 1) *
        q ^ (C.dHeight (C.wordRoot w r) - (C.d (w.get r) : ℤ))) ^ m r,
      dividedPowerB (q ^ C.d (w.get r)) (posRootVector k q C w r) (m r))).reverse
  have hu : ∀ f : Fin w.length → kˣ, (List.ofFn f).reverse.prod = ∏ r, f r := fun f => by
    rw [List.prod_reverse, List.prod_ofFn]
  rw [List.map_reverse, List.map_reverse, List.map_reverse, List.map_ofFn, List.map_ofFn,
    List.map_ofFn, hu] at h
  refine Eq.trans (congrArg (fun l : List (Uq k q (RootDatum.rootLattice C)) => l.reverse.prod)
    (congrArg List.ofFn (funext fun r => ?_))) h
  rw [Function.comp_apply, negRootVector,
    rootVectorF_eq_zpow_smul_chevalleyHom_rootVectorE hC hq w r, map_dividedPower, dividedPowerB,
    dividedPowerB, smul_pow, smul_comm, Units.val_pow_eq_pow_val]
  rfl

/-- In finite type and for `q` not a root of unity, the monomial `F^(m)` of a word is the image
under the Chevalley involution of the monomial `E^(m)`, up to a sign and a power of `q`. -/
theorem exists_negDividedMonomial_eq_zpow_smul_chevalleyHom (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (w : List I) (m : Fin w.length → ℕ) :
    ∃ s a : ℤ, negDividedMonomial k q C w m =
      (((-1) ^ s * q ^ a : kˣ) : k) •
        chevalleyHom k q (RootDatum.rootLattice C) (posDividedMonomial k q C w m) := by
  have key : ∀ (x y : Fin w.length → ℤ), ∏ r : Fin w.length, ((-1 : kˣ) ^ x r * q ^ y r) ^ m r =
      (-1) ^ (∑ r, x r * (m r : ℤ)) * q ^ (∑ r, y r * (m r : ℤ)) := by
    intro x y
    have hp : ∀ (b : kˣ) (f : Fin w.length → ℤ), ∏ r : Fin w.length, b ^ f r = b ^ ∑ r, f r :=
      fun b f => by
        induction (Finset.univ : Finset (Fin w.length)) using Finset.cons_induction with
        | empty => simp
        | cons r t hr ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add]
    rw [← hp, ← hp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [mul_pow, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
  exact ⟨∑ r, (height (C.wordRoot w r) - 1) * (m r : ℤ),
    ∑ r, (C.dHeight (C.wordRoot w r) - (C.d (w.get r) : ℤ)) * (m r : ℤ),
    by rw [negDividedMonomial_eq_smul_chevalleyHom hC hq w m, key]⟩

end Uq

end QuantumGroup
