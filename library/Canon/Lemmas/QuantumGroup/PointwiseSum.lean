/-
Sums of operators that are finite at each vector, and operators given on the summands of a direct
sum.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.DirectSum.Module
import Canon.QuantumGroup.DividedPower

/-!
# Pointwise finite sums of operators

Let `A` be an algebra over `k` acting on a `k`-module `V`.  A family `t p` of elements of `A` of
which only finitely many act by a non-zero value on each vector defines the linear map
`x ↦ ∑ᶠ p, t p • x`, although infinitely many `t p` may be non-zero.  This is the situation of
the divided powers of locally nilpotent elements.

* `QuantumGroup.isLinearMap_finsum_smul`: such a sum is a linear map.
* `QuantumGroup.finite_support_mul_mul_smul`: for a family indexed by pairs `p = (a, c)` of the
  shape `t p = u * g (β p) * h c`, where every vector is killed by `g m` and by `h m` for large
  `m` and `β` is finite-to-one in `a`, only finitely many `t p` are non-zero at each vector.
* `QuantumGroup.exists_forall_dividedPower_smul_eq_zero`: the divided powers of a locally
  nilpotent element kill each vector from some exponent on.
* `QuantumGroup.toModule_comp_subtype_ofBijective_symm_apply`: the linear map of a module which
  is the direct sum of the submodules `W j`, given by the linear maps `φ j` on the summands, has
  the value `φ j x` at a vector `x` of `W j`.
-/

namespace QuantumGroup

section Finsum

variable {k A V : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [AddCommMonoid V]
  [Module k V] [Module A V] [IsScalarTower k A V]

/-- If only finitely many members of a family `t p` of elements of an algebra are non-zero at
each vector of a module, the sum `x ↦ ∑ᶠ p, t p • x` is a linear map. -/
theorem isLinearMap_finsum_smul {ι : Type*} (t : ι → A)
    (h : ∀ x : V, (Function.support fun p => t p • x).Finite) :
    IsLinearMap k fun x : V => ∑ᶠ p, t p • x where
  map_add x y := by
    simp only [smul_add]
    exact finsum_add_distrib (h x) (h y)
  map_smul c x := by
    simp only [smul_comm _ c]
    exact (smul_finsum' c (h x)).symm

omit [CommSemiring k] [Algebra k A] [Module k V] [IsScalarTower k A V] in
/-- Let `g` and `h` be two sequences of elements of an algebra such that every vector of a
module is killed by `g m` and by `h m` for all large `m`.  Consider a family indexed by pairs of
natural numbers whose member at `p = (a, c)` is of the shape `u * g (β p) * h c`, where for each
`c` and each bound `M` only finitely many `a` have `β (a, c) < M` and a non-zero member.  Then
only finitely many members are non-zero at each vector. -/
theorem finite_support_mul_mul_smul (g h : ℕ → A)
    (hg : ∀ y : V, ∃ N : ℕ, ∀ m, N ≤ m → g m • y = 0)
    (hh : ∀ y : V, ∃ N : ℕ, ∀ m, N ≤ m → h m • y = 0)
    (t : ℕ × ℕ → A) (β : ℕ × ℕ → ℕ) (ht : ∀ p, ∃ u : A, t p = u * g (β p) * h p.2)
    (hβ : ∀ M c : ℕ, {a : ℕ | β (a, c) < M ∧ t (a, c) ≠ 0}.Finite) (x : V) :
    (Function.support fun p : ℕ × ℕ => t p • x).Finite := by
  obtain ⟨N, hN⟩ := hh x
  choose B hB using fun c : ℕ => hg (h c • x)
  refine (Set.Finite.biUnion (Finset.range N).finite_toSet fun c _ =>
    ((hβ (B c) c).prod (Set.finite_singleton c))).subset fun p hp => ?_
  rw [Function.mem_support] at hp
  obtain ⟨u, hu⟩ := ht p
  have hc : p.2 < N := by
    by_contra hc
    exact hp (by rw [hu, mul_smul, hN p.2 (not_lt.mp hc), smul_zero])
  have hb : β p < B p.2 := by
    by_contra hb
    exact hp (by rw [hu, mul_smul, mul_smul, hB p.2 (β p) (not_lt.mp hb), smul_zero])
  have ht0 : t p ≠ 0 := fun h0 => hp (by rw [h0, zero_smul])
  exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr hc))
    (Set.mem_prod.mpr ⟨⟨hb, ht0⟩, rfl⟩)

end Finsum

section DividedPower

variable {k A V : Type*} [CommRing k] [Ring A] [Algebra k A] [AddCommGroup V] [Module k V]
  [Module A V] [IsScalarTower k A V]

/-- The divided powers `e^(m)` of an element `e` that is locally nilpotent on a module kill each
vector for all large `m`. -/
theorem exists_forall_dividedPower_smul_eq_zero (v : kˣ) {e : A}
    (he : ∀ y : V, ∃ N : ℕ, e ^ N • y = 0) (y : V) :
    ∃ N : ℕ, ∀ m, N ≤ m → dividedPowerB v e m • y = 0 := by
  obtain ⟨N, hN⟩ := he y
  refine ⟨N, fun m hm => ?_⟩
  rw [dividedPowerB, smul_assoc, ← Nat.sub_add_cancel hm, pow_add, mul_smul, hN, smul_zero,
    smul_zero]

end DividedPower

section DirectSum

variable {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V] {ι : Type*} [DecidableEq ι]

/-- Let a module be the direct sum of the submodules `W j`.  The linear map that is given on
each summand `W j` by a linear map `φ j` has the value `φ j x` at a vector `x` of `W j`. -/
theorem toModule_comp_subtype_ofBijective_symm_apply (W : ι → Submodule k V)
    (h : Function.Bijective (DirectSum.coeLinearMap W)) (φ : ι → V →ₗ[k] V) (j : ι) {x : V}
    (hx : x ∈ W j) :
    DirectSum.toModule k ι V (fun j => φ j ∘ₗ (W j).subtype)
      ((LinearEquiv.ofBijective (DirectSum.coeLinearMap W) h).symm x) = φ j x := by
  have hsymm : (LinearEquiv.ofBijective (DirectSum.coeLinearMap W) h).symm x =
      DirectSum.lof k ι (fun j => W j) j ⟨x, hx⟩ := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply, DirectSum.lof_eq_of,
      DirectSum.coeLinearMap_of]
  rw [hsymm, DirectSum.toModule_lof]
  rfl

end DirectSum

end QuantumGroup
