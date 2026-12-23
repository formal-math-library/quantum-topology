import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Field.GeomSum

/-!
# Algebras graded by an automorphism of finite order

Let `θ` be an algebra endomorphism of a complex algebra `M` with `θ ^ n = 1`, and let `u` be a
unit of `M` with `θ u = ζ u` for a primitive `n`-th root of unity `ζ`. Then `M` is the direct sum
of the subspaces `M^θ u ^ c`, `c < n`, where `M^θ` is the algebra of the fixed points of `θ`, and
the powers of `u` normalise `M^θ`: the algebra `M` is the crossed product of `M^θ` by the cyclic
group of order `n`, in algebraic form.

The file only provides lemmas; it defines no notion of the library.

## Main results

* `Subfactor.exists_eq_sum_mul_pow_of_map_eq_smul`: every element is `∑ c < n, a c * u ^ c` with
  coefficients fixed by `θ`.
* `Subfactor.eq_zero_of_sum_mul_pow_eq_zero`: the coefficients are unique.
* `Subfactor.map_mul_mul_inv_of_map_eq_smul`: conjugation by a unit that `θ` multiplies by a
  scalar keeps the fixed points of `θ`.
-/

namespace Subfactor

variable {M : Type*} [Ring M] [Algebra ℂ M]

/-- An algebra endomorphism that multiplies a unit by a nonzero scalar divides its inverse by
this scalar. -/
theorem map_units_inv_of_map_eq_smul (θ : M →ₐ[ℂ] M) {ξ : ℂ} (hξ : ξ ≠ 0) (w : Mˣ)
    (hw : θ ↑w = ξ • (↑w : M)) : θ ↑w⁻¹ = ξ⁻¹ • (↑w⁻¹ : M) := by
  have h1 : θ ↑w * θ ↑w⁻¹ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  rw [hw, smul_mul_assoc] at h1
  have h2 := congrArg (fun t : M => ξ⁻¹ • ((↑w⁻¹ : M) * t)) h1
  simp only [mul_smul_comm, Units.inv_mul_cancel_left, smul_smul, inv_mul_cancel₀ hξ, one_smul,
    mul_one] at h2
  exact h2

/-- Let `θ` be an algebra endomorphism with `θ ^ n = 1` and `ξ` an `n`-th root of unity. Then
`θ` multiplies `∑ j < n, ξ ^ j • θ ^ j m` by `ξ⁻¹`. -/
theorem map_sum_pow_smul_iterate (θ : M →ₐ[ℂ] M) {n : ℕ} (hθ : ∀ x, θ^[n] x = x) {ξ : ℂ}
    (hξ0 : ξ ≠ 0) (hξ : ξ ^ n = 1) (m : M) :
    θ (∑ j ∈ Finset.range n, ξ ^ j • θ^[j] m) =
      ξ⁻¹ • ∑ j ∈ Finset.range n, ξ ^ j • θ^[j] m := by
  have h1 : ∀ j : ℕ, θ (ξ ^ j • θ^[j] m) = ξ⁻¹ • (ξ ^ (j + 1) • θ^[j + 1] m) := by
    intro j
    rw [map_smul, smul_smul, pow_succ', ← mul_assoc, inv_mul_cancel₀ hξ0, one_mul,
      Function.iterate_succ_apply']
  have h2 : ∑ j ∈ Finset.range n, ξ ^ (j + 1) • θ^[j + 1] m =
      ∑ j ∈ Finset.range n, ξ ^ j • θ^[j] m := by
    have h3 := Finset.sum_range_succ' (fun j => ξ ^ j • θ^[j] m) n
    have h4 := Finset.sum_range_succ (fun j => ξ ^ j • θ^[j] m) n
    rw [h3] at h4
    simp only [hξ, hθ m, pow_zero, Function.iterate_zero, id_eq] at h4
    exact add_right_cancel h4
  rw [map_sum, Finset.sum_congr rfl (fun j _ => h1 j), ← Finset.smul_sum, h2]

/-- For a primitive `n`-th root of unity `ζ`, the sum over `c < n` of the sums
`∑ j < n, (ζ⁻¹ ^ c) ^ j • θ ^ j m` is `n • m`. -/
theorem sum_sum_pow_smul_iterate (θ : M → M) {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (m : M) :
    ∑ c ∈ Finset.range n, ∑ j ∈ Finset.range n, ((ζ⁻¹) ^ c) ^ j • θ^[j] m = (n : ℂ) • m := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  rw [Finset.sum_comm]
  have h1 : ∀ j ∈ Finset.range n, ∑ c ∈ Finset.range n, ((ζ⁻¹) ^ c) ^ j • θ^[j] m =
      if j = 0 then (n : ℂ) • m else 0 := by
    intro j hj
    rw [← Finset.sum_smul]
    by_cases hj0 : j = 0
    · subst hj0
      simp
    · rw [if_neg hj0]
      have hx1 : (ζ⁻¹) ^ j ≠ 1 :=
        hζ.inv.pow_ne_one_of_pos_of_lt hj0 (Finset.mem_range.1 hj)
      have hxn : ((ζ⁻¹) ^ j) ^ n = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hζ.inv.pow_eq_one, one_pow]
      have h2 : ∑ c ∈ Finset.range n, ((ζ⁻¹) ^ c) ^ j = 0 := by
        have h3 : ∀ c ∈ Finset.range n, ((ζ⁻¹) ^ c) ^ j = ((ζ⁻¹) ^ j) ^ c := fun c _ =>
          pow_right_comm _ _ _
        rw [Finset.sum_congr rfl h3, geom_sum_eq hx1, hxn, sub_self, zero_div]
      rw [h2, zero_smul]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq', if_pos (Finset.mem_range.2 hn)]

/-- Let `θ` be an algebra endomorphism of `M` with `θ ^ n = 1` and `u` a unit with `θ u = ζ u`
for a primitive `n`-th root of unity `ζ`. Then every element of `M` is a combination of the
powers `u ^ c`, `c < n`, with coefficients fixed by `θ`. -/
theorem exists_eq_sum_mul_pow_of_map_eq_smul (θ : M →ₐ[ℂ] M) {n : ℕ} (hn : n ≠ 0)
    (hθ : ∀ x, θ^[n] x = x) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (u : Mˣ)
    (hu : θ ↑u = ζ • (↑u : M)) (m : M) :
    ∃ a : Fin n → M, (∀ c, θ (a c) = a c) ∧ m = ∑ c, a c * ↑(u ^ (c : ℕ)) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hpow : ∀ c : ℕ, θ ↑(u ^ c) = ζ ^ c • (↑(u ^ c) : M) := fun c => by
    rw [Units.val_pow_eq_pow_val, map_pow, hu, smul_pow]
  refine ⟨fun c => ((n : ℂ)⁻¹ • ∑ j ∈ Finset.range n, ((ζ⁻¹) ^ (c : ℕ)) ^ j • θ^[j] m) *
    ↑(u ^ (c : ℕ))⁻¹, fun c => ?_, ?_⟩
  · rw [map_mul, map_smul, map_sum_pow_smul_iterate θ hθ (pow_ne_zero _ (inv_ne_zero hζ0))
        (by rw [← pow_mul, mul_comm, pow_mul, hζ.inv.pow_eq_one, one_pow]),
      map_units_inv_of_map_eq_smul θ (pow_ne_zero _ hζ0) _ (hpow c)]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    rw [inv_pow, inv_inv, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ hζ0), mul_one]
  · have h1 : ∀ c : Fin n, ((n : ℂ)⁻¹ • ∑ j ∈ Finset.range n,
        ((ζ⁻¹) ^ (c : ℕ)) ^ j • θ^[j] m) * ↑(u ^ (c : ℕ))⁻¹ * ↑(u ^ (c : ℕ)) =
        (n : ℂ)⁻¹ • ∑ j ∈ Finset.range n, ((ζ⁻¹) ^ (c : ℕ)) ^ j • θ^[j] m := fun c => by
      rw [mul_assoc, Units.inv_mul, mul_one]
    rw [Finset.sum_congr rfl (fun c _ => h1 c),
      Fin.sum_univ_eq_sum_range
        (fun c => (n : ℂ)⁻¹ • ∑ j ∈ Finset.range n, ((ζ⁻¹) ^ c) ^ j • θ^[j] m) n,
      ← Finset.smul_sum, sum_sum_pow_smul_iterate (⇑θ) hζ m, smul_smul, inv_mul_cancel₀ hn0,
      one_smul]

/-- Let `θ` be an algebra endomorphism of `M` and `u` a unit with `θ u = ζ u` for a primitive
`n`-th root of unity `ζ`. Then the sum of the subspaces `M^θ u ^ c`, `c < n`, is direct: a
combination of the powers `u ^ c` with coefficients fixed by `θ` vanishes only when all the
coefficients vanish. -/
theorem eq_zero_of_sum_mul_pow_eq_zero (θ : M →ₐ[ℂ] M) {n : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (u : Mˣ) (hu : θ ↑u = ζ • (↑u : M)) (a : Fin n → M)
    (ha : ∀ c, θ (a c) = a c) (h : ∑ c, a c * ↑(u ^ (c : ℕ)) = 0) (c : Fin n) : a c = 0 := by
  classical
  have hpow : ∀ c : ℕ, θ ↑(u ^ c) = ζ ^ c • (↑(u ^ c) : M) := fun c => by
    rw [Units.val_pow_eq_pow_val, map_pow, hu, smul_pow]
  have hmem : ∀ c : Fin n, a c * ↑(u ^ (c : ℕ)) ∈
      Module.End.eigenspace θ.toLinearMap (ζ ^ (c : ℕ)) := by
    intro c
    rw [Module.End.mem_eigenspace_iff]
    show θ (a c * ↑(u ^ (c : ℕ))) = _
    rw [map_mul, ha c, hpow, mul_smul_comm]
  have hind : iSupIndep fun c : Fin n => Module.End.eigenspace θ.toLinearMap (ζ ^ (c : ℕ)) :=
    (Module.End.eigenspaces_iSupIndep θ.toLinearMap).comp
      (fun c c' hcc => Fin.ext (hζ.pow_inj c.2 c'.2 hcc))
  have h1 : a c * ↑(u ^ (c : ℕ)) = -∑ c' ∈ Finset.univ.erase c, a c' * ↑(u ^ (c' : ℕ)) := by
    rw [eq_neg_iff_add_eq_zero,
      Finset.add_sum_erase Finset.univ (fun c' => a c' * ↑(u ^ (c' : ℕ))) (Finset.mem_univ c)]
    exact h
  have h2 : a c * ↑(u ^ (c : ℕ)) ∈
      ⨆ (c' : Fin n) (_ : c' ≠ c), Module.End.eigenspace θ.toLinearMap (ζ ^ (c' : ℕ)) := by
    rw [h1]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun c' hc' => ?_)
    exact Submodule.mem_iSup_of_mem c' (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hc')
      (hmem c'))
  have h3 := Submodule.disjoint_def.1 (hind c) _ (hmem c) h2
  have h4 := congrArg (fun t : M => t * ↑(u ^ (c : ℕ))⁻¹) h3
  simpa only [mul_assoc, Units.mul_inv, mul_one, zero_mul] using h4

/-- Let `θ` be an algebra endomorphism of `M` and `w` a unit that `θ` multiplies by a nonzero
scalar. Then conjugation by `w` keeps the fixed points of `θ`. -/
theorem map_mul_mul_inv_of_map_eq_smul (θ : M →ₐ[ℂ] M) {ξ : ℂ} (hξ : ξ ≠ 0) (w : Mˣ)
    (hw : θ ↑w = ξ • (↑w : M)) {a : M} (ha : θ a = a) :
    θ (↑w * a * ↑w⁻¹) = ↑w * a * ↑w⁻¹ ∧ θ (↑w⁻¹ * a * ↑w) = ↑w⁻¹ * a * ↑w := by
  have hw' := map_units_inv_of_map_eq_smul θ hξ w hw
  constructor
  · rw [map_mul, map_mul, hw, hw', ha, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_inv_cancel₀ hξ, one_smul]
  · rw [map_mul, map_mul, hw, hw', ha, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
      inv_mul_cancel₀ hξ, one_smul]

end Subfactor
