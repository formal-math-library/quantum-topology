/-
Signs of weights of vectors killed by lowering operators in finite-dimensional representations.
-/
import Canon.Lemmas.Crystal.Sl2Triple
import Canon.Lemmas.QuantumGroup.Presentation

/-!
# Vectors killed by a lowering operator

In a finite-dimensional representation of a quantum `sl₂`-triple whose parameter is not a root of
unity, a vector of positive weight killed by `F` is zero, and so is a vector of weight zero killed
by `F` that is the image under `F` of a vector of weight two.

* `QuantumGroup.Uq.isQuantumSl2Triple_algHom`: the triple of a simple root in a representation.
* `QuantumGroup.IsQuantumSl2Triple.eq_zero_of_F_of_pos`.
* `QuantumGroup.IsQuantumSl2Triple.F_apply_eq_zero_of_weight_two`.
-/

namespace QuantumGroup

namespace Uq

variable {I Λ k : Type*} [AddCommGroup Λ] [Field k] {q : kˣ} {C : CartanDatum I}
  {R : LatticeDatum C Λ} {V : Type*} [AddCommGroup V] [Module k V]

/-- The generators of a simple root act by a quantum `sl₂`-triple in every representation. -/
theorem isQuantumSl2Triple_algHom (ρ : Uq k q R →ₐ[k] Module.End k V) (i : I) :
    IsQuantumSl2Triple (q ^ C.d i) (ρ (E k q R i)) (ρ (F k q R i)) (ρ (K k q R (R.root i)))
      (ρ (K k q R (-R.root i))) where
  K_mul_K' := by rw [← map_mul, K_mul_K_neg, map_one]
  K'_mul_K := by rw [← map_mul, K_neg_mul_K, map_one]
  K_mul_E := by
    rw [← map_mul, K_mul_E, map_smul, map_mul, R.pairing_root, C.cartan_diag, zpow_mul,
      zpow_natCast]
    rfl
  K_mul_F := by
    rw [← map_mul, K_mul_F, map_smul, map_mul, R.pairing_root, C.cartan_diag, zpow_neg,
      zpow_mul, zpow_natCast]
    rfl
  E_mul_F := by
    rw [← map_mul, ← map_mul, ← map_sub, E_mul_F_sub, map_smul, map_sub]

end Uq

namespace IsQuantumSl2Triple

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {p : kˣ} {E F K K' : Module.End k V}

/-- A vector of positive weight killed by `F` is zero. -/
theorem eq_zero_of_F_of_pos (h : IsQuantumSl2Triple p E F K K')
    (hp : ∀ m : ℤ, m ≠ 0 → p ^ m ≠ 1) {m : ℤ} (hm : 0 < m) {x : V}
    (hK : K x = ((p ^ m : kˣ) : k) • x) (hF : F x = 0) : x = 0 := by
  have hpN : ∀ n : ℕ, n ≠ 0 → p ^ n ≠ 1 := fun n hn h1 =>
    hp n (by exact_mod_cast hn) (by rw [zpow_natCast]; exact h1)
  obtain ⟨N, hN⟩ := h.isNilpotent_E hpN
  refine h.swap.eq_zero_of_E_apply_eq_zero_of_neg hp (fun v => ⟨N, by rw [hN]; rfl⟩)
    (m := -m) (by omega) ?_ hF
  rw [h.K'_apply_of_K_apply hK, zpow_neg, Units.val_inv_eq_inv_val]

/-- The image under `F` of a vector of weight two is zero when `F` kills it. -/
theorem F_apply_eq_zero_of_weight_two (h : IsQuantumSl2Triple p E F K K')
    (hp : ∀ m : ℤ, m ≠ 0 → p ^ m ≠ 1) {y : V}
    (hK : K y = ((p ^ (2 : ℤ) : kˣ) : k) • y) (hFF : F (F y) = 0) : F y = 0 := by
  have hpN : ∀ n : ℕ, n ≠ 0 → p ^ n ≠ 1 := fun n hn h1 =>
    hp n (by exact_mod_cast hn) (by rw [zpow_natCast]; exact h1)
  have hx : K (F y) = ((p ^ (0 : ℤ) : kˣ) : k) • F y := h.K_apply_F_apply 2 y hK
  have hEx : E (F y) = 0 := by
    refine h.eq_zero_of_F_of_pos hp two_pos (by simpa using h.K_apply_E_apply 0 _ hx) ?_
    have h1 := h.E_apply_F_apply_sub hp 0 _ hx
    rw [hFF, map_zero, qInt_zero, zero_smul, zero_sub, neg_eq_zero] at h1
    exact h1
  have step : ∀ r, (E ^ (r + 1)) y = 0 → (E ^ r) y = 0 := by
    intro r hr
    have key := congrArg (fun f : Module.End k V => f y) (h.swap.E_mul_F_pow r)
    have h2 : (E ^ (r + 1)) (F y) = 0 := by
      rw [pow_succ, Module.End.mul_apply, hEx, map_zero]
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, hr, h2, map_zero,
      sub_zero, smul_zero, hK, h.K'_apply_of_K_apply hK, map_smul, smul_smul, ← sub_smul] at key
    refine (smul_eq_zero.1 key.symm).resolve_left (mul_ne_zero (pow_sub_inv_pow_ne_zero hpN r) ?_)
    intro h3
    have hp0 : (p : k) ≠ 0 := p.ne_zero
    refine hpN (2 * (r + 2)) (by omega) (Units.ext ?_)
    simp only [inv_pow, zpow_ofNat, Units.val_pow_eq_pow_val] at h3
    field_simp at h3
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    linear_combination -h3
  obtain ⟨N, hN⟩ := h.isNilpotent_E hpN
  have h0 : ∀ r, (E ^ r) y = 0 → y = 0 := by
    intro r
    induction r with
    | zero => intro h; simpa using h
    | succ r ih => exact fun h => ih (step r h)
  rw [h0 N (by rw [hN]; rfl), map_zero]

end IsQuantumSl2Triple

end QuantumGroup
