import Canon.Lemmas.ClassicalLanglands.CurveField.Approximation
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Loops

/-!
# Weak approximation by Laurent series

A field `K` embedded in `k((t))` in finitely many ways, with elements of order one, is dense in the
product as soon as polar parts can be prescribed. For the expansions of a function field at
different places this is the weak approximation theorem.

## Main results

* `LaurentSeries.exists_forall_sub_mem_degreeGE`: from polar parts to all coefficients.
* `CurveField.exists_forall_sub_mem_degreeGE`: expansions at finitely many places.
-/

open AlgebraicSet LaurentSeries

namespace LaurentSeries

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The coefficients of a constant multiple. -/
theorem coeff_algebraMap_mul (c : k) (r : LaurentSeries k) (n : ℤ) :
    (algebraMap k (LaurentSeries k) c * r).coeff n = c * r.coeff n := by
  have : algebraMap k (LaurentSeries k) c = HahnSeries.C c := by
    rw [← HahnSeries.ofPowerSeries_C, ← PowerSeries.algebraMap_eq]
    exact ((ofPowerSeriesAlgHom k k).commutes c).symm
  rw [this, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

/-- A field with an element of order one has elements of all orders. -/
theorem exists_order_map_eq {ψ : K →ₐ[k] LaurentSeries k} {t : K} (ht : (ψ t).order = 1) (n : ℤ) :
    ∃ a, a ≠ 0 ∧ (ψ a).order = n := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ht
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact ⟨t ^ m, pow_ne_zero _ ht0, by simp [ht]⟩
  · refine ⟨(t ^ m)⁻¹, inv_ne_zero (pow_ne_zero _ ht0), ?_⟩
    have h := HahnSeries.order_mul ((map_ne_zero ψ).2 (pow_ne_zero m ht0))
      ((map_ne_zero ψ).2 (inv_ne_zero (pow_ne_zero m ht0)))
    rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero _ ht0), map_one, HahnSeries.order_one, map_pow,
      HahnSeries.order_pow, ht] at h
    simp at h ⊢
    omega

/-- A field with an element of order one is dense in the Laurent series. -/
theorem exists_map_sub_mem_degreeGE {ψ : K →ₐ[k] LaurentSeries k} {t : K} (ht : (ψ t).order = 1)
    (r : LaurentSeries k) (n : ℤ) : ∃ a, ψ a - r ∈ degreeGE (k := k) n := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, r ∈ degreeGE (k := k) (n - m) :=
    ⟨(n - r.order).toNat, fun j hj => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩
  induction m generalizing r with
  | zero => exact ⟨0, by simpa using neg_mem hm⟩
  | succ m ih =>
    obtain ⟨l, hl'⟩ : ∃ l, l = n - (m + 1 : ℕ) := ⟨_, rfl⟩
    rw [← hl'] at hm
    obtain ⟨b, hb, hl⟩ := exists_order_map_eq ht l
    have hc : (ψ b).coeff l ≠ 0 := fun h =>
      (map_ne_zero ψ).2 hb (HahnSeries.coeff_order_eq_zero.1 (hl ▸ h))
    let b' := algebraMap k K (r.coeff l / (ψ b).coeff l) * b
    obtain ⟨a, ha⟩ := ih (r - ψ b') fun j hj => by
      rw [HahnSeries.coeff_sub, map_mul, AlgHom.commutes, coeff_algebraMap_mul]
      rcases lt_or_eq_of_le (show j ≤ l by push_cast at hl'; omega) with h | rfl
      · rw [hm j h, HahnSeries.coeff_eq_zero_of_lt_order (h.trans_eq hl.symm), mul_zero, sub_zero]
      · rw [div_mul_cancel₀ _ hc, sub_self]
    exact ⟨a + b', by rwa [map_add, add_sub_assoc, ← neg_sub r, ← sub_eq_add_neg]⟩

/-- **Weak approximation.** A field in which polar parts at finitely many places can be prescribed
is dense in the product. -/
theorem exists_forall_sub_mem_degreeGE {S : Type*} {ψ : S → K →ₐ[k] LaurentSeries k}
    (h1 : ∀ z, ∃ t, (ψ z t).order = 1)
    (h : ∀ a : S → K, ∃ f, ∀ z, ψ z (f - a z) ∈ degreeGE (k := k) 0)
    (r : S → LaurentSeries k) (n : ℤ) : ∃ a, ∀ z, ψ z a - r z ∈ degreeGE (k := k) n := by
  choose t ht using h1
  choose a ha using fun z => exists_map_sub_mem_degreeGE (ht z) (r z) n
  choose p hp0 hp using fun z => exists_order_map_eq (ht z) (min (-n) (-1))
  -- an element with poles of order `max n 1` at all places
  obtain ⟨q, hq⟩ := h p
  have hq' (z) : ψ z q ≠ 0 ∧ (ψ z q).order = min (-n) (-1) := by
    have h0 : (ψ z q).coeff (min (-n) (-1)) ≠ 0 := by
      have := hq z (min (-n) (-1)) (by omega)
      rw [map_sub, HahnSeries.coeff_sub, sub_eq_zero] at this
      rw [this, ← hp z]
      exact fun h => (map_ne_zero (ψ z)).2 (hp0 z) (HahnSeries.coeff_order_eq_zero.1 h)
    refine ⟨fun h => h0 (by simp [h]), le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ?_⟩
    refine le_of_not_gt fun h' => ?_
    have := hq z _ (show (ψ z q).order < 0 by omega)
    rw [map_sub, HahnSeries.coeff_sub, HahnSeries.coeff_eq_zero_of_lt_order (x := ψ z (p z))
      (h'.trans_eq (hp z).symm), sub_zero] at this
    exact h0 (by simp [HahnSeries.coeff_order_eq_zero.1 this])
  obtain ⟨f, hf⟩ := h fun z => a z * q
  refine ⟨f / q, fun z => ?_⟩
  have hq0 : q ≠ 0 := fun h => (hq' z).1 (by simp [h])
  have hinv : ψ z q⁻¹ ∈ degreeGE (k := k) n := by
    have h := HahnSeries.order_mul (hq' z).1 ((map_ne_zero (ψ z)).2 (inv_ne_zero hq0))
    rw [← map_mul, mul_inv_cancel₀ hq0, map_one, HahnSeries.order_one, (hq' z).2] at h
    exact fun j hj => HahnSeries.coeff_eq_zero_of_lt_order (hj.trans_le (by omega))
  have hfq : ψ z (f / q - a z) ∈ degreeGE (k := k) n := by
    rw [show f / q - a z = (f - a z * q) * q⁻¹ by field_simp, map_mul]
    simpa using mul_mem_degreeGE (hf z) hinv
  simpa using add_mem hfq (ha z)

end LaurentSeries

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The expansions of a function field at finitely many places are dense in the product. -/
theorem exists_forall_sub_mem_degreeGE {S : Type*} [Finite S] {x : S → Place k K}
    (hx : Function.Injective x) {ψ : S → K →ₐ[k] LaurentSeries k}
    (h0 : ∀ z, ∀ f ∈ (x z).ring, ψ z f ∈ degreeGE (k := k) 0) (h1 : ∀ z, ∃ t, (ψ z t).order = 1)
    (r : S → LaurentSeries k) (n : ℤ) : ∃ a, ∀ z, ψ z a - r z ∈ degreeGE (k := k) n :=
  LaurentSeries.exists_forall_sub_mem_degreeGE h1 (fun a => by
    obtain ⟨f, hf⟩ := exists_forall_sub_mem (Set.finite_range x).toFinset (Function.extend x a 0)
    refine ⟨f, fun z => h0 z _ ?_⟩
    simpa [hx.extend_apply] using hf (x z) (by simp)) r n

end CurveField
