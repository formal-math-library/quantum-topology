/-
The generic point of a curve near a place.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Lattice.Local
import Canon.Lemmas.StatementNotions.EtaleCohomology.CurveClassGroup.Series

/-!
# Expansion at a place

Let `t` be a uniformiser at a place `x`.  A power series over the ring of `x` vanishes at the
generic point near `x` when it is a multiple of `t - X`.  Each element of the ring has a unique
value there, a power series over `k`: its expansion.

## Main definitions

* `CurveField.Divisible.nearIdeal`: the power series that vanish at the generic point near a place.

## Main results

* `CurveField.Divisible.exists_value`: the expansion is an injective homomorphism.
-/

open AlgebraicSet CurveField PowerSeries

namespace StatementNotions.CurveField.Divisible

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The power series over the ring of `x` which are multiples of `t - X`. -/
noncomputable def nearIdeal (x : Place k K) (t : K) : Submodule k⟦X⟧ K⟦X⟧ :=
  (series (regular x)).map (LinearMap.mulLeft k⟦X⟧ (C t - X))

/-- Membership. -/
theorem mem_nearIdeal {x : Place k K} {t : K} {p : K⟦X⟧} :
    p ∈ nearIdeal x t ↔ ∃ q ∈ series (regular x), (C t - X) * q = p :=
  Iff.rfl

/-- Products with power series over the ring. -/
theorem mul_mem_nearIdeal {x : Place k K} {t : K} {p q : K⟦X⟧} (hp : p ∈ series (regular x))
    (hq : q ∈ nearIdeal x t) : p * q ∈ nearIdeal x t := by
  obtain ⟨r, hr, rfl⟩ := hq
  exact ⟨p * r, mul_mem_series (fun _ ha _ hb => mul_mem (S := ValuationSubring K) ha hb) hp hr,
    mul_left_comm _ _ _⟩

/-- **The value at the generic point is unique.** -/
theorem eq_zero_of_mem_nearIdeal {x : Place k K} {t : K} (ht : ord x t = 1) {r : k⟦X⟧}
    (hr : PowerSeries.map (algebraMap k K) r ∈ nearIdeal x t) : r = 0 := by
  have ht0 : t ≠ 0 := fun h => by simp [h] at ht
  obtain ⟨q, hq, hqr⟩ := hr
  rw [LinearMap.mulLeft_apply] at hqr
  have key : ∀ (a : k) (b : K), b ∈ x.ring → t * b = algebraMap k K a → a = 0 ∧ b = 0 :=
    fun a b hb hab => by
      by_cases hb0 : b = 0
      · subst hb0
        exact ⟨by simpa using hab.symm, rfl⟩
      have h1 := congrArg (ord x) hab
      rw [ord_mul x ht0 hb0, ht, ord_algebraMap] at h1
      have := (mem_ring_iff x hb0).1 hb
      omega
  have h1 : ∀ n, coeff n r = 0 ∧ coeff n q = 0 := fun n => by
    induction n with
    | zero =>
      refine key _ _ (hq 0) ?_
      have h2 := congrArg (coeff 0) hqr
      rwa [sub_mul, map_sub, coeff_C_mul, coeff_zero_X_mul, sub_zero, coeff_map] at h2
    | succ n ih =>
      refine key _ _ (hq (n + 1)) ?_
      have h2 := congrArg (coeff (n + 1)) hqr
      rwa [sub_mul, map_sub, coeff_C_mul, coeff_succ_X_mul, ih.2, sub_zero, coeff_map] at h2
  ext n
  rw [(h1 n).1, map_zero]

variable [IsAlgClosed k] [IsCurveField k K]

/-- Every regular element has a value at the generic point. -/
theorem exists_C_sub_map_mem {x : Place k K} {t : K} (ht : ord x t = 1) (g : x.ring) :
    ∃ r : k⟦X⟧, C (g : K) - PowerSeries.map (algebraMap k K) r ∈ nearIdeal x t := by
  have ht0 : t ≠ 0 := fun h => by simp [h] at ht
  have h1 : ∀ f : x.ring, ∃ (a : k) (f' : x.ring), (f : K) = algebraMap k K a + t * f' := by
    intro f
    obtain ⟨a, ha⟩ := exists_sub_algebraMap_ord_pos x f.2
    refine ⟨a, ⟨t⁻¹ * (f - algebraMap k K a), ?_⟩, by
      rw [mul_inv_cancel_left₀ ht0, add_sub_cancel]⟩
    rcases ha with ha | ha
    · rw [ha, sub_self, mul_zero]
      exact zero_mem x.ring
    · refine mem_ring_of_ord_nonneg x ?_
      rw [ord_mul x (inv_ne_zero ht0) fun h => by simp [h] at ha, ord_inv, ht]
      omega
  choose a s hs using h1
  refine ⟨mk fun n => a (s^[n] g), mk fun n => (s^[n + 1] g : K), fun n => ?_, ?_⟩
  · rw [coeff_mk]
    exact (s^[n + 1] g).2
  · rw [LinearMap.mulLeft_apply]
    ext n
    rw [sub_mul, map_sub, map_sub, coeff_C_mul, coeff_map, coeff_mk, coeff_mk,
      Function.iterate_succ_apply', coeff_C]
    have h2 := hs (s^[n] g)
    cases n with
    | zero =>
      rw [Function.iterate_zero_apply] at h2
      rw [coeff_zero_X_mul, if_pos rfl, Function.iterate_zero_apply]
      linear_combination -h2
    | succ n =>
      rw [coeff_succ_X_mul, coeff_mk, if_neg n.succ_ne_zero]
      linear_combination -h2

/-- **The expansion at a place.** -/
theorem exists_value {x : Place k K} {t : K} (ht : ord x t = 1) :
    ∃ y : x.ring →ₐ[k] k⟦X⟧, Function.Injective y ∧
      ∀ g : x.ring, C (g : K) - PowerSeries.map (algebraMap k K) (y g) ∈ nearIdeal x t := by
  choose y hy using exists_C_sub_map_mem ht
  have huniq : ∀ {p : K⟦X⟧} {r s : k⟦X⟧}, p - PowerSeries.map (algebraMap k K) r ∈ nearIdeal x t →
      p - PowerSeries.map (algebraMap k K) s ∈ nearIdeal x t → r = s := fun {p r s} h1 h2 => by
    refine sub_eq_zero.1 (eq_zero_of_mem_nearIdeal ht ?_)
    have h3 := sub_mem h2 h1
    rwa [sub_sub_sub_cancel_left, ← map_sub] at h3
  have hconst : ∀ c : k, y (algebraMap k x.ring c) = C c := fun c =>
    huniq (hy _) (by
      rw [coe_algebraMap, map_C, sub_self]
      exact zero_mem _)
  have hmul : ∀ f g : x.ring, y (f * g) = y f * y g := fun f g =>
    huniq (hy _) (by
      have h1 := add_mem (mul_mem_nearIdeal (C_mem_series f.2) (hy g))
        ((nearIdeal x t).smul_mem (y g) (hy f))
      rw [Algebra.smul_def, algebraMap_apply''] at h1
      convert h1 using 1
      rw [MulMemClass.coe_mul, map_mul, map_mul]
      ring)
  let Y : x.ring →ₐ[k] k⟦X⟧ :=
    { toFun := y
      map_one' := by
        have h := hconst 1
        rwa [map_one, map_one] at h
      map_mul' := hmul
      map_zero' := by
        have h := hconst 0
        rwa [map_zero, map_zero] at h
      map_add' := fun f g => huniq (hy _) (by
        have h1 := add_mem (hy f) (hy g)
        convert h1 using 1
        rw [AddMemClass.coe_add, map_add, map_add]
        ring)
      commutes' := hconst }
  refine ⟨Y, (injective_iff_map_eq_zero Y).2 fun g hg => ?_, hy⟩
  have ht0 : t ≠ 0 := fun h => by simp [h] at ht
  by_contra hg0
  have hg0' : (g : K) ≠ 0 := fun h => hg0 (Subtype.ext h)
  have hn := (mem_ring_iff x hg0').1 g.2
  -- the uniformiser has value `X`
  let T : x.ring := ⟨t, mem_ring_of_ord_nonneg x (by omega)⟩
  have hT : Y T = X := huniq (hy T) (by
    rw [map_X]
    exact ⟨1, fun n => by
      rw [coeff_one]
      split_ifs
      · exact one_mem x.ring
      · exact zero_mem x.ring, by rw [LinearMap.mulLeft_apply, mul_one]⟩)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hn
  let u : x.ring := ⟨t ^ n * (g : K)⁻¹, mem_ring_of_ord_nonneg x (by
    rw [ord_mul x (pow_ne_zero _ ht0) (inv_ne_zero hg0'), ord_pow, ht, ord_inv, hn]
    omega)⟩
  have hu : u * g = T ^ n := Subtype.ext (inv_mul_cancel_right₀ hg0' _)
  have h1 := congrArg Y hu
  rw [map_mul, hg, mul_zero, map_pow, hT] at h1
  exact pow_ne_zero n X_ne_zero h1.symm

end StatementNotions.CurveField.Divisible
