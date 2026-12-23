/-
Invariants of two-cone groups that separate exceptional fibres.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.ConeProduct
import Canon.Lemmas.Manifold3.SeifertIsotopy.TwoConeIso
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Small.Basic

/-!
# The product of the cones of a two-cone group

The greatest abelian quotient of a two-cone group that kills the fibre has order the product of
the two multiplicities, so isomorphic two-cone groups have one product. In the quotient by the
fibre the product of the cones has infinite order.

## Main results

* `Manifold3.eq_zero_of_coneProd_zpow_eq_one`
* `Manifold3.IsTwoConeGroup.mul_le_mul`: the product of the multiplicities.
* `Manifold3.IsTwoConeGroup.small`: two-cone groups are small.
-/

universe u v

namespace Manifold3

open Monoid

/-- The product of the cone elements has infinite order. -/
theorem eq_zero_of_coneProd_zpow_eq_one {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r) {k : ℤ}
    (h : coneProd q r ^ k = 1) : k = 0 := by
  have := natAbs_le_of_conj_coneProd hq hr (m := 0) (n := k) (u := 1) (by simp [h])
  simpa using this

namespace IsTwoConeGroup

variable {P : Type u} [Group P] {q r : ℕ} {a b : ℤ} {x y h : P}
  {P' : Type v} [Group P'] {q' r' : ℕ} {a' b' : ℤ} {x' y' h' : P'}

/-- A two-cone group is small. -/
theorem small (hP : IsTwoConeGroup q r a b x y h) : Small.{0} P := by
  refine small_of_surjective (f := FreeGroup.lift ![x, y, h]) ?_
  rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure, eq_top_iff, ← hP.closure_eq]
  refine Subgroup.closure_mono ?_
  rintro _ (rfl | rfl | rfl)
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- An isomorphism of two-cone groups does not raise the product of the multiplicities. -/
theorem mul_le_mul (hP : IsTwoConeGroup q r a b x y h)
    (hP' : IsTwoConeGroup q' r' a' b' x' y' h') (hq : 2 ≤ q) (hr : 2 ≤ r) (hq' : 2 ≤ q')
    (hr' : 2 ≤ r') (Φ : P ≃* P') : q * r ≤ q' * r' := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero r := ⟨by omega⟩
  obtain ⟨ρ, hρx, hρy, hρh⟩ := hP.exists_hom
    (G := Multiplicative (ZMod q) × Multiplicative (ZMod r))
    (Multiplicative.ofAdd 1, 1) (1, Multiplicative.ofAdd 1) 1
    (Commute.one_right _) (Commute.one_right _)
    (by rw [one_zpow, mul_one]; ext <;> simp [← ofAdd_nsmul])
    (by rw [one_zpow, mul_one]; ext <;> simp [← ofAdd_nsmul])
  have hρs : Function.Surjective ρ := by
    rintro ⟨u, w⟩
    obtain ⟨i, hi⟩ := ZMod.intCast_surjective (Multiplicative.toAdd u)
    obtain ⟨j, hj⟩ := ZMod.intCast_surjective (Multiplicative.toAdd w)
    refine ⟨x ^ i * y ^ j, ?_⟩
    simp [hρx, hρy, ← ofAdd_zsmul, hi, hj]
  obtain ⟨ε, hε, hΦ⟩ := hP.exists_sign hP' hq hr hq' hr' Φ
  set θ := ρ.comp Φ.symm.toMonoidHom with hθ
  have hθh : θ h' = 1 := by
    have h1 : θ (h' ^ ε) = 1 := by rw [← hΦ]; simp [hθ, hρh]
    rcases hε with rfl | rfl <;> simpa using h1
  set X := θ x'
  set Y := θ y'
  have hX : X ^ q' = 1 := by simpa [hθh, map_mul, map_pow, map_zpow] using congrArg θ hP'.rel_left
  have hY : Y ^ r' = 1 := by simpa [hθh, map_mul, map_pow, map_zpow] using congrArg θ hP'.rel_right
  let f : Fin q' × Fin r' → Multiplicative (ZMod q) × Multiplicative (ZMod r) := fun ij =>
    X ^ (ij.1 : ℕ) * Y ^ (ij.2 : ℕ)
  have hf : Function.Surjective f := by
    intro g
    obtain ⟨w, hw⟩ := (hρs.comp Φ.symm.surjective) g
    have hmem : g ∈ Subgroup.closure {X, Y} := by
      have h1 : θ w ∈ (⊤ : Subgroup P').map θ := ⟨w, Subgroup.mem_top w, rfl⟩
      rw [← hP'.closure_eq, MonoidHom.map_closure] at h1
      rw [show g = θ w from hw.symm]
      refine (Subgroup.closure_le _).2 ?_ h1
      rintro _ ⟨_, rfl | rfl | rfl, rfl⟩
      · exact Subgroup.subset_closure (Or.inl rfl)
      · exact Subgroup.subset_closure (Or.inr rfl)
      · rw [hθh]
        exact one_mem _
    obtain ⟨m, n, rfl⟩ := Subgroup.mem_closure_pair.1 hmem
    refine ⟨(⟨(m % q').toNat, ?_⟩, ⟨(n % r').toNat, ?_⟩), ?_⟩
    · have := Int.emod_lt_of_pos m (b := q') (by omega)
      have := Int.emod_nonneg m (b := q') (by omega)
      omega
    · have := Int.emod_lt_of_pos n (b := r') (by omega)
      have := Int.emod_nonneg n (b := r') (by omega)
      omega
    · show X ^ _ * Y ^ _ = _
      rw [← zpow_natCast X, ← zpow_natCast Y, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), ← zpow_eq_zpow_emod' m hX,
        ← zpow_eq_zpow_emod' n hY]
  have := Nat.card_le_card_of_surjective f hf
  simpa [Nat.card_prod, Nat.card_fin, Nat.card_congr Multiplicative.toAdd] using this

end IsTwoConeGroup

end Manifold3
