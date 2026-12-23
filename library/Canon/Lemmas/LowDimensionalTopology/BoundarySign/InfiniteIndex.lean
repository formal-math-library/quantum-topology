/-
Cup products have rational primitives on subgroups of infinite index of surface groups.
-/
import Canon.Lemmas.LowDimensionalTopology.BoundarySign.CupPairing
import Canon.Lemmas.GroupTheory.SurfaceCommuting
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Algebra.Field.Rat

/-!
# Primitives on subgroups of infinite index

Over a subgroup of infinite index of a closed surface group the relators bound no commutators, so
a Heisenberg lift of two homomorphisms to the integers kills the relators that are products of
commutators over the subgroup.  Extended to the abelianisation of the preimage, with values in the
rationals, it gives a primitive of the cup product on the subgroup.

## Main results

* `LowDimensionalTopology.BoundarySign.exists_primitive_cup_of_index_zero`.
-/

open Subgroup Port.SurfaceWord
open scoped commutatorElement

namespace LowDimensionalTopology.BoundarySign

/-- **A cup product has a rational primitive on a subgroup of infinite index of a surface
group.** -/
theorem exists_primitive_cup_of_index_zero {g : ℕ} {C : Type*} [Group C]
    (π : FreeGroup (Fin g × Fin 2) →* C) (hπ : Function.Surjective π)
    (hker : π.ker = normalClosure {orientableWord g}) (H : Subgroup C) (hH : H.index = 0)
    (c e : C →* Multiplicative ℤ) :
    ∃ φ : C → ℚ, ∀ a b, a ∈ H → b ∈ H → φ (a * b) = φ a + φ b + (cup c e a b : ℚ) := by
  classical
  let v : FreeGroup (Fin g × Fin 2) →* Multiplicative (ℤ × ℤ) :=
    MonoidHom.mk' (fun u => Multiplicative.ofAdd ((c (π u)).toAdd, (e (π u)).toAdd))
      fun u w => by simp [← ofAdd_add]
  obtain ⟨k, hk⟩ := SurfaceDegree.exists_heisenberg v
  have hk' : ∀ u w, k (u * w) = k u + k w + cup c e (π u) (π w) := hk
  have hadd : ∀ u, ∀ w ∈ π.ker, k (u * w) = k u + k w := fun u w hw => by
    rw [hk', MonoidHom.mem_ker.1 hw]
    simp [cup]
  have hadd' : ∀ u ∈ π.ker, ∀ w, k (u * w) = k u + k w := fun u hu w => by
    rw [hk', MonoidHom.mem_ker.1 hu]
    simp [cup]
  have hzero : k 1 = 0 := by
    have h := hadd 1 1 (one_mem _)
    rw [one_mul] at h
    omega
  have hconj : ∀ p, ∀ u ∈ π.ker, k (p * u * p⁻¹) = k u := fun p u hu => by
    have h1 : k (p * u * p⁻¹) = k (p * u) + k p⁻¹ + cup c e (π p) (π p⁻¹) := by
      rw [hk', map_mul, MonoidHom.mem_ker.1 hu, mul_one]
    have h2 : k (p * p⁻¹) = k p + k p⁻¹ + cup c e (π p) (π p⁻¹) := hk' _ _
    rw [mul_inv_cancel, hzero] at h2
    have h3 := hadd p u hu
    linarith
  -- the relators inside the abelianisation of the preimage
  have hle : π.ker ≤ H.comap π := fun u hu => by
    rw [mem_comap, MonoidHom.mem_ker.1 hu]
    exact one_mem H
  let ψ : π.ker →* Abelianization (H.comap π) := Abelianization.of.comp (inclusion hle)
  let κ : π.ker →* Multiplicative ℚ := MonoidHom.mk' (fun u => Multiplicative.ofAdd (k u : ℚ))
    fun u w => by rw [← ofAdd_add, Subgroup.coe_mul, hadd _ _ w.2, Int.cast_add]
  have hψκ : ψ.rangeRestrict.ker ≤ κ.ker := fun u hu => by
    rw [MonoidHom.ker_rangeRestrict] at hu
    have hcom : (u : FreeGroup (Fin g × Fin 2)) ∈ ⁅H.comap π, H.comap π⁆ := by
      rw [← map_subtype_commutator]
      exact ⟨inclusion hle u, (Abelianization.ker_of (H.comap π)) ▸ hu, rfl⟩
    have h0 := SurfaceDegree.eq_zero_of_invariant π hπ hker H hH k
      (fun a _ b hb => hadd a b hb) (fun p _ a ha => hconj p a ha) hcom u.2
    simp [κ, MonoidHom.mem_ker, h0]
  let f := ψ.rangeRestrict.liftOfSurjective ψ.rangeRestrict_surjective ⟨κ, hψκ⟩
  have hf : ∀ u, f (ψ.rangeRestrict u) = κ u := fun u =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ u
  obtain ⟨F, hF⟩ := (Module.Baer.of_divisible ℚ).extension_property_addMonoidHom
    (MonoidHom.toAdditive ψ.range.subtype) Subtype.val_injective (MonoidHom.toAdditiveLeft f)
  have hFψ : ∀ u : π.ker, F (Additive.ofMul (ψ u)) = k u := fun u => by
    have h := DFunLike.congr_fun hF (Additive.ofMul (ψ.rangeRestrict u))
    exact h.trans (congrArg Multiplicative.toAdd (hf u))
  choose s hs using hπ
  have hsH : ∀ a ∈ H, s a ∈ H.comap π := fun a ha => by rwa [mem_comap, hs]
  let Q : ∀ a ∈ H, Additive (Abelianization (H.comap π)) := fun a ha =>
    Additive.ofMul (Abelianization.of ⟨s a, hsH a ha⟩)
  refine ⟨fun a => if ha : a ∈ H then (k (s a) : ℚ) - F (Q a ha) else 0, fun a b ha hb => ?_⟩
  beta_reduce
  rw [dif_pos ha, dif_pos hb, dif_pos (mul_mem ha hb)]
  have hu : (s (a * b))⁻¹ * (s a * s b) ∈ π.ker := by simp [hs]
  set u : π.ker := ⟨_, hu⟩ with hu'
  have h1 : k (s a * s b) = k (s (a * b)) + k u := by
    rw [← hadd _ _ hu, mul_inv_cancel_left]
  rw [hk', hs, hs] at h1
  have h2 : Q a ha + Q b hb = Q (a * b) (mul_mem ha hb) + Additive.ofMul (ψ u) := by
    simp only [Q, ψ, MonoidHom.comp_apply, ← ofMul_mul, ← map_mul]
    refine congrArg (fun z => Additive.ofMul (Abelianization.of z)) (Subtype.ext ?_)
    simp [hu']
  have h3 : F (Q a ha) + F (Q b hb) = F (Q (a * b) (mul_mem ha hb)) + (k u : ℚ) := by
    rw [← map_add, h2, map_add, hFψ]
  have h4 : (k (s a) : ℚ) + k (s b) + (cup c e a b : ℚ) = k (s (a * b)) + k u := by
    exact_mod_cast h1
  linarith

end LowDimensionalTopology.BoundarySign
