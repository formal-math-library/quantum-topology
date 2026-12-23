/-
A closed Seifert group with a free pair has one fibre.
-/
import Canon.Lemmas.LowDimensionalTopology.ClosedFibred.Descent
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Closed Seifert groups with a free pair

Over a base with a lattice of translations the commutator of two high powers lies in the fibre, so
its square commutes with all squares, which fails in a free group.  So in a closed Seifert group
with a free pair every cyclic normal subgroup lies in the fibre's.

## Main results

* `LowDimensionalTopology.ClosedFibred.not_commute_pow_commutator`.
* `LowDimensionalTopology.ClosedFibred.IsAdmissible.mem_zpowers_of_freeGroup`.
-/

open NormalSurfaces.SeifertClass
open scoped MatrixGroups

namespace LowDimensionalTopology.ClosedFibred

/-- In a free group of rank two the commutator of powers of the letters does not commute with
powers of the first. -/
theorem not_commute_pow_commutator {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) :
    ¬ Commute (FreeGroup.of true ^ m)
      (FreeGroup.of true ^ n * FreeGroup.of false ^ n * (FreeGroup.of true ^ n)⁻¹ *
        (FreeGroup.of false ^ n)⁻¹) := by
  intro h
  let u : SL(2, ℤ) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  let l : SL(2, ℤ) := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
  have hu : ∀ k : ℕ, ((u ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, (k : ℤ); 0, 1] := by
    intro k
    induction k with
    | zero => simp [Matrix.one_fin_two]
    | succ k ih => rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]; simp [u, add_comm]
  have hl : ∀ k : ℕ, ((l ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (k : ℤ), 1] := by
    intro k
    induction k with
    | zero => simp [Matrix.one_fin_two]
    | succ k ih => rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]; simp [l]
  let φ : FreeGroup Bool →* SL(2, ℤ) := FreeGroup.lift fun x => bif x then u else l
  have h' := congrArg (fun z : SL(2, ℤ) => (z : Matrix (Fin 2) (Fin 2) ℤ) 1 1) (h.map φ).eq
  simp [φ, hu, hl, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] at h'
  rcases h' with h' | h'
  · have h3 : (n : ℤ) ^ 3 = 0 := by linear_combination h'
    exact hn (by exact_mod_cast pow_eq_zero_iff (by norm_num) |>.1 h3)
  · exact hm h'

variable {ε : Bool} {g r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {b : ℤ}

/-- **With a free pair the fibre holds every cyclic normal subgroup.** -/
theorem IsAdmissible.mem_zpowers_of_freeGroup (h : IsAdmissible ε g α β)
    {φ : FreeGroup Bool →* SeifertGroup ε g α β b} (hφ : Function.Injective φ)
    {x : SeifertGroup ε g α β b} (hx : (Subgroup.zpowers x).Normal) :
    x ∈ Subgroup.zpowers (PresentedGroup.of none) := by
  rcases h.rigid_or_lattice b with hR | ⟨-, A, B, N, L, -⟩
  · exact mem_zpowers_of_normal toOrbifold_surjective ker_toOrbifold hR hx
  exfalso
  let f := toOrbifold ε g α β b
  let S : Subgroup (OrbifoldGroup ε g α) := Subgroup.closure {f A, f B}
  have : S.FiniteIndex := ⟨L.index_ne_zero⟩
  set n := S.normalCore.index
  have hn : n ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hpow : ∀ z, f z ^ n ∈ S := fun z => S.normalCore_le (S.normalCore.pow_index_mem _)
  have hcomm : Commute (f (φ (FreeGroup.of true)) ^ n) (f (φ (FreeGroup.of false)) ^ n) := by
    obtain ⟨p, q, hp⟩ := exists_eq_zpow_mul (L.commute_map ker_toOrbifold)
      (hpow (φ (FreeGroup.of true)))
    obtain ⟨p', q', hp'⟩ := exists_eq_zpow_mul (L.commute_map ker_toOrbifold)
      (hpow (φ (FreeGroup.of false)))
    rw [← hp, ← hp']
    have hab := L.commute_map ker_toOrbifold
    exact (((Commute.refl (f A)).zpow_zpow p p').mul_right (hab.zpow_zpow p q')).mul_left
      ((hab.symm.zpow_zpow q p').mul_right ((Commute.refl (f B)).zpow_zpow q q'))
  have hc : φ (FreeGroup.of true ^ n * FreeGroup.of false ^ n * (FreeGroup.of true ^ n)⁻¹ *
      (FreeGroup.of false ^ n)⁻¹) ∈ Subgroup.zpowers (PresentedGroup.of none) := by
    rw [← ker_toOrbifold, MonoidHom.mem_ker]
    simp only [map_mul, map_inv, map_pow]
    rw [hcomm.eq, mul_inv_cancel_right, mul_inv_cancel]
  obtain ⟨k, hk⟩ := hc
  simp only at hk
  refine not_commute_pow_commutator hn two_ne_zero (hφ ?_ : _ = _)
  rw [map_mul φ (FreeGroup.of true ^ 2), map_mul φ _ (FreeGroup.of true ^ 2), ← hk, map_pow]
  refine (Commute.zpow_right ?_ k).eq
  set t : SeifertGroup ε g α β b := PresentedGroup.of none
  set z := φ (FreeGroup.of true)
  have h1 := conj_fibre (ε := ε) (g := g) (α := α) (β := β) (b := b) z
  rcases Int.units_eq_one_or (orbifoldSign _ _ _ (toOrbifold _ _ _ _ _ z)) with e | e <;>
    simp [e] at h1
  · exact Commute.pow_left (mul_inv_eq_iff_eq_mul.1 h1) 2
  · refine mul_inv_eq_iff_eq_mul.1 ?_
    calc z ^ 2 * t * (z ^ 2)⁻¹ = z * (z * t * z⁻¹) * z⁻¹ := by
          rw [pow_two, mul_inv_rev]; simp only [mul_assoc]
      _ = z * t⁻¹ * z⁻¹ := by rw [h1]
      _ = (z * t * z⁻¹)⁻¹ := conj_inv.symm
      _ = t := by rw [h1, inv_inv]

end LowDimensionalTopology.ClosedFibred
