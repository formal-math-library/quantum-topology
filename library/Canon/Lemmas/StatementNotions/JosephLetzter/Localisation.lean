/-
The elements that lie in the image of Rosso's map after multiplication by a dominant group-like
element.
-/
import Canon.Lemmas.StatementNotions.JosephLetzter.Parity
import Canon.Lemmas.StatementNotions.JosephLetzter.RightIdeal

/-!
# Localising the image of Rosso's map

The elements `u` with `u K_{2x}` in the image of Rosso's map for some dominant weight `x` form a
subalgebra (`StatementNotions.exists_localisation`). It contains all elements of even parity
(`StatementNotions.exists_parityProj_mul_dominantK_mem`).
-/

universe u

open TensorProduct Hopf Hopf.RibbonCompletion QuantumGroup
open QuantumGroup.LatticeDatum (weightLattice)

noncomputable section

namespace StatementNotions

variable {I : Type} {C : CartanDatum I} {k : Type u} [Field k] {t : kˣ}

variable (C k t) in
/-- The group-like element `K_{2x}` for a dominant weight `x`. -/
def dominantK (x : I → ℕ) : Uq k t (weightLattice C) := Uq.K k t _ fun i => 2 * (x i : ℤ)

/-- `K_{2x} K_{2y} = K_{2(x + y)}`. -/
theorem dominantK_mul (x y : I → ℕ) :
    dominantK C k t x * dominantK C k t y = dominantK C k t (x + y) := by
  rw [dominantK, dominantK, dominantK, Uq.K_mul_K]
  exact congrArg _ (funext fun i => by simp [mul_add])

variable {χ : (I → ℤ) → (I → ℤ) → kˣ} {𝓡 : RibbonCompletion k (Uq k t (weightLattice C))}
  [𝓡.LOperators] (h𝓡 : HasExtremeValues χ 𝓡) [Fintype I] [DecidableEq I]
  (hχ : Uq.IsTorusForm t (weightLattice C) χ) (hC : C.IsFiniteType)
  (hq : ∀ n : ℕ, n ≠ 0 → t ^ n ≠ 1)
include h𝓡 hχ hC hq

/-- If `u K_{2x}` lies in the image then so does `u K_{2(x + y)}`. -/
theorem mul_dominantK_add_mem {u : Uq k t (weightLattice C)} {x : I → ℕ}
    (h : u * dominantK C k t x ∈ rossoImage 𝓡) (y : I → ℕ) :
    u * dominantK C k t (x + y) ∈ rossoImage 𝓡 := by
  rw [← dominantK_mul, ← mul_assoc]
  exact mul_mem h (K_mem_rossoImage h𝓡 hχ hC hq y)

/-- The elements that lie in the image after multiplication by a `K_{2x}` form a subalgebra. -/
theorem exists_localisation : ∃ A : Subalgebra k (Uq k t (weightLattice C)),
    ∀ u, u ∈ A ↔ ∃ x : I → ℕ, u * dominantK C k t x ∈ rossoImage 𝓡 := by
  refine ⟨{ carrier := {u | ∃ x : I → ℕ, u * dominantK C k t x ∈ rossoImage 𝓡}
            mul_mem' := ?_
            add_mem' := ?_
            algebraMap_mem' := fun r => ⟨0, mul_mem (Subalgebra.algebraMap_mem _ r)
              (K_mem_rossoImage h𝓡 hχ hC hq 0)⟩ }, fun u => Iff.rfl⟩
  · rintro u v ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨y + x, ?_⟩
    have h := mul_mem hx (adjoint_mem_rossoImage (Uq.K k t _ (-fun i => 2 * (x i : ℤ))) hy)
    rwa [Uq.adjoint_K, neg_neg, mul_assoc u, dominantK, ← mul_assoc (Uq.K k t _ _),
      ← mul_assoc (Uq.K k t _ _), Uq.K_mul_K, add_neg_cancel, Uq.K_zero, one_mul, mul_assoc v,
      ← mul_assoc u, ← dominantK, dominantK_mul] at h
  · rintro u v ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨x + y, ?_⟩
    rw [add_mul]
    exact add_mem (mul_dominantK_add_mem h𝓡 hχ hC hq hx y)
      (add_comm y x ▸ mul_dominantK_add_mem h𝓡 hχ hC hq hy x)

/-- **Elements of even parity.** Every element of even parity lies in the image of Rosso's map after
multiplication by some `K_{2x}`. -/
theorem exists_parityProj_mul_dominantK_mem (u : Uq k t (weightLattice C)) :
    ∃ x : I → ℕ, parityProj C k t 0 u * dominantK C k t x ∈ rossoImage 𝓡 := by
  obtain ⟨A, hA⟩ := exists_localisation h𝓡 hχ hC hq
  have hconj (μ : I → ℤ) {u} (hu : u ∈ A) : Uq.K k t _ μ * u * Uq.K k t _ (-μ) ∈ A := by
    obtain ⟨x, hx⟩ := (hA u).mp hu
    refine (hA _).mpr ⟨x, ?_⟩
    have h := adjoint_mem_rossoImage (Uq.K k t _ μ) hx
    rwa [Uq.adjoint_K, dominantK, mul_assoc, mul_assoc, Uq.K_comm, ← mul_assoc, ← mul_assoc] at h
  have hK (μ : I → ℤ) (hμ : parity I μ = 0) : Uq.K k t _ μ ∈ A := by
    have h2 (i : I) : ∃ c : ℤ, μ i = 2 * c :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (μ i) 2).mp (congrFun hμ i)
    choose c hc using h2
    refine (hA _).mpr ⟨fun i => (-c i).toNat, ?_⟩
    rw [dominantK, Uq.K_mul_K]
    convert K_mem_rossoImage h𝓡 hχ hC hq (fun i => (c i).toNat) using 2
    funext i
    rw [Pi.add_apply, hc]
    omega
  have hd (i : I) : (weightLattice C).pairing i (fun i => 2 * ((1 : I → ℕ) i : ℤ)) = 2 * C.d i := by
    rw [LatticeDatum.weightLattice_pairing]
    simp [mul_comm]
  have hc (i : I) (n : ℤ) (hn : n.natAbs = 2 * C.d i) : (1 : k) - (t ^ n : kˣ) ≠ 0 := fun h => by
    have h1 := Words.zpow_injective_of_not_root hq
      ((Units.ext (sub_eq_zero.mp h).symm : t ^ n = 1).trans (zpow_zero t).symm)
    have := C.d_pos i
    omega
  have hs (c : k) (y : Uq k t (weightLattice C)) : y - c • y = (1 - c) • y := by
    rw [sub_smul, one_smul]
  have hF (i : I) : Uq.F k t _ i ∈ A := by
    refine (hA _).mpr ⟨1, ?_⟩
    have h := adjoint_mem_rossoImage (Uq.F k t _ i) (K_mem_rossoImage h𝓡 hχ hC hq 1)
    rw [Uq.adjoint_F, ← mul_assoc, Uq.K_mul_K, Uq.K_mul_K, neg_add_cancel_comm, Uq.K_mul_F, hd,
      hs] at h
    exact (Submodule.smul_mem_iff (Subalgebra.toSubmodule (rossoImage 𝓡)) (hc i _ (by omega))).mp h
  have hE (i : I) : Uq.E k t _ i * Uq.K k t _ (-(weightLattice C).root i) ∈ A := by
    refine (hA _).mpr ⟨1, ?_⟩
    have h := adjoint_mem_rossoImage (Uq.E k t _ i) (K_mem_rossoImage h𝓡 hχ hC hq 1)
    rw [Uq.adjoint_E, Uq.K_mul_E, hd, hs, smul_mul_assoc, mul_assoc, Uq.K_comm,
      ← mul_assoc] at h
    exact (Submodule.smul_mem_iff (Subalgebra.toSubmodule (rossoImage 𝓡)) (hc i _ (by omega))).mp h
  have h0 (μ : I → ℤ) : parity I (μ + μ) = 0 := by
    rw [map_add]
    exact funext fun i => CharTwo.add_self_eq_zero _
  have hKν (ν μ : I → ℤ) : parityProj C k t (parity I μ) (Uq.K k t _ ν) * Uq.K k t _ μ ∈ A := by
    rw [parityProj_of_eq_single (parityHom_K C k t ν)]
    split_ifs with h
    · rw [Uq.K_mul_K]
      exact hK _ (by rw [map_add, h, ← map_add, h0])
    · rw [zero_mul]
      exact zero_mem A
  suffices ∀ μ : I → ℤ, parityProj C k t (parity I μ) u * Uq.K k t _ μ ∈ A from
    (hA _).mp (by simpa using this 0)
  induction u using Uq.induction_on with
  | algebraMap r =>
    intro μ
    rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_mul_assoc, ← Uq.K_zero]
    exact A.smul_mem (hKν 0 μ) r
  | E i =>
    intro μ
    rw [parityProj_of_eq_single (parityHom_E C k t i)]
    split_ifs with h
    · have h1 := mul_mem (hE i) (hK ((weightLattice C).root i + μ) (by
        rw [map_add, h, ← map_add, h0]))
      rwa [mul_assoc, Uq.K_mul_K, neg_add_cancel_left] at h1
    · rw [zero_mul]
      exact zero_mem A
  | F i =>
    intro μ
    rw [parityProj_of_eq_single (parityHom_F C k t i)]
    split_ifs with h
    · exact mul_mem (hF i) (hK μ h.symm)
    · rw [zero_mul]
      exact zero_mem A
  | K ν => exact hKν ν
  | add a b ha hb => exact fun μ => by rw [map_add, add_mul]; exact add_mem (ha μ) (hb μ)
  | mul a b ha hb =>
    intro μ
    change (parityHom C k t (a * b)).coeff (parity I μ) ∈
      (Subalgebra.toSubmodule A).comap (LinearMap.mulRight k (Uq.K k t _ μ))
    rw [map_mul, AddMonoidAlgebra.coeff_mul]
    refine Submodule.sum_mem _ fun v _ => Submodule.sum_mem _ fun w _ => ?_
    change (if v + w = parity I μ then parityProj C k t v a * parityProj C k t w b else 0) ∈ _
    split_ifs with h
    · obtain ⟨ν, rfl⟩ := exists_parity_eq v
      have h1 := mul_mem (ha ν) (hconj (-ν) (hb (μ - ν)))
      rwa [neg_neg, map_sub, ← h, add_sub_cancel_left, mul_assoc (Uq.K k t _ _), mul_assoc
        (parityProj C k t _ a), ← mul_assoc (Uq.K k t _ _), Uq.K_mul_K, add_neg_cancel, Uq.K_zero,
        one_mul, mul_assoc (parityProj C k t _ b), Uq.K_mul_K, sub_add_cancel, ← mul_assoc] at h1
    · exact zero_mem _

end StatementNotions
