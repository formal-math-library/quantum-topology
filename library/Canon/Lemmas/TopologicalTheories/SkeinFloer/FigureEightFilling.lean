/-
Representations of the fillings of the figure-eight knot: irreducible, or finite cyclic and rigid.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.FiniteOrderDeformation
import Canon.Lemmas.TopologicalTheories.SkeinFloer.FiniteOrderDiagonal
import Canon.Lemmas.Skein.DehnFillingCount.FigureEight.Rigidity

/-!
# Reducible representations of the fillings of the figure-eight knot

A representation in `SL₂(ℂ)` of the group of the `p / q` filling, `p ≠ 0`, either has no common
eigenvector or sends both generators to one matrix whose `p`-th power is one. In the second case it
is diagonalisable and, as the Alexander polynomial has no root on the unit circle, every first order
deformation of it is trivial.

## Main results

* `FarTopology.SkeinFloer.FigureEight.not_exists_eigenvector_or_eq`: the dichotomy.
* `FarTopology.SkeinFloer.FigureEight.exists_conj_diag`: the second case is diagonalisable.
* `FarTopology.SkeinFloer.FigureEight.exists_conj_const`: and it is rigid to first order.
-/

open Matrix Skein.FigureEightFilling
open scoped MatrixGroups

namespace FarTopology.SkeinFloer.FigureEight

/-- On Riley's relation the two triangular matrices have no common eigenvector. -/
theorem not_exists_eigenvector_triangular {m n c d : ℂ} (h : m * n = 1) (hc : c ≠ 0) (hd : d ≠ 0)
    (hφ : rileyRel m n (c * d) = 0) {v : Fin 2 → ℂ} (hv : v ≠ 0) {k l : ℂ}
    (hA : (upperMatrix m n c h).1 *ᵥ v = k • v) (hB : (lowerMatrix m n d h).1 *ᵥ v = l • v) :
    False := by
  have a0 := congrFun hA 0
  have a1 := congrFun hA 1
  have b0 := congrFun hB 0
  have b1 := congrFun hB 1
  simp [coe_upperMatrix, coe_lowerMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two] at a0 a1 b0 b1
  have hv0 : v 0 ≠ 0 := fun h0 => by
    simp only [h0, mul_zero, zero_add, mul_eq_zero, hc, false_or] at a0
    exact hv (funext fun i => by fin_cases i <;> assumption)
  have hv1 : v 1 ≠ 0 := fun h1 => by
    simp only [h1, mul_zero, add_zero, mul_eq_zero, hd, false_or] at b1
    exact hv0 b1
  have hk : k = n := (a1.resolve_right hv1).symm
  have hl : l = m := (b0.resolve_right hv0).symm
  rw [hk] at a0
  rw [hl] at b1
  have ht : c * d + (m - n) ^ 2 = 0 := by
    have : (c * d + (m - n) ^ 2) * v 1 = 0 := by linear_combination d * a0 - (m - n) * b1
    exact (mul_eq_zero.1 this).resolve_right hv1
  have : (1 : ℂ) = 0 := by
    unfold rileyRel at hφ
    rw [show c * d = 2 - (m ^ 2 + n ^ 2) by linear_combination ht + 2 * h] at hφ
    linear_combination hφ
  exact one_ne_zero this

variable {Γ : Type*} [Group Γ] {a b : Γ} {p q : ℤ}

/-- **The dichotomy.** A representation of the filling either has no common eigenvector or takes
equal values, of order dividing `p`, at the two generators. -/
theorem not_exists_eigenvector_or_eq (hp : p ≠ 0) (hf : IsFillingPair p q a b)
    (ρ : Γ →* SL(2, ℂ)) :
    (¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ γ, ∃ k : ℂ, (ρ γ).1 *ᵥ v = k • v) ∨
      (ρ a = ρ b ∧ ρ a ^ p = 1) := by
  obtain ⟨m, hm, htr⟩ := CharacterVariety.exists_add_inv_eq (ρ a).1.trace
  rcases eq_or_exists_conj_triangular hp (hf.map ρ) (mul_inv_cancel₀ hm) htr.symm with
    he | ⟨P, c, d, hA, hB, hc, hd, -, hφ, -⟩
  · refine Or.inr ⟨he, ?_⟩
    have h := (hf.map ρ).2
    rwa [← he, longitudeWord_self, one_zpow, mul_one] at h
  · refine Or.inl fun ⟨v, hv, hev⟩ => ?_
    have key : ∀ γ, ∃ k : ℂ, (P * ρ γ * P⁻¹).1 *ᵥ (P.1 *ᵥ v) = k • (P.1 *ᵥ v) := fun γ => by
      obtain ⟨k, hk⟩ := hev γ
      refine ⟨k, ?_⟩
      rw [← Matrix.mulVec_smul, ← hk, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← SpecialLinearGroup.coe_mul, ← SpecialLinearGroup.coe_mul, inv_mul_cancel_right]
    obtain ⟨k, hk⟩ := key a
    obtain ⟨l, hl⟩ := key b
    rw [hA] at hk
    rw [hB] at hl
    refine not_exists_eigenvector_triangular _ hc hd hφ (fun h0 => hv ?_) hk hl
    have h1 := congrArg ((P⁻¹ : SL(2, ℂ)).1 *ᵥ ·) h0
    simpa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, P.det_coe] using h1

/-- Where the generators take one value of finite order all values are its powers. -/
theorem mem_zpowers {H : Type*} [Group H] (hgen : Subgroup.closure {a, b} = ⊤) (σ : Γ →* H)
    (he : σ a = σ b) (γ : Γ) : σ γ ∈ Subgroup.zpowers (σ a) := by
  have hle : Subgroup.closure {a, b} ≤ (Subgroup.zpowers (σ a)).comap σ := by
    rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    simp only [SetLike.mem_coe, Subgroup.mem_comap, ← he, Subgroup.mem_zpowers, and_self]
  exact hle (hgen ▸ Subgroup.mem_top γ)

/-- The reducible representations of the filling are diagonalisable. -/
theorem exists_conj_diag (hp : p ≠ 0) (hgen : Subgroup.closure {a, b} = ⊤) (ρ : Γ →* SL(2, ℂ))
    (he : ρ a = ρ b) (hpow : ρ a ^ p = 1) :
    ∃ P : SL(2, ℂ), ∀ γ, (P * ρ γ * P⁻¹).1 0 1 = 0 ∧ (P * ρ γ * P⁻¹).1 1 0 = 0 :=
  exists_conj_diag_of_forall_mem_zpowers ρ (Int.natAbs_ne_zero.2 hp) (pow_natAbs_eq_one.2 hpow)
    (mem_zpowers hgen ρ he)

/-- **The reducible representations of the filling are rigid to first order.** A representation
over a square zero extension `S` of `ℂ` whose value at the closed point takes equal values of
order dividing `p` at the generators is conjugate to that value by a matrix that is one there. -/
theorem exists_conj_const {S : Type*} [CommRing S] [Algebra ℂ S] (π : S →ₐ[ℂ] ℂ)
    (hπ : ∀ u v : S, π u = 0 → π v = 0 → u * v = 0) (hp : p ≠ 0) (hf : IsFillingPair p q a b)
    (hgen : Subgroup.closure {a, b} = ⊤) (σ : Γ →* SL(2, S))
    (he : SpecialLinearGroup.map π.toRingHom (σ a) = SpecialLinearGroup.map π.toRingHom (σ b))
    (hpow : SpecialLinearGroup.map π.toRingHom (σ a) ^ p = 1) :
    ∃ Q : GL (Fin 2) S, (Q : Matrix (Fin 2) (Fin 2) S).map π = 1 ∧
      ∀ γ, (σ γ : Matrix (Fin 2) (Fin 2) S) * (Q : Matrix (Fin 2) (Fin 2) S) =
        (Q : Matrix (Fin 2) (Fin 2) S) *
          (σ γ : Matrix (Fin 2) (Fin 2) S).map (fun s => algebraMap ℂ S (π s)) := by
  have : IsLocalRing S := isLocalRing_of_sq_zero π hπ
  obtain ⟨P, m, n, h, hP⟩ :=
    exists_conj_diag_of_pow_eq_one (Int.natAbs_ne_zero.2 hp) (pow_natAbs_eq_one.2 hpow)
  have hmn : π (σ a).1.trace = m + n := by
    rw [← trace_upperMatrix m n 0 h, ← hP, Skein.FigureEightFilling.trace_conj]
    simp [Matrix.trace_fin_two]
  have hm1 : m ^ p = 1 := by
    have hU : upperMatrix m n 0 h ^ p = 1 := by
      rw [← hP, ← MulAut.conj_apply, ← map_zpow, hpow, map_one]
    simpa using congrArg Units.val (units_zpow_mul_zpow_eq_one (q := 0)
      (X := upperMatrix m n 0 h) (Y := 1) (by simp [coe_upperMatrix]) (by simp)
      (Units.mk0 m (left_ne_zero_of_mul_eq_one h)) 1 (by simp [coe_upperMatrix]) (by simp)
      (by rw [zpow_zero, mul_one, hU]))
  have heq : σ a = σ b := eq_of_map_eq π (hf.map σ) he fun h5 => sq_add_sq_ne_three hp h hm1 <| by
    rw [hmn] at h5
    linear_combination h5 - 2 * h
  have hord : σ a ^ p = 1 := by
    have h := (hf.map σ).2
    rwa [← heq, longitudeWord_self, one_zpow, mul_one] at h
  exact exists_conj_const_of_forall_mem_zpowers π hπ σ (Int.natAbs_ne_zero.2 hp)
    (pow_natAbs_eq_one.2 hord) (mem_zpowers hgen σ heq)

end FarTopology.SkeinFloer.FigureEight
