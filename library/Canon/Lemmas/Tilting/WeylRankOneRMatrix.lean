/-
The R-matrix and the twist of the Weyl modules of quantum `sl₂` on their coordinate vectors.
-/
import Canon.Lemmas.QuantumGroup.RestrictedRankOneRMatrix
import Canon.Lemmas.QuantumGroup.NaturalModule
import Canon.Lemmas.RootSystem.RankOneWord
import Canon.Lemmas.Tilting.RankOneDual
import Canon.Lemmas.Tilting.RankOneWeightProj

/-!
# The Weyl modules of quantum `𝔰𝔩₂`: the R-matrix and the twist on coordinate vectors

The Weyl module `V(n)` of a quantum group of rank one at any unit has the coordinate vectors
`e_0, …, e_n`, with `e_j` of weight `n - 2 j`.

* `action_E_rankOneCoord_symm_single`, `action_E_rankOneCoord_symm_single_of_lt`,
  `action_F_rankOneCoord_symm_single`: the divided powers on the coordinate vectors,
  `E^(r) e_j = [n - j + r choose r] e_(j - r)` and `F^(r) e_j = [j + r choose r] e_(j + r)`;
* `rankOneCoord_symm_single_ext`: linear maps that agree on the coordinate vectors are equal;
* `twist_rankOneCoord_symm_single`: in type `A₁` at `q = s ^ 2` the twist of `V(n)` multiplies
  `e_j` by `∑_t c_t s^((n - 2j + 2t)(n - 2j)) q^(n - 2j + 2t) [n - j + t choose t] [j choose t]`,
  with `c_t = q^(t(t+1)/2) (1 - q⁻²)^t [t]!`;
* `endTensorEnd_rMatrixAlong_weylModule_two_low_hw`, `twist_weylModule_two`: on `V(2)`, where
  the second divided powers do not vanish, the R-matrix sends `e_2 ⊗ e_0` to
  `q⁻² e_2 ⊗ e_0 + (q - q⁻¹) e_1 ⊗ e_1 + q⁻¹ (q - q⁻¹)² (q + q⁻¹) e_0 ⊗ e_2`, and the twist is
  the scalar `s ^ 8 = q ^ 4`.
-/

namespace Tilting

open QuantumGroup TensorProduct

section RankOne

variable {I : Type*} [Unique I] (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)
  (x : I → ℤ) (n : ℕ) (hx : x default = n)

/-- In rank one the divided power `E^(r)` sends the `j`-th coordinate vector of the Weyl module
of highest weight `n` to `[n - j + r choose r]` times the `(j - r)`-th one. -/
theorem action_E_rankOneCoord_symm_single (i : I) (r : ℕ) {j j' : Fin (n + 1)}
    (h : (j' : ℕ) + r = j) :
    WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r)
        ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single j 1)) =
      qBinomial (ζ ^ C.d default) (n - (j' : ℕ)) r •
        (WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single j' 1) := by
  apply (WeylModule.rankOneCoord C B ζ x n hx).injective
  ext k
  rw [← WeylModule.smul_eq_action, rankOneCoord_E_smul_symm_single, map_smul,
    LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases hk : k = j'
  · subst hk
    rw [if_pos h, if_pos rfl, mul_one]
  · rw [if_neg hk, mul_zero, if_neg]
    intro h'
    exact hk (Fin.ext (by omega))

/-- In rank one the divided power `E^(r)` kills the `j`-th coordinate vector of the Weyl module
of highest weight `n` when `j < r`. -/
theorem action_E_rankOneCoord_symm_single_of_lt (i : I) {r : ℕ} {j : Fin (n + 1)}
    (h : (j : ℕ) < r) :
    WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r)
        ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single j 1)) = 0 := by
  apply (WeylModule.rankOneCoord C B ζ x n hx).injective
  ext k
  rw [← WeylModule.smul_eq_action, rankOneCoord_E_smul_symm_single, map_zero, if_neg (by omega)]
  rfl

/-- In rank one the divided power `F^(r)` sends the `j`-th coordinate vector of the Weyl module
of highest weight `n` to `[j + r choose r]` times the `(j + r)`-th one. -/
theorem action_F_rankOneCoord_symm_single (i : I) (r : ℕ) {j j' : Fin (n + 1)}
    (h : (j' : ℕ) = j + r) :
    WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r)
        ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single j 1)) =
      qBinomial (ζ ^ C.d default) (j' : ℕ) r •
        (WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single j' 1) := by
  apply (WeylModule.rankOneCoord C B ζ x n hx).injective
  ext k
  rw [← WeylModule.smul_eq_action, rankOneCoord_F_smul_symm_single, map_smul,
    LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases hk : k = j'
  · subst hk
    rw [if_pos h, if_pos rfl, mul_one]
  · rw [if_neg hk, mul_zero, if_neg]
    intro h'
    exact hk (Fin.ext (by omega))

/-- Linear maps on the Weyl module of highest weight `n` in rank one are equal when they agree on
the coordinate vectors. -/
theorem rankOneCoord_symm_single_ext {M : Type*} [AddCommMonoid M] [Module B M]
    {f g : WeylModule C B ζ x →ₗ[B] M}
    (h : ∀ j : Fin (n + 1), f ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single j 1)) =
      g ((WeylModule.rankOneCoord C B ζ x n hx).symm (Pi.single j 1))) : f = g := by
  have h2 : f ∘ₗ (WeylModule.rankOneCoord C B ζ x n hx).symm.toLinearMap =
      g ∘ₗ (WeylModule.rankOneCoord C B ζ x n hx).symm.toLinearMap :=
    (Pi.basisFun B (Fin (n + 1))).ext fun j => by simpa using h j
  ext w
  simpa using LinearMap.congr_fun h2 (WeylModule.rankOneCoord C B ζ x n hx w)

end RankOne

section TypeAOne

variable (B : Type*) [CommRing B] (s : Bˣ)

/-- **The twist of the Weyl modules of quantum `sl₂` on the coordinate vectors.**  In type `A₁`
at `q = s ^ 2` the twist of the Weyl module `V(n)` multiplies the coordinate vector `e_j`, of
weight `n - 2 j`, by
`∑_t c_t s^((n - 2j + 2t)(n - 2j)) q^(n - 2j + 2t) [n - j + t choose t] [j choose t]`, with
`c_t = q^(t(t+1)/2) (1 - q⁻²)^t [t]!`; the terms `t > j` vanish. -/
theorem twist_rankOneCoord_symm_single (n : ℕ) (j : Fin (n + 1)) :
    RestrictedUq.twist (CartanDatum.typeA 1) s
        (WeylModule.action (CartanDatum.typeA 1) B (s ^ (CartanDatum.typeA 1).index) ![(n : ℤ)])
        [0]
        ((WeylModule.rankOneCoord (CartanDatum.typeA 1) B (s ^ (CartanDatum.typeA 1).index)
          ![(n : ℤ)] n rfl).symm (Pi.single j 1)) =
      (∑ t ∈ Finset.range (n + 1),
        (((s ^ 2) ^ (t * (t + 1) / 2) : Bˣ) : B) * (1 - (((s ^ 2) ^ (-2 : ℤ) : Bˣ) : B)) ^ t *
          qFactorial (s ^ 2) t *
          ((s ^ (((n : ℤ) - 2 * ((j : ℕ) : ℤ) + 2 * (t : ℤ)) *
            ((n : ℤ) - 2 * ((j : ℕ) : ℤ))) : Bˣ) : B) *
          (((s ^ 2) ^ ((n : ℤ) - 2 * ((j : ℕ) : ℤ) + 2 * (t : ℤ)) : Bˣ) : B) *
          (qBinomial (s ^ 2) (n - (j : ℕ) + t) t * qBinomial (s ^ 2) (j : ℕ) t)) •
        (WeylModule.rankOneCoord (CartanDatum.typeA 1) B (s ^ (CartanDatum.typeA 1).index)
          ![(n : ℤ)] n rfl).symm (Pi.single j 1) := by
  have hq : RestrictedUq.qRoot (CartanDatum.typeA 1) s default = s ^ 2 := by
    rw [RestrictedUq.qRoot, CartanDatum.index_typeA_one]
    exact pow_one _
  have hq' : (s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d default = s ^ 2 := hq
  have hv := rankOneCoord_symm_single_mem_weightSpace (CartanDatum.typeA 1) B
    (s ^ (CartanDatum.typeA 1).index) ![(n : ℤ)] n rfl j
  have hT := RestrictedUq.twist_singleton_apply (CartanDatum.typeA 1) s
    (ρ := WeylModule.action (CartanDatum.typeA 1) B (s ^ (CartanDatum.typeA 1).index) ![(n : ℤ)])
    (WeylModule.finite_support_weightProj_rankOne (CartanDatum.typeA 1) B _ _ n rfl)
    (WeylModule.isCompl_weightSpace_rankOne (CartanDatum.typeA 1) B _ _ n rfl)
    (CartanDatum.isLongestWord_singleton _ 0) (n + 1)
    (fun t ht => WeylModule.action_E_of_lt (CartanDatum.typeA 1) B _ _ n rfl _ (by omega)) hv
    (fun t => (((s ^ 2) ^ ((n : ℤ) - 2 * ((j : ℕ) : ℤ) + 2 * (t : ℤ)) : Bˣ) : B))
    (fun t => by
      rw [CartanDatum.twoRho_typeA_one]
      have h := (RestrictedUq.E_apply_mem_weightSpace hv t default).1
      rw [hq'] at h
      exact h)
  refine hT.trans ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hq, CartanDatum.scaledWeightForm_typeA_one]
  by_cases htj : t ≤ (j : ℕ)
  · have hE := action_E_rankOneCoord_symm_single (CartanDatum.typeA 1) B
      (s ^ (CartanDatum.typeA 1).index) ![(n : ℤ)] n rfl 0 t (j := j)
      (j' := ⟨(j : ℕ) - t, by omega⟩) (by simp; omega)
    have hF := action_F_rankOneCoord_symm_single (CartanDatum.typeA 1) B
      (s ^ (CartanDatum.typeA 1).index) ![(n : ℤ)] n rfl 0 t (j := ⟨(j : ℕ) - t, by omega⟩)
      (j' := j) (by simp; omega)
    have hnj : n - ((j : ℕ) - t) = n - (j : ℕ) + t := by
      have := j.isLt
      omega
    rw [hq'] at hE hF
    simp only [hnj] at hE
    erw [hE, map_smul, hF, smul_smul, smul_smul]
    congr 1
    ring
  · have hE := action_E_rankOneCoord_symm_single_of_lt (CartanDatum.typeA 1) B
      (s ^ (CartanDatum.typeA 1).index) ![(n : ℤ)] n rfl 0 (r := t) (j := j) (by omega)
    erw [hE, map_zero, smul_zero, qBinomial_eq_zero_of_lt _ (by omega : (j : ℕ) < t), mul_zero,
      mul_zero, zero_smul]

/-- **The R-matrix of the Weyl module `V(2)` of quantum `sl₂`, with the second divided powers.**
In type `A₁` at `q = s ^ 2` the product formula along the word `0` sends the tensor
`e_2 ⊗ e_0` of the lowest and the highest weight vector of `V(2)` to
`q⁻² e_2 ⊗ e_0 + (q - q⁻¹) e_1 ⊗ e_1 + q⁻¹ (q - q⁻¹)² (q + q⁻¹) e_0 ⊗ e_2`: the last term is
that of `E^(2) ⊗ F^(2)`, with the coefficient `q³ (1 - q⁻²)² [2]!`. -/
theorem endTensorEnd_rMatrixAlong_weylModule_two_low_hw :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B)
        (RestrictedUq.rMatrixAlong (CartanDatum.typeA 1) s
          (WeylModule.action (CartanDatum.typeA 1) B (s ^ (CartanDatum.typeA 1).index)
            ![((2 : ℕ) : ℤ)])
          (WeylModule.action (CartanDatum.typeA 1) B (s ^ (CartanDatum.typeA 1).index)
            ![((2 : ℕ) : ℤ)]) [0])
        ((WeylModule.rankOneCoord (CartanDatum.typeA 1) B (s ^ (CartanDatum.typeA 1).index)
            ![((2 : ℕ) : ℤ)] 2 rfl).symm (Pi.single 2 1) ⊗ₜ[B]
          (WeylModule.rankOneCoord (CartanDatum.typeA 1) B (s ^ (CartanDatum.typeA 1).index)
            ![((2 : ℕ) : ℤ)] 2 rfl).symm (Pi.single 0 1)) =
      ((s⁻¹ : Bˣ) : B) ^ 4 •
          ((WeylModule.rankOneCoord (CartanDatum.typeA 1) B (s ^ (CartanDatum.typeA 1).index)
              ![((2 : ℕ) : ℤ)] 2 rfl).symm (Pi.single 2 1) ⊗ₜ[B]
            (WeylModule.rankOneCoord (CartanDatum.typeA 1) B (s ^ (CartanDatum.typeA 1).index)
              ![((2 : ℕ) : ℤ)] 2 rfl).symm (Pi.single 0 1)) +
        ((s : B) ^ 2 - ((s⁻¹ : Bˣ) : B) ^ 2) •
          ((WeylModule.rankOneCoord (CartanDatum.typeA 1) B (s ^ (CartanDatum.typeA 1).index)
              ![((2 : ℕ) : ℤ)] 2 rfl).symm (Pi.single 1 1) ⊗ₜ[B]
            (WeylModule.rankOneCoord (CartanDatum.typeA 1) B (s ^ (CartanDatum.typeA 1).index)
              ![((2 : ℕ) : ℤ)] 2 rfl).symm (Pi.single 1 1)) +
        (((s⁻¹ : Bˣ) : B) ^ 2 * ((s : B) ^ 2 - ((s⁻¹ : Bˣ) : B) ^ 2) ^ 2 *
            ((s : B) ^ 2 + ((s⁻¹ : Bˣ) : B) ^ 2)) •
          ((WeylModule.rankOneCoord (CartanDatum.typeA 1) B (s ^ (CartanDatum.typeA 1).index)
              ![((2 : ℕ) : ℤ)] 2 rfl).symm (Pi.single 0 1) ⊗ₜ[B]
            (WeylModule.rankOneCoord (CartanDatum.typeA 1) B (s ^ (CartanDatum.typeA 1).index)
              ![((2 : ℕ) : ℤ)] 2 rfl).symm (Pi.single 2 1)) := by
  have hR := RestrictedUq.endTensorEnd_rMatrixAlong_singleton_apply_tmul (CartanDatum.typeA 1) s
    (ρ := WeylModule.action (CartanDatum.typeA 1) B (s ^ (CartanDatum.typeA 1).index)
      ![((2 : ℕ) : ℤ)])
    (σ := WeylModule.action (CartanDatum.typeA 1) B (s ^ (CartanDatum.typeA 1).index)
      ![((2 : ℕ) : ℤ)])
    (WeylModule.finite_support_weightProj_rankOne (CartanDatum.typeA 1) B _ _ 2 rfl)
    (WeylModule.finite_support_weightProj_rankOne (CartanDatum.typeA 1) B _ _ 2 rfl)
    (WeylModule.isCompl_weightSpace_rankOne (CartanDatum.typeA 1) B _ _ 2 rfl)
    (WeylModule.isCompl_weightSpace_rankOne (CartanDatum.typeA 1) B _ _ 2 rfl) 3
    (fun t ht => WeylModule.action_E_of_lt (CartanDatum.typeA 1) B _ _ 2 rfl _ (by omega))
    (rankOneCoord_symm_single_mem_weightSpace (CartanDatum.typeA 1) B _ _ 2 rfl 2)
    (rankOneCoord_symm_single_mem_weightSpace (CartanDatum.typeA 1) B _ _ 2 rfl 0)
  refine hR.trans ?_
  clear hR
  have e0 := action_E_rankOneCoord_symm_single (CartanDatum.typeA 1) B
    (s ^ (CartanDatum.typeA 1).index) ![((2 : ℕ) : ℤ)] 2 rfl 0 0 (j := 2) (j' := 2) rfl
  have e1 := action_E_rankOneCoord_symm_single (CartanDatum.typeA 1) B
    (s ^ (CartanDatum.typeA 1).index) ![((2 : ℕ) : ℤ)] 2 rfl 0 1 (j := 2) (j' := 1) rfl
  have e2 := action_E_rankOneCoord_symm_single (CartanDatum.typeA 1) B
    (s ^ (CartanDatum.typeA 1).index) ![((2 : ℕ) : ℤ)] 2 rfl 0 2 (j := 2) (j' := 0) rfl
  have f0 := action_F_rankOneCoord_symm_single (CartanDatum.typeA 1) B
    (s ^ (CartanDatum.typeA 1).index) ![((2 : ℕ) : ℤ)] 2 rfl 0 0 (j := 0) (j' := 0) rfl
  have f1 := action_F_rankOneCoord_symm_single (CartanDatum.typeA 1) B
    (s ^ (CartanDatum.typeA 1).index) ![((2 : ℕ) : ℤ)] 2 rfl 0 1 (j := 0) (j' := 1) rfl
  have f2 := action_F_rankOneCoord_symm_single (CartanDatum.typeA 1) B
    (s ^ (CartanDatum.typeA 1).index) ![((2 : ℕ) : ℤ)] 2 rfl 0 2 (j := 0) (j' := 2) rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  erw [e0, e1, e2, f0, f1, f2]
  have hq : RestrictedUq.qRoot (CartanDatum.typeA 1) s default = s ^ 2 := by
    rw [RestrictedUq.qRoot, CartanDatum.index_typeA_one]
    exact pow_one _
  have h := s.inv_mul
  simp only [hq, CartanDatum.scaledWeightForm_typeA_one, qFactorial_zero, qFactorial_one,
    qFactorial_two, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  simp [qBinomial_self, ← inv_pow]
  clear e0 e1 e2 f0 f1 f2 hq
  simp only [← TensorProduct.smul_tmul']
  match_scalars <;> grind

/-- **The twist of the Weyl module `V(2)` of quantum `sl₂`.**  In type `A₁` at `q = s ^ 2` the
twist of `V(2)` is the scalar `s ^ 8 = q ^ 4` on the whole module: on the lowest weight vector
the terms of `E^(t)`, `t = 0, 1, 2`, contribute `1`, `q² - q⁻²` and `q (q - q⁻¹)² (q + q⁻¹)`. -/
theorem twist_weylModule_two :
    RestrictedUq.twist (CartanDatum.typeA 1) s
        (WeylModule.action (CartanDatum.typeA 1) B (s ^ (CartanDatum.typeA 1).index)
          ![((2 : ℕ) : ℤ)]) [0] =
      (s : B) ^ 8 • (1 : Module.End B _) := by
  refine rankOneCoord_symm_single_ext (CartanDatum.typeA 1) B _ _ 2 rfl fun j => ?_
  rw [twist_rankOneCoord_symm_single, LinearMap.smul_apply, Module.End.one_apply]
  congr 1
  have h := s.inv_mul
  have z1 : ∀ v : Bˣ, qBinomial v 0 1 = 0 := fun v => qBinomial_zero_succ v 0
  have z2 : ∀ v : Bˣ, qBinomial v 0 2 = 0 := fun v => qBinomial_zero_succ v 1
  have z3 : ∀ v : Bˣ, qBinomial v 1 2 = 0 := fun v => qBinomial_eq_zero_of_lt v (by norm_num)
  fin_cases j <;>
    simp [Finset.sum_range_succ, qBinomial_self, qBinomial_zero_right, qBinomial_one_right,
      qFactorial_two, qInt_two, z1, z2, z3, ← inv_pow] <;>
    grind

end TypeAOne

end Tilting
