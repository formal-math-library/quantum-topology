/-
The R-matrix and the twist of modules of a restricted quantum group of rank one, on weight
vectors.
-/
import Canon.Lemmas.QuantumGroup.RestrictedRMatrix
import Canon.Lemmas.QuantumGroup.RestrictedWeightShift

/-!
# The R-matrix and the twist in rank one on weight vectors

For a Cartan datum of rank one the longest element has the one-letter reduced word, and the
product formula `RestrictedUq.rMatrixAlong` has a single factor
`∑_t c_t E^(t) ⊗ F^(t)`, `c_t = q_i^(t(t+1)/2) (1 - q_i⁻²)^t [t]!`, after the diagonal factor:

* `rMatrixAlong_singleton`: the product formula along a one-letter word;
* `endTensorEnd_rMatrixAlong_singleton_apply_tmul`: on the tensor of a vector `v` of weight `x`
  and a vector `u` of weight `y` it is `∑_t c_t q^(x + 2t, y - 2t) E^(t) v ⊗ F^(t) u`;
* `twist_singleton_apply`: the twist sends a vector `v` of weight `x` to
  `∑_t c_t q^(x + 2t, x) γ_t F^(t) E^(t) v`, where `K_{2ρ}` multiplies `E^(t) v` by `γ_t`.

All the terms `t ≥ 2` of the formula are present here, unlike on the modules where `E^(2)`
vanishes.
-/

namespace QuantumGroup

namespace RestrictedUq

open TensorProduct

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {B : Type*}
  [CommRing B] (s : Bˣ)
variable {V W : Type*} [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W]
  {ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B V}
  {σ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B W}

/-- The product formula along a word of one letter is the diagonal factor times the sum of the
terms `E^(t) ⊗ F^(t)` of the generators. -/
theorem rMatrixAlong_singleton (i : I) :
    rMatrixAlong C s ρ σ [i] =
      (∑ᶠ x : (I → ℤ) × (I → ℤ), ((s ^ C.scaledWeightForm x.1 x.2 : Bˣ) : B) •
          (weightProj ρ x.1 ⊗ₜ[B] weightProj σ x.2)) *
        ∑ᶠ t : ℕ, (((qRoot C s i ^ (t * (t + 1) / 2) : Bˣ) : B) *
            (1 - ((qRoot C s i ^ (-2 : ℤ) : Bˣ) : B)) ^ t * qFactorial (qRoot C s i) t) •
          (ρ (E (RootDatum.rootLattice C) B (s ^ C.index) i t) ⊗ₜ[B]
            σ (F (RootDatum.rootLattice C) B (s ^ C.index) i t)) := by
  rw [rMatrixAlong]
  simp only [List.length_singleton, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one]
  rfl

/-- The element `∑ β α` of a product `Z (X ⊗ Y)` of two-tensors, on a vector `v`, is that of
`Z (1 ⊗ Y)` on `X v`. -/
theorem mul'_comm_mul_tmul_apply (Z : Module.End B V ⊗[B] Module.End B V)
    (X Y : Module.End B V) (v : V) :
    LinearMap.mul' B (Module.End B V)
        (TensorProduct.comm B (Module.End B V) (Module.End B V) (Z * (X ⊗ₜ[B] Y))) v =
      LinearMap.mul' B (Module.End B V)
        (TensorProduct.comm B (Module.End B V) (Module.End B V) (Z * (1 ⊗ₜ[B] Y))) (X v) := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul z₁ z₂ =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.comm_tmul,
      LinearMap.mul'_apply, Module.End.mul_apply, mul_one]
  | add Z₁ Z₂ h₁ h₂ => simp only [add_mul, map_add, LinearMap.add_apply, h₁, h₂]

variable [Unique I]

/-- **The R-matrix in rank one on weight vectors.**  For two modules of a quantum group of rank
one with finitely many weights, each weight space complementary to the span of the others, on
the first of which the divided powers `E^(t)` vanish for `t ≥ N`: the product formula along the
one-letter word sends the tensor of a vector `v` of weight `x` and a vector `u` of weight `y` to
`∑_{t < N} c_t q^(x + 2t, y - 2t) E^(t) v ⊗ F^(t) u`, with the coefficients
`c_t = q_i^(t(t+1)/2) (1 - q_i⁻²)^t [t]!`. -/
theorem endTensorEnd_rMatrixAlong_singleton_apply_tmul
    (hfρ : (Function.support (weightProj ρ)).Finite)
    (hfσ : (Function.support (weightProj σ)).Finite)
    (hcρ : ∀ z : I → ℤ,
      IsCompl (weightSpace ρ z) (⨆ z' : {z' : I → ℤ // z' ≠ z}, weightSpace ρ z'))
    (hcσ : ∀ z : I → ℤ,
      IsCompl (weightSpace σ z) (⨆ z' : {z' : I → ℤ // z' ≠ z}, weightSpace σ z'))
    (N : ℕ) (hN : ∀ t, N ≤ t → ρ (E (RootDatum.rootLattice C) B (s ^ C.index) default t) = 0)
    {x y : I → ℤ} {v : V} {u : W} (hv : v ∈ weightSpace ρ x) (hu : u ∈ weightSpace σ y) :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B) (rMatrixAlong C s ρ σ [default])
        (v ⊗ₜ[B] u) =
      ∑ t ∈ Finset.range N,
        (((qRoot C s default ^ (t * (t + 1) / 2) : Bˣ) : B) *
            (1 - ((qRoot C s default ^ (-2 : ℤ) : Bˣ) : B)) ^ t *
            qFactorial (qRoot C s default) t *
          ((s ^ C.scaledWeightForm (fun _ => x default + 2 * (t : ℤ))
            (fun _ => y default - 2 * (t : ℤ)) : Bˣ) : B)) •
          (ρ (E (RootDatum.rootLattice C) B (s ^ C.index) default t) v ⊗ₜ[B]
            σ (F (RootDatum.rootLattice C) B (s ^ C.index) default t) u) := by
  rw [rMatrixAlong_singleton, map_mul, Module.End.mul_apply,
    WeightData.finsum_nat_eq_sum_range _ N
      (fun t ht => by rw [hN t ht, TensorProduct.zero_tmul, smul_zero]),
    map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul, LinearMap.smul_apply, Module.endTensorEndAlgHom_apply,
    TensorProduct.AlgebraTensorModule.map_tmul, map_smul,
    endTensorEnd_finsum_weightProj_apply_tmul C s hfρ hfσ
      (fun x y => ((s ^ C.scaledWeightForm x y : Bˣ) : B))
      (E_apply_mem_weightSpace hv t) (hcρ _) (F_apply_mem_weightSpace hu t) (hcσ _),
    smul_smul]

/-- **The twist in rank one on weight vectors.**  For a module of a quantum group of rank one
with finitely many weights, each weight space complementary to the span of the others, on which
the divided powers `E^(t)` vanish for `t ≥ N`: the twist sends a vector `v` of weight `x` to
`∑_{t < N} c_t q^(x + 2t, x) γ_t F^(t) E^(t) v`, where `K_{2ρ}` multiplies `E^(t) v` by `γ_t`
and `c_t = q_i^(t(t+1)/2) (1 - q_i⁻²)^t [t]!`. -/
theorem twist_singleton_apply
    (hfρ : (Function.support (weightProj ρ)).Finite)
    (hcρ : ∀ z : I → ℤ,
      IsCompl (weightSpace ρ z) (⨆ z' : {z' : I → ℤ // z' ≠ z}, weightSpace ρ z'))
    (hw : C.IsLongestWord [default])
    (N : ℕ) (hN : ∀ t, N ≤ t → ρ (E (RootDatum.rootLattice C) B (s ^ C.index) default t) = 0)
    {x : I → ℤ} {v : V} (hv : v ∈ weightSpace ρ x) (γ : ℕ → B)
    (hg : ∀ t, ρ (K (RootDatum.rootLattice C) B (s ^ C.index) C.twoRho)
        (ρ (E (RootDatum.rootLattice C) B (s ^ C.index) default t) v) =
      γ t • ρ (E (RootDatum.rootLattice C) B (s ^ C.index) default t) v) :
    twist C s ρ [default] v =
      ∑ t ∈ Finset.range N,
        (((qRoot C s default ^ (t * (t + 1) / 2) : Bˣ) : B) *
            (1 - ((qRoot C s default ^ (-2 : ℤ) : Bˣ) : B)) ^ t *
            qFactorial (qRoot C s default) t *
          ((s ^ C.scaledWeightForm (fun _ => x default + 2 * (t : ℤ)) x : Bˣ) : B) * γ t) •
          ρ (F (RootDatum.rootLattice C) B (s ^ C.index) default t)
            (ρ (E (RootDatum.rootLattice C) B (s ^ C.index) default t) v) := by
  have hx : ∀ t : ℕ, (fun _ : I => x default + 2 * (t : ℤ) - 2 * (t : ℤ)) = x := by
    intro t
    funext i
    rw [Unique.eq_default i]
    ring
  rw [twist, rMatrix_eq_rMatrixAlong s ρ ρ hw, rMatrixAlong_singleton, ← mul_assoc,
    WeightData.finsum_nat_eq_sum_range _ N
      (fun t ht => by rw [hN t ht, TensorProduct.zero_tmul, smul_zero]),
    Finset.mul_sum, map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hE := E_apply_mem_weightSpace (ρ := ρ) hv t
  have hF := F_apply_mem_weightSpace (ρ := ρ) hE t
  rw [hx t] at hF
  have hPE : ∀ a, weightProj ρ a (ρ (E (RootDatum.rootLattice C) B (s ^ C.index) default t) v) =
      if a = (fun _ => x default + 2 * (t : ℤ)) then
        ρ (E (RootDatum.rootLattice C) B (s ^ C.index) default t) v else 0 := by
    intro a
    split_ifs with h
    · rw [h]
      exact weightProj_apply_of_mem ρ (hcρ _) hE
    · exact weightProj_apply_of_mem_of_ne ρ (Ne.symm h) hE
  have hPF : ∀ b, weightProj ρ b (ρ (F (RootDatum.rootLattice C) B (s ^ C.index) default t)
        (ρ (E (RootDatum.rootLattice C) B (s ^ C.index) default t) v)) =
      if b = x then ρ (F (RootDatum.rootLattice C) B (s ^ C.index) default t)
        (ρ (E (RootDatum.rootLattice C) B (s ^ C.index) default t) v) else 0 := by
    intro b
    split_ifs with h
    · rw [h]
      exact weightProj_apply_of_mem ρ (hcρ _) hF
    · exact weightProj_apply_of_mem_of_ne ρ (Ne.symm h) hF
  rw [mul_smul_comm, map_smul, map_smul, LinearMap.smul_apply, mul'_comm_mul_tmul_apply,
    WeightData.finsum_prod_eq_sum _ hfρ.toFinset hfρ.toFinset]
  · simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      map_sum, map_smul, TensorProduct.comm_tmul, LinearMap.mul'_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, Module.End.mul_apply, hPE, apply_ite, map_zero, hg, smul_zero,
      hPF]
    by_cases h1 : weightProj ρ (fun _ => x default + 2 * (t : ℤ)) = 0
    · have hE0 : ρ (E (RootDatum.rootLattice C) B (s ^ C.index) default t) v = 0 := by
        rw [← weightProj_apply_of_mem ρ (hcρ _) hE, h1, LinearMap.zero_apply]
      simp [hE0]
    by_cases h2 : weightProj ρ x = 0
    · have hF0 : ρ (F (RootDatum.rootLattice C) B (s ^ C.index) default t)
          (ρ (E (RootDatum.rootLattice C) B (s ^ C.index) default t) v) = 0 := by
        rw [← weightProj_apply_of_mem ρ (hcρ _) hF, h2, LinearMap.zero_apply]
      simp [hF0]
    simp [h1, h2, smul_smul, mul_assoc]
  · rintro a b (h | h)
    · rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at h
      simp [h]
    · rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at h
      simp [h]

end RestrictedUq

end QuantumGroup
