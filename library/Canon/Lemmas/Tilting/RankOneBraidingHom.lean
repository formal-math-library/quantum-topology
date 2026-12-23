/-
The braiding of the R-matrix of quantum `sl₂` is a homomorphism of modules.
-/
import Canon.Lemmas.Tilting.RankOneRMatrix
import Canon.Lemmas.QuantumGroup.RestrictedAntipode

/-!
# The braiding of the R-matrix of quantum `sl₂` is a homomorphism of modules

For the Cartan datum of type `A₁` and a unit `s` of a field of characteristic zero, the braiding
of the R-matrix of two finite-dimensional modules `V`, `W` of type 1 of the restricted quantum
group at `q = s ^ 2`, along the one-letter word, commutes with the action of the quantum group
on `V ⊗ W` and on `W ⊗ V` (`QuantumGroup.RestrictedUq.isRepHom_braiding_typeA_one`), at every
`s`, roots of unity included.

On the tensor of two weight vectors both composites with a divided power `E^(n)` are sums over
the power `m` of `E` on the first vector, and the terms of index `m` agree by the relation
between the quasi-R-matrix and the divided powers
(`QuantumGroup.RestrictedUq.sum_quasiCoeff_smul_F_pow_mul_E`); likewise for `F^(n)`.
-/

namespace QuantumGroup.RestrictedUq

open TensorProduct Finset

/-- A double sum over `j < n`, `t < N` whose terms vanish for `t + j ≥ N`, by the value `m` of
`t + j`. -/
theorem sum_range_sum_range_eq_sum_add {M : Type*} [AddCommMonoid M] (n N : ℕ)
    (f g : ℕ → ℕ → M) (hf : ∀ j t, N ≤ t + j → f j t = 0)
    (hg : ∀ m, ∀ j ∈ range n, j ≤ m → g m j = f j (m - j))
    (hg0 : ∀ m j, m < j → g m j = 0) :
    ∑ j ∈ range n, ∑ t ∈ range N, f j t = ∑ m ∈ range N, ∑ j ∈ range n, g m j := by
  rw [sum_comm (s := range N)]
  refine sum_congr rfl fun j hj => ?_
  rcases le_or_gt N j with hNj | hNj
  · rw [sum_eq_zero fun t _ => hf j t (by omega),
      sum_eq_zero fun m hm => hg0 m j (by have := mem_range.1 hm; omega)]
  · obtain ⟨d, rfl⟩ : ∃ d, N = j + d := ⟨N - j, by omega⟩
    rw [sum_range_add (fun m => g m j), sum_eq_zero (fun m hm => hg0 m j (mem_range.1 hm)),
      zero_add, add_comm j d, sum_range_add (fun t => f j t),
      sum_eq_zero (fun i _ => hf j (d + i) (by omega)), add_zero]
    refine sum_congr rfl fun t _ => ?_
    rw [hg (j + t) j hj (by omega), Nat.add_sub_cancel_left]

variable {k : Type*} [Field k] [Algebra ℚ k] (s : kˣ)
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k
    (s ^ (CartanDatum.typeA 1).index) →ₐ[k] Module.End k V}
  {σ : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k
    (s ^ (CartanDatum.typeA 1).index) →ₐ[k] Module.End k W}

omit [Algebra ℚ k] in
/-- The powers of `F = F^(1)` lower the weight. -/
theorem F_one_pow_apply_mem_weightSpace {x : ℤ} {v : V} (hv : v ∈ weightSpace ρ fun _ => x)
    (j : ℕ) : ρ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index)
        0 1 ^ j) v ∈ weightSpace ρ fun _ => x - 2 * (j : ℤ) := by
  rw [F_one_pow, map_smul, LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (F_apply_mem_weightSpace_typeA_one s hv j)

omit [Algebra ℚ k] in
/-- The powers of `E = E^(1)` raise the weight. -/
theorem E_one_pow_apply_mem_weightSpace {x : ℤ} {v : V} (hv : v ∈ weightSpace ρ fun _ => x)
    (j : ℕ) : ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index)
        0 1 ^ j) v ∈ weightSpace ρ fun _ => x + 2 * (j : ℤ) := by
  rw [E_one_pow, map_smul, LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (E_apply_mem_weightSpace_typeA_one s hv j)

omit [Algebra ℚ k] in
/-- The relation between the quasi-R-matrix and the divided powers of `E`, on a vector of
weight `y`. -/
theorem sum_smul_F_pow_E_apply {y : ℤ} {u : W} (hu : u ∈ weightSpace σ fun _ => y) (m n : ℕ) :
    ∑ a ∈ range (n + 1), (Sl2RMatrix.quasiCoeff ((s ^ (CartanDatum.typeA 1).index) ^
        (CartanDatum.typeA 1).d 0) (m - a) *
        (((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0))⁻¹ : kˣ) : k) ^ (a * (n -
            a)) * qBinomial ((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) m a *
        ((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) ^ (y + 2 * ((n - a : ℕ) :
            ℤ)) : kˣ) : k) ^ a) •
        σ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 1 ^
            (m - a)) (σ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
            1).index) 0 (n - a)) u) =
      ∑ a ∈ range (n + 1), (Sl2RMatrix.quasiCoeff ((s ^ (CartanDatum.typeA 1).index) ^
          (CartanDatum.typeA 1).d 0) (m - a) *
        (((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0))⁻¹ : kˣ) : k) ^ (a * (n -
            a)) * qBinomial ((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) m a *
        (((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) ^ (y - 2 * ((m - a : ℕ) :
            ℤ)))⁻¹ : kˣ) : k) ^ a) •
        σ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 (n
            - a)) (σ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
            1).index) 0 1 ^ (m - a)) u) := by
  have h := congrArg (fun X => σ X u) (sum_quasiCoeff_smul_F_pow_mul_E
    (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 m n)
  simp only [map_sum, map_smul, map_mul, LinearMap.sum_apply, LinearMap.smul_apply,
    Module.End.mul_apply] at h
  refine (sum_congr rfl fun a _ => ?_).trans (h.trans (sum_congr rfl fun a _ => ?_))
  · rw [K_root_pow_apply_of_mem_weightSpace (E_apply_mem_weightSpace_typeA_one s hu (n - a)) 0 a,
      map_smul,
      smul_smul]
  · rw [K_neg_root_pow_apply_of_mem_weightSpace (F_one_pow_apply_mem_weightSpace s hu (m - a)) 0 a,
      map_smul, smul_smul]

/-- The coproduct of the divided power `E^(n)` on a tensor product, summed in the opposite
order: `∑ₐ q ^ (-a (n - a)) E^(n - a) ⊗ K ^ (n - a) E^(a)`. -/
theorem tensorRep_E_tmul_reflect (n : ℕ) (v : V) (u : W) :
    Hopf.tensorRep ρ σ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
        1).index) 0 n) (v ⊗ₜ[k] u) =
      ∑ a ∈ range (n + 1), ((((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0))⁻¹ :
          kˣ) : k) ^ (a * (n - a))) •
        (ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 (n
            - a)) v ⊗ₜ[k] σ (K (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
            (CartanDatum.typeA 1).index) ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0) ^ (n
            - a)) (σ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
            1).index) 0 a) u)) := by
  rw [tensorRep_E_tmul, ← sum_range_reflect]
  refine sum_congr rfl fun a ha => ?_
  have han : a ≤ n := Nat.lt_succ_iff.1 (mem_range.1 ha)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self han, mul_comm]

/-- The braiding after the divided power `E^(n)`, on a tensor of weight vectors, as a sum over
the power `m` of `E` on the first vector. -/
theorem braiding_tensorRep_E_tmul [Module.Finite k V] [Module.Finite k W] (hρ : IsTypeOne ρ)
    (hσ : IsTypeOne σ) {N : ℕ} (hN : ∀ t, N ≤ t → ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1))
        k (s ^ (CartanDatum.typeA 1).index) 0 t) = 0) {x y : ℤ} {v : V} {u : W}
    (hv : v ∈ weightSpace ρ fun _ => x) (hu : u ∈ weightSpace σ fun _ => y) (n : ℕ) :
    braiding (CartanDatum.typeA 1) s ρ σ [0] (Hopf.tensorRep ρ σ (E (RootDatum.rootLattice
        (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 n) (v ⊗ₜ[k] u)) =
      ∑ m ∈ range N, ∑ a ∈ range (n + 1),
        (((s ^ ((x + 2 * (m : ℤ)) * (y + 2 * (n : ℤ) - 2 * (m : ℤ))) : kˣ) : k) *
          (Sl2RMatrix.quasiCoeff ((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) (m
              - a) * (((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0))⁻¹ : kˣ) :
              k) ^ (a * (n - a)) *
            qBinomial ((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) m a * ((((s ^
                (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) ^ (y + 2 * ((n - a : ℕ) :
                ℤ)) : kˣ) : k) ^ a)) •
        (σ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 1
            ^ (m - a)) (σ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
            1).index) 0 (n - a)) u) ⊗ₜ[k] ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
            (CartanDatum.typeA 1).index) 0 m) v) := by
  rw [tensorRep_E_tmul, map_sum]
  rw [← sum_range_sum_range_eq_sum_add (n + 1) N
    (fun j t => ((((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0))⁻¹ : kˣ) : k) ^
        (j * (n - j)) *
      (((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) ^ (y + 2 * ((n - j : ℕ) :
          ℤ)) : kˣ) : k) ^ j *
        (Sl2RMatrix.quasiCoeff ((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) t *
          ((s ^ ((x + 2 * (j : ℤ) + 2 * (t : ℤ)) *
            (y + 2 * ((n - j : ℕ) : ℤ) - 2 * (t : ℤ))) : kˣ) : k) * qBinomial ((s ^
                (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) (t + j) t))) •
      (σ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 1 ^
          t) (σ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index)
          0 (n - j)) u) ⊗ₜ[k] ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
          (CartanDatum.typeA 1).index) 0 (t + j)) v))]
  · refine sum_congr rfl fun j _ => ?_
    rw [map_smul, K_root_pow_apply_of_mem_weightSpace
        (E_apply_mem_weightSpace_typeA_one s hu (n - j)) 0 j, TensorProduct.tmul_smul, map_smul,
      braiding_typeA_one_tmul_F_pow s hρ hσ hN (E_apply_mem_weightSpace_typeA_one s hv j)
        (E_apply_mem_weightSpace_typeA_one s hu (n - j)), smul_sum, smul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [← Module.End.mul_apply (ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
        (CartanDatum.typeA 1).index) 0 t)), ← map_mul, E_mul_E, map_smul, LinearMap.smul_apply,
      TensorProduct.tmul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  · intro j t h
    rw [hN _ h, LinearMap.zero_apply, TensorProduct.tmul_zero, smul_zero]
  · intro m a ha ham
    have han : a ≤ n := Nat.lt_succ_iff.1 (mem_range.1 ha)
    rw [Nat.sub_add_cancel ham, qBinomial_symm _ ham,
      val_zpow_congr s (show (x + 2 * (a : ℤ) + 2 * ((m - a : ℕ) : ℤ)) *
        (y + 2 * ((n - a : ℕ) : ℤ) - 2 * ((m - a : ℕ) : ℤ)) =
          (x + 2 * (m : ℤ)) * (y + 2 * (n : ℤ) - 2 * (m : ℤ)) by
        push_cast [Nat.cast_sub ham, Nat.cast_sub han]; ring)]
    congr 1
    ring
  · intro m a h
    rw [qBinomial_eq_zero_of_lt _ h, mul_zero, zero_mul, mul_zero, zero_smul]

/-- The divided power `E^(n)` after the braiding, on a tensor of weight vectors, as a sum over
the power `m` of `E` on the first vector. -/
theorem tensorRep_E_braiding_tmul [Module.Finite k V] [Module.Finite k W] (hρ : IsTypeOne ρ)
    (hσ : IsTypeOne σ) {N : ℕ} (hN : ∀ t, N ≤ t → ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1))
        k (s ^ (CartanDatum.typeA 1).index) 0 t) = 0) {x y : ℤ} {v : V} {u : W}
    (hv : v ∈ weightSpace ρ fun _ => x) (hu : u ∈ weightSpace σ fun _ => y) (n : ℕ) :
    Hopf.tensorRep σ ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
        1).index) 0 n) (braiding (CartanDatum.typeA 1) s ρ σ [0] (v ⊗ₜ[k] u)) =
      ∑ m ∈ range N, ∑ a ∈ range (n + 1),
        (((s ^ ((x + 2 * (m : ℤ)) * (y + 2 * (n : ℤ) - 2 * (m : ℤ))) : kˣ) : k) *
          (Sl2RMatrix.quasiCoeff ((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) (m
              - a) * (((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0))⁻¹ : kˣ) :
              k) ^ (a * (n - a)) *
            qBinomial ((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) m a * (((((s ^
                (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) ^ (y - 2 * ((m - a : ℕ) :
                ℤ)))⁻¹ : kˣ) : k) ^ a)) •
        (σ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 (n
            - a)) (σ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
            1).index) 0 1 ^ (m - a)) u) ⊗ₜ[k] ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k
            (s ^ (CartanDatum.typeA 1).index) 0 m) v) := by
  rw [braiding_typeA_one_tmul_F_pow s hρ hσ hN hv hu, map_sum]
  rw [← sum_range_sum_range_eq_sum_add (n + 1) N
    (fun a t => (Sl2RMatrix.quasiCoeff ((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d
        0) t *
        ((s ^ ((x + 2 * (t : ℤ)) * (y - 2 * (t : ℤ))) : kˣ) : k) *
      ((((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0))⁻¹ : kˣ) : k) ^ (a * (n -
          a)) * (qBinomial ((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) (a + t) a
          *
        ((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) ^ (x + 2 * ((a + t : ℕ) :
            ℤ)) : kˣ) : k) ^ (n - a)))) •
      (σ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 (n -
          a)) (σ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
          1).index) 0 1 ^ t) u) ⊗ₜ[k] ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
          (CartanDatum.typeA 1).index) 0 (a + t)) v)), sum_comm]
  · refine sum_congr rfl fun t _ => ?_
    rw [map_smul, tensorRep_E_tmul_reflect, smul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← Module.End.mul_apply (ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
        (CartanDatum.typeA 1).index) 0 a)), ← map_mul, E_mul_E, map_smul, LinearMap.smul_apply,
      map_smul, K_root_pow_apply_of_mem_weightSpace
        (E_apply_mem_weightSpace_typeA_one s hv (a + t)) 0 (n - a)]
    simp only [TensorProduct.tmul_smul, smul_smul]
  · intro a t h
    rw [hN _ (by omega), LinearMap.zero_apply, TensorProduct.tmul_zero, smul_zero]
  · intro m a ha ham
    have han : a ≤ n := Nat.lt_succ_iff.1 (mem_range.1 ha)
    have e : ((s ^ ((x + 2 * ((m - a : ℕ) : ℤ)) * (y - 2 * ((m - a : ℕ) : ℤ))) : kˣ) : k) *
        ((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) ^ (x + 2 * (m : ℤ)) : kˣ)
            : k) ^ (n - a) =
        ((s ^ ((x + 2 * (m : ℤ)) * (y + 2 * (n : ℤ) - 2 * (m : ℤ))) : kˣ) : k) *
          (((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) ^ (y - 2 * ((m - a : ℕ)
              : ℤ)))⁻¹ : kˣ) : k) ^ a := by
      rw [val_parameter_typeA_one_zpow_pow, val_parameter_typeA_one_zpow_inv_pow,
        val_zpow_mul_val_zpow s rfl, val_zpow_mul_val_zpow s rfl]
      exact val_zpow_congr s (by push_cast [Nat.cast_sub ham, Nat.cast_sub han]; ring)
    rw [Nat.add_sub_of_le ham]
    congr 1
    linear_combination (-(Sl2RMatrix.quasiCoeff ((s ^ (CartanDatum.typeA 1).index) ^
        (CartanDatum.typeA 1).d 0) (m - a) *
      (((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0))⁻¹ : kˣ) : k) ^ (a * (n -
          a)) * qBinomial ((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) m a)) * e
  · intro m a h
    rw [qBinomial_eq_zero_of_lt _ h, mul_zero, zero_mul, mul_zero, zero_smul]

/-- The braiding of the R-matrix of quantum `sl₂` commutes with the divided powers of `E`. -/
theorem braiding_typeA_one_comp_E [Module.Finite k V] [Module.Finite k W] (hρ : IsTypeOne ρ)
    (hσ : IsTypeOne σ) (n : ℕ) :
    braiding (CartanDatum.typeA 1) s ρ σ [0] ∘ₗ Hopf.tensorRep ρ σ (E (RootDatum.rootLattice
        (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 n) =
      Hopf.tensorRep σ ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
          1).index) 0 n) ∘ₗ braiding (CartanDatum.typeA 1) s ρ σ [0] := by
  obtain ⟨N, hN⟩ := hρ.exists_forall_E_F_eq_zero
  refine hρ.ext_tmul hσ fun x y v hv u hu => ?_
  obtain ⟨x, rfl⟩ : ∃ x' : ℤ, x = fun _ => x' :=
    ⟨x 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  obtain ⟨y, rfl⟩ : ∃ y' : ℤ, y = fun _ => y' :=
    ⟨y 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    braiding_tensorRep_E_tmul s hρ hσ (fun t ht => (hN t ht).1) hv hu n,
    tensorRep_E_braiding_tmul s hρ hσ (fun t ht => (hN t ht).1) hv hu n]
  refine sum_congr rfl fun m _ => ?_
  have key : ∀ (S : k) (c : ℕ → k) (X : ℕ → W) (z : V),
      ∑ a ∈ range (n + 1), (S * c a) • (X a ⊗ₜ[k] z) =
        S • ((∑ a ∈ range (n + 1), c a • X a) ⊗ₜ[k] z) := by
    intro S c X z
    rw [TensorProduct.sum_tmul, smul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_smul, TensorProduct.smul_tmul']
  rw [key, key, sum_smul_F_pow_E_apply s hu m n]

omit [Algebra ℚ k] in
/-- The relation between the quasi-R-matrix and the divided powers of `F`, on a vector of
weight `x`. -/
theorem sum_smul_E_pow_F_apply {x : ℤ} {v : V} (hv : v ∈ weightSpace ρ fun _ => x) (m n : ℕ) :
    ∑ a ∈ range (n + 1), (Sl2RMatrix.quasiCoeff ((s ^ (CartanDatum.typeA 1).index) ^
        (CartanDatum.typeA 1).d 0) (m - a) *
        (((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0))⁻¹ : kˣ) : k) ^ (a * (n -
            a)) * qBinomial ((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) m a *
        (((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) ^ (x - 2 * ((n - a : ℕ) :
            ℤ)))⁻¹ : kˣ) : k) ^ a) •
        ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 1 ^
            (m - a)) (ρ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
            1).index) 0 (n - a)) v) =
      ∑ a ∈ range (n + 1), (Sl2RMatrix.quasiCoeff ((s ^ (CartanDatum.typeA 1).index) ^
          (CartanDatum.typeA 1).d 0) (m - a) *
        (((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0))⁻¹ : kˣ) : k) ^ (a * (n -
            a)) * qBinomial ((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) m a *
        ((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) ^ (x + 2 * ((m - a : ℕ) :
            ℤ)) : kˣ) : k) ^ a) •
        ρ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 (n
            - a)) (ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
            1).index) 0 1 ^ (m - a)) v) := by
  have h := congrArg (fun X => ρ X v) (sum_quasiCoeff_smul_E_pow_mul_F
    (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 m n)
  simp only [map_sum, map_smul, map_mul, LinearMap.sum_apply, LinearMap.smul_apply,
    Module.End.mul_apply] at h
  refine (sum_congr rfl fun a _ => ?_).trans (h.trans (sum_congr rfl fun a _ => ?_))
  · rw [K_neg_root_pow_apply_of_mem_weightSpace
        (F_apply_mem_weightSpace_typeA_one s hv (n - a)) 0 a, map_smul, smul_smul]
  · rw [K_root_pow_apply_of_mem_weightSpace (E_one_pow_apply_mem_weightSpace s hv (m - a)) 0 a,
      map_smul, smul_smul]

/-- The coproduct of the divided power `F^(n)` on a tensor product, summed in the opposite
order: `∑ₐ q ^ (a (n - a)) F^(n - a) K ^ (-a) ⊗ F^(a)`. -/
theorem tensorRep_F_tmul_reflect (n : ℕ) (v : V) (u : W) :
    Hopf.tensorRep ρ σ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
        1).index) 0 n) (v ⊗ₜ[k] u) =
      ∑ a ∈ range (n + 1), ((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) : kˣ) :
          k) ^ (a * (n - a)) •
        (ρ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 (n
            - a)) (ρ (K (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
            1).index) (-((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) ^ a) v) ⊗ₜ[k] σ (F
            (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 a)
            u) := by
  rw [tensorRep_F_tmul, ← sum_range_reflect]
  refine sum_congr rfl fun a ha => ?_
  have han : a ≤ n := Nat.lt_succ_iff.1 (mem_range.1 ha)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self han, mul_comm]

/-- The braiding after the divided power `F^(n)`, on a tensor of weight vectors, as a sum over
the power `m` of `F` on the second vector. -/
theorem braiding_tensorRep_F_tmul [Module.Finite k V] [Module.Finite k W] (hρ : IsTypeOne ρ)
    (hσ : IsTypeOne σ) {N : ℕ} (hN : ∀ t, N ≤ t → ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1))
        k (s ^ (CartanDatum.typeA 1).index) 0 t) = 0)
    (hN' : ∀ t, N ≤ t → σ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
        1).index) 0 t) = 0) {x y : ℤ} {v : V} {u : W}
    (hv : v ∈ weightSpace ρ fun _ => x) (hu : u ∈ weightSpace σ fun _ => y) (n : ℕ) :
    braiding (CartanDatum.typeA 1) s ρ σ [0] (Hopf.tensorRep ρ σ (F (RootDatum.rootLattice
        (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 n) (v ⊗ₜ[k] u)) =
      ∑ m ∈ range N, ∑ a ∈ range (n + 1),
        (((s ^ ((x - 2 * (n : ℤ) + 2 * (m : ℤ)) * (y - 2 * (m : ℤ))) : kˣ) : k) *
          (Sl2RMatrix.quasiCoeff ((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) (m
              - a) * (((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0))⁻¹ : kˣ) :
              k) ^ (a * (n - a)) *
            qBinomial ((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) m a * (((((s ^
                (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) ^ (x - 2 * ((n - a : ℕ) :
                ℤ)))⁻¹ : kˣ) : k) ^ a)) •
        (σ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 m)
            u ⊗ₜ[k] ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
            1).index) 0 1 ^ (m - a)) (ρ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
            (CartanDatum.typeA 1).index) 0 (n - a)) v)) := by
  rw [tensorRep_F_tmul_reflect, map_sum]
  rw [← sum_range_sum_range_eq_sum_add (n + 1) N
    (fun a t => (((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) : kˣ) : k) ^ (a *
        (n - a)) *
      ((((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) ^ x)⁻¹ : kˣ) : k) ^ a *
        (Sl2RMatrix.quasiCoeff ((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) t *
          ((s ^ ((x - 2 * ((n - a : ℕ) : ℤ) + 2 * (t : ℤ)) *
            (y - 2 * (a : ℤ) - 2 * (t : ℤ))) : kˣ) : k) * qBinomial ((s ^ (CartanDatum.typeA
                1).index) ^ (CartanDatum.typeA 1).d 0) (t + a) t))) •
      (σ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 (t +
          a)) u ⊗ₜ[k] ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
          1).index) 0 1 ^ t) (ρ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
          (CartanDatum.typeA 1).index) 0 (n - a)) v)))]
  · refine sum_congr rfl fun a _ => ?_
    rw [map_smul, K_neg_root_pow_apply_of_mem_weightSpace hv 0 a, map_smul,
      ← TensorProduct.smul_tmul', map_smul,
      braiding_typeA_one_tmul_E_pow s hρ hσ hN (F_apply_mem_weightSpace_typeA_one s hv (n - a))
        (F_apply_mem_weightSpace_typeA_one s hu a), smul_sum, smul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [← Module.End.mul_apply (σ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
        (CartanDatum.typeA 1).index) 0 t)), ← map_mul, F_mul_F, map_smul, LinearMap.smul_apply,
      ← TensorProduct.smul_tmul', smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  · intro a t h
    rw [hN' _ h, LinearMap.zero_apply, TensorProduct.zero_tmul, smul_zero]
  · intro m a ha ham
    have han : a ≤ n := Nat.lt_succ_iff.1 (mem_range.1 ha)
    have e : (((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0))⁻¹ : kˣ) : k) ^ (a *
        (n - a)) *
        (((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) ^ (x - 2 * ((n - a : ℕ) :
            ℤ)))⁻¹ : kˣ) : k) ^ a =
        ((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) : kˣ) : k) ^ (a * (n - a))
            * (((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) ^ x)⁻¹ : kˣ) : k) ^
            a := by
      rw [val_parameter_typeA_one_inv_pow, val_parameter_typeA_one_zpow_inv_pow,
        val_parameter_typeA_one_pow, val_parameter_typeA_one_zpow_inv_pow,
        val_zpow_mul_val_zpow s rfl, val_zpow_mul_val_zpow s rfl]
      exact val_zpow_congr s (by push_cast [Nat.cast_sub han]; ring)
    rw [Nat.sub_add_cancel ham, qBinomial_symm _ ham,
      val_zpow_congr s (show (x - 2 * ((n - a : ℕ) : ℤ) + 2 * ((m - a : ℕ) : ℤ)) *
        (y - 2 * (a : ℤ) - 2 * ((m - a : ℕ) : ℤ)) =
          (x - 2 * (n : ℤ) + 2 * (m : ℤ)) * (y - 2 * (m : ℤ)) by
        push_cast [Nat.cast_sub ham, Nat.cast_sub han]; ring)]
    congr 1
    linear_combination (((s ^ ((x - 2 * (n : ℤ) + 2 * (m : ℤ)) * (y - 2 * (m : ℤ))) : kˣ) : k) *
      Sl2RMatrix.quasiCoeff ((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) (m - a)
          * qBinomial ((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) m a) * e
  · intro m a h
    rw [qBinomial_eq_zero_of_lt _ h, mul_zero, zero_mul, mul_zero, zero_smul]

/-- The divided power `F^(n)` after the braiding, on a tensor of weight vectors, as a sum over
the power `m` of `F` on the second vector. -/
theorem tensorRep_F_braiding_tmul [Module.Finite k V] [Module.Finite k W] (hρ : IsTypeOne ρ)
    (hσ : IsTypeOne σ) {N : ℕ} (hN : ∀ t, N ≤ t → ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1))
        k (s ^ (CartanDatum.typeA 1).index) 0 t) = 0)
    (hN' : ∀ t, N ≤ t → σ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
        1).index) 0 t) = 0) {x y : ℤ} {v : V} {u : W}
    (hv : v ∈ weightSpace ρ fun _ => x) (hu : u ∈ weightSpace σ fun _ => y) (n : ℕ) :
    Hopf.tensorRep σ ρ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
        1).index) 0 n) (braiding (CartanDatum.typeA 1) s ρ σ [0] (v ⊗ₜ[k] u)) =
      ∑ m ∈ range N, ∑ a ∈ range (n + 1),
        (((s ^ ((x - 2 * (n : ℤ) + 2 * (m : ℤ)) * (y - 2 * (m : ℤ))) : kˣ) : k) *
          (Sl2RMatrix.quasiCoeff ((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) (m
              - a) * (((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0))⁻¹ : kˣ) :
              k) ^ (a * (n - a)) *
            qBinomial ((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) m a * ((((s ^
                (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) ^ (x + 2 * ((m - a : ℕ) :
                ℤ)) : kˣ) : k) ^ a)) •
        (σ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 m)
            u ⊗ₜ[k] ρ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
            1).index) 0 (n - a)) (ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
            (CartanDatum.typeA 1).index) 0 1 ^ (m - a)) v)) := by
  rw [braiding_typeA_one_tmul_E_pow s hρ hσ hN hv hu, map_sum]
  rw [← sum_range_sum_range_eq_sum_add (n + 1) N
    (fun a t => (Sl2RMatrix.quasiCoeff ((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d
        0) t *
        ((s ^ ((x + 2 * (t : ℤ)) * (y - 2 * (t : ℤ))) : kˣ) : k) *
      (((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) : kˣ) : k) ^ (a * (n - a))
          * ((((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) ^ (y - 2 * (t :
          ℤ)))⁻¹ : kˣ) : k) ^ (n - a) *
        qBinomial ((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) (a + t) a))) •
      (σ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 (a +
          t)) u ⊗ₜ[k] ρ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
          1).index) 0 (n - a)) (ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
          (CartanDatum.typeA 1).index) 0 1 ^ t) v))), sum_comm]
  · refine sum_congr rfl fun t _ => ?_
    rw [map_smul, tensorRep_F_tmul, smul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [K_neg_root_pow_apply_of_mem_weightSpace (F_apply_mem_weightSpace_typeA_one s hu t) 0
        (n - a), map_smul, ← Module.End.mul_apply (σ (F (RootDatum.rootLattice (CartanDatum.typeA
            1)) k (s ^ (CartanDatum.typeA 1).index) 0 a)), ← map_mul, F_mul_F, map_smul,
      LinearMap.smul_apply]
    simp only [← TensorProduct.smul_tmul', smul_smul]
  · intro a t h
    rw [hN' _ (by omega), LinearMap.zero_apply, TensorProduct.zero_tmul, smul_zero]
  · intro m a ha ham
    have han : a ≤ n := Nat.lt_succ_iff.1 (mem_range.1 ha)
    have e : ((s ^ ((x - 2 * (n : ℤ) + 2 * (m : ℤ)) * (y - 2 * (m : ℤ))) : kˣ) : k) *
        ((((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0))⁻¹ : kˣ) : k) ^ (a * (n
            - a)) *
          ((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) ^ (x + 2 * ((m - a : ℕ)
              : ℤ)) : kˣ) : k) ^ a) =
        ((s ^ ((x + 2 * ((m - a : ℕ) : ℤ)) * (y - 2 * ((m - a : ℕ) : ℤ))) : kˣ) : k) *
          (((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) : kˣ) : k) ^ (a * (n -
              a)) *
            (((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) ^ (y - 2 * ((m - a :
                ℕ) : ℤ)))⁻¹ : kˣ) : k) ^ (n - a)) := by
      rw [val_parameter_typeA_one_inv_pow, val_parameter_typeA_one_zpow_pow,
        val_parameter_typeA_one_pow, val_parameter_typeA_one_zpow_inv_pow,
        val_zpow_mul_val_zpow s rfl, val_zpow_mul_val_zpow s rfl, val_zpow_mul_val_zpow s rfl,
        val_zpow_mul_val_zpow s rfl]
      exact val_zpow_congr s (by push_cast [Nat.cast_sub ham, Nat.cast_sub han]; ring)
    rw [Nat.add_sub_of_le ham]
    congr 1
    linear_combination (Sl2RMatrix.quasiCoeff ((s ^ (CartanDatum.typeA 1).index) ^
        (CartanDatum.typeA 1).d 0) (m - a) * qBinomial ((s ^ (CartanDatum.typeA 1).index) ^
        (CartanDatum.typeA 1).d 0) m a) * e
  · intro m a h
    rw [qBinomial_eq_zero_of_lt _ h, mul_zero, zero_mul, mul_zero, zero_smul]

/-- The braiding of the R-matrix of quantum `sl₂` commutes with the divided powers of `F`. -/
theorem braiding_typeA_one_comp_F [Module.Finite k V] [Module.Finite k W] (hρ : IsTypeOne ρ)
    (hσ : IsTypeOne σ) (n : ℕ) :
    braiding (CartanDatum.typeA 1) s ρ σ [0] ∘ₗ Hopf.tensorRep ρ σ (F (RootDatum.rootLattice
        (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 n) =
      Hopf.tensorRep σ ρ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
          1).index) 0 n) ∘ₗ braiding (CartanDatum.typeA 1) s ρ σ [0] := by
  obtain ⟨N₁, hN₁⟩ := hρ.exists_forall_E_F_eq_zero
  obtain ⟨N₂, hN₂⟩ := hσ.exists_forall_E_F_eq_zero
  have hN : ∀ t, max N₁ N₂ ≤ t → ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
      (CartanDatum.typeA 1).index) 0 t) = 0 := fun t ht =>
    (hN₁ t ((le_max_left _ _).trans ht)).1
  have hN' : ∀ t, max N₁ N₂ ≤ t → σ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
      (CartanDatum.typeA 1).index) 0 t) = 0 := fun t ht =>
    (hN₂ t ((le_max_right _ _).trans ht)).2
  refine hρ.ext_tmul hσ fun x y v hv u hu => ?_
  obtain ⟨x, rfl⟩ : ∃ x' : ℤ, x = fun _ => x' :=
    ⟨x 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  obtain ⟨y, rfl⟩ : ∃ y' : ℤ, y = fun _ => y' :=
    ⟨y 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    braiding_tensorRep_F_tmul s hρ hσ hN hN' hv hu n,
    tensorRep_F_braiding_tmul s hρ hσ hN hN' hv hu n]
  refine sum_congr rfl fun m _ => ?_
  have key : ∀ (S : k) (c : ℕ → k) (X : ℕ → V) (z : W),
      ∑ a ∈ range (n + 1), (S * c a) • (z ⊗ₜ[k] X a) =
        S • (z ⊗ₜ[k] (∑ a ∈ range (n + 1), c a • X a)) := by
    intro S c X z
    rw [TensorProduct.tmul_sum, smul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_smul, TensorProduct.tmul_smul]
  rw [key, key, sum_smul_E_pow_F_apply s hv m n]

/-- The braiding of the R-matrix of quantum `sl₂` commutes with `K_α`. -/
theorem braiding_typeA_one_comp_K [Module.Finite k V] [Module.Finite k W] (hρ : IsTypeOne ρ)
    (hσ : IsTypeOne σ) :
    braiding (CartanDatum.typeA 1) s ρ σ [0] ∘ₗ Hopf.tensorRep ρ σ (K (RootDatum.rootLattice
        (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) ((RootDatum.rootLattice
        (CartanDatum.typeA 1)).root 0)) =
      Hopf.tensorRep σ ρ (K (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
          1).index) ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) ∘ₗ braiding
          (CartanDatum.typeA 1) s ρ σ [0] := by
  obtain ⟨N, hN⟩ := hρ.exists_forall_E_F_eq_zero
  refine hρ.ext_tmul hσ fun x y v hv u hu => ?_
  obtain ⟨x, rfl⟩ : ∃ x' : ℤ, x = fun _ => x' :=
    ⟨x 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  obtain ⟨y, rfl⟩ : ∃ y' : ℤ, y = fun _ => y' :=
    ⟨y 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    Hopf.tensorRep_of_isGroupLikeElem ρ σ (isGroupLikeElem_K _ k _ _),
    Hopf.tensorRep_of_isGroupLikeElem σ ρ (isGroupLikeElem_K _ k _ _), TensorProduct.map_tmul,
    (hv 0).1, (hu 0).1, TensorProduct.smul_tmul_smul, map_smul,
    braiding_typeA_one_tmul s hρ hσ (fun t ht => (hN t ht).1) hv hu, map_sum, smul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [map_smul, TensorProduct.map_tmul, (F_apply_mem_weightSpace_typeA_one s hu t 0).1,
    (E_apply_mem_weightSpace_typeA_one s hv t 0).1, TensorProduct.smul_tmul_smul, smul_comm]
  congr 2
  rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
  exact val_zpow_congr _ (show x + y = y - 2 * (t : ℤ) + (x + 2 * (t : ℤ)) by ring)

/-- The braiding of the R-matrix of quantum `sl₂` commutes with `K_α⁻¹`. -/
theorem braiding_typeA_one_comp_K_neg [Module.Finite k V] [Module.Finite k W]
    (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) :
    braiding (CartanDatum.typeA 1) s ρ σ [0] ∘ₗ Hopf.tensorRep ρ σ (K (RootDatum.rootLattice
        (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) (-((RootDatum.rootLattice
        (CartanDatum.typeA 1)).root 0))) =
      Hopf.tensorRep σ ρ (K (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
          1).index) (-((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0))) ∘ₗ braiding
          (CartanDatum.typeA 1) s ρ σ [0] := by
  obtain ⟨N, hN⟩ := hρ.exists_forall_E_F_eq_zero
  refine hρ.ext_tmul hσ fun x y v hv u hu => ?_
  obtain ⟨x, rfl⟩ : ∃ x' : ℤ, x = fun _ => x' :=
    ⟨x 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  obtain ⟨y, rfl⟩ : ∃ y' : ℤ, y = fun _ => y' :=
    ⟨y 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    Hopf.tensorRep_of_isGroupLikeElem ρ σ (isGroupLikeElem_K _ k _ _),
    Hopf.tensorRep_of_isGroupLikeElem σ ρ (isGroupLikeElem_K _ k _ _), TensorProduct.map_tmul,
    K_neg_root_apply_of_mem_weightSpace hv 0, K_neg_root_apply_of_mem_weightSpace hu 0,
    TensorProduct.smul_tmul_smul, map_smul,
    braiding_typeA_one_tmul s hρ hσ (fun t ht => (hN t ht).1) hv hu, map_sum, smul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [map_smul, TensorProduct.map_tmul,
    K_neg_root_apply_of_mem_weightSpace (F_apply_mem_weightSpace_typeA_one s hu t) 0,
    K_neg_root_apply_of_mem_weightSpace (E_apply_mem_weightSpace_typeA_one s hv t) 0,
    TensorProduct.smul_tmul_smul, smul_comm]
  congr 2
  rw [← Units.val_mul, ← Units.val_mul, ← mul_inv, ← mul_inv, ← zpow_add, ← zpow_add,
    show y - 2 * (t : ℤ) + (x + 2 * (t : ℤ)) = x + y by ring]

/-- **The braiding of the R-matrix of quantum `sl₂` is a homomorphism of modules.**  For two
finite-dimensional modules `V`, `W` of type 1 of the restricted quantum group of type `A₁` at
`q = s ^ 2`, over a field of characteristic zero and at every unit `s`, the braiding
`V ⊗ W → W ⊗ V` of the R-matrix along the one-letter word commutes with the action of the
quantum group. -/
theorem isRepHom_braiding_typeA_one [Module.Finite k V] [Module.Finite k W] (hρ : IsTypeOne ρ)
    (hσ : IsTypeOne σ) :
    Hopf.IsRepHom (Hopf.tensorRep ρ σ) (Hopf.tensorRep σ ρ)
      (braiding (CartanDatum.typeA 1) s ρ σ [0]) := by
  refine Hopf.isRepHom_of_adjoin_eq_top (adjoin_generators_of_unique (CartanDatum.typeA 1) k
    (s ^ (CartanDatum.typeA 1).index)) ?_
  rintro a ((⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | h)
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact braiding_typeA_one_comp_E s hρ hσ n
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact braiding_typeA_one_comp_F s hρ hσ n
  · rcases h with rfl | rfl
    · exact braiding_typeA_one_comp_K s hρ hσ
    · exact braiding_typeA_one_comp_K_neg s hρ hσ

end QuantumGroup.RestrictedUq
