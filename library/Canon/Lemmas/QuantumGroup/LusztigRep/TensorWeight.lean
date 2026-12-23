/-
The grading of a tensor product of weight-graded representations of Lusztig's integral form.
-/
import Canon.QuantumGroup.LusztigRep
import Canon.Lemmas.QuantumGroup.LusztigRep.TensorRep
import Canon.Lemmas.QuantumGroup.RestrictedCommutation
import Canon.Lemmas.LinearAlgebra.TensorGrading

/-!
# Weights of a tensor product of objects of `Rep_q(G)`

Let `V` and `W` be objects of `Rep_q(G)` (`QuantumGroup.LusztigRep`).  On the tensor product of
their modules, graded by `Submodule.tensorGrading`, the tensor product representation
`QuantumGroup.RestrictedUq.tensorRep` satisfies the laws of an object of `Rep_q(G)`:

* `QuantumGroup.LusztigRep.tensorRep_K_apply`: `K_μ` multiplies the tensors of degree `x` by
  `q ^ ⟨x, μ⟩`;
* `QuantumGroup.LusztigRep.tensorRep_kBinomial_apply`: `[K_i; c choose t]` multiplies them by the
  Gaussian binomial coefficient `[⟨x, α_i^∨⟩ + c choose t]`, by Vandermonde's identity;
* `QuantumGroup.LusztigRep.tensorRep_E_mem`, `QuantumGroup.LusztigRep.tensorRep_F_mem`: the
  divided powers shift the degree;
* `QuantumGroup.LusztigRep.finite_tensorRep_E`, `QuantumGroup.LusztigRep.finite_tensorRep_F`:
  only finitely many divided powers of `E_i`, and of `F_i`, do not kill a given tensor.
-/

universe u

open TensorProduct

namespace QuantumGroup

namespace RestrictedUq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {R : LatticeDatum C Λ}
  {B : Type*} [CommRing B] {ζ : Bˣ} {V : Type*} [AddCommGroup V] [Module B V]

/-- If `K_i` multiplies a vector `v` by `ζ_i ^ m` and every binomial element
`[K_i; 0 choose t]` multiplies it by the Gaussian binomial coefficient `[m choose t]`, then
`[K_i; c choose t]` multiplies it by `[m + c choose t]`. -/
theorem kBinomial_apply_of_zero (ρ : RestrictedUq R B ζ →ₐ[B] Module.End B V) (i : I) {v : V}
    (m : ℤ) (hK : ρ (K R B ζ (R.root i)) v = (((ζ ^ C.d i) ^ m : Bˣ) : B) • v)
    (h0 : ∀ t, ρ (kBinomial R B ζ i 0 t) v = qBinomialInt (ζ ^ C.d i) m t • v) (c : ℤ) (t : ℕ) :
    ρ (kBinomial R B ζ i c t) v = qBinomialInt (ζ ^ C.d i) (m + c) t • v := by
  have hKpow : ∀ j : ℕ, ρ (K R B ζ (R.root i) ^ j) v = (((ζ ^ C.d i) ^ m : Bˣ) : B) ^ j • v := by
    intro j
    induction j with
    | zero => rw [pow_zero, map_one, Module.End.one_apply, pow_zero, one_smul]
    | succ j ih =>
      rw [pow_succ, map_mul, Module.End.mul_apply, hK, map_smul, ih, smul_smul, pow_succ,
        mul_comm]
  rw [kBinomial_eq_sum, map_sum, LinearMap.sum_apply, qBinomialInt_add, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, LinearMap.smul_apply, map_mul, Module.End.mul_apply, h0, map_smul, hKpow,
    smul_smul, smul_smul]
  congr 1
  ring

/-- `F_i^(n) K_μ = (ζ ^ ⟨μ, α_i⟩) ^ n K_μ F_i^(n)`. -/
theorem F_mul_K (μ : Λ) (i : I) (n : ℕ) :
    F R B ζ i n * K R B ζ μ =
      ((ζ ^ R.pairing i μ : Bˣ) : B) ^ n • (K R B ζ μ * F R B ζ i n) := by
  rw [K_mul_F, smul_smul, ← mul_pow, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
    Units.val_one, one_pow, one_smul]

/-- `F_i^(n) K_μ^m = ((ζ ^ ⟨μ, α_i⟩) ^ n) ^ m K_μ^m F_i^(n)`. -/
theorem F_mul_K_pow (μ : Λ) (i : I) (n m : ℕ) :
    F R B ζ i n * K R B ζ μ ^ m =
      (((ζ ^ R.pairing i μ : Bˣ) : B) ^ n) ^ m • (K R B ζ μ ^ m * F R B ζ i n) := by
  induction m with
  | zero => rw [pow_zero, pow_zero, mul_one, one_mul, one_smul]
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, F_mul_K, mul_smul_comm, smul_smul,
      ← mul_assoc, ← pow_succ, ← pow_succ]

end RestrictedUq

namespace LusztigRep

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

section Object

variable (V : LusztigRep G k q)

/-- `K_μ ^ n` multiplies the vectors of degree `x` by `(q ^ ⟨x, μ⟩) ^ n`. -/
theorem K_pow_apply (μ : Λ →+ ℤ) (n : ℕ) {x : Λ} {v : V.V} (hv : v ∈ V.weight x) :
    V.ρ (RestrictedUq.K G.latticeDatum k q μ ^ n) v = ((q ^ μ x : kˣ) : k) ^ n • v := by
  induction n with
  | zero => rw [pow_zero, map_one, Module.End.one_apply, pow_zero, one_smul]
  | succ n ih =>
    rw [pow_succ, map_mul, Module.End.mul_apply, V.K_apply μ x v hv, map_smul, ih, smul_smul,
      pow_succ, mul_comm]

/-- `K_μ ^ n` preserves the degree. -/
theorem K_pow_mem (μ : Λ →+ ℤ) (n : ℕ) {x : Λ} {v : V.V} (hv : v ∈ V.weight x) :
    V.ρ (RestrictedUq.K G.latticeDatum k q μ ^ n) v ∈ V.weight x := by
  rw [V.K_pow_apply μ n hv]
  exact (V.weight x).smul_mem _ hv

/-- The scalar by which `K_i` multiplies the vectors of degree `x`: `q_i ^ ⟨x, α_i^∨⟩`. -/
theorem zpow_latticeDatum_root (i : I) (x : Λ) :
    q ^ (G.latticeDatum.root i) x = (q ^ G.cartan.d i) ^ G.coroot i x := by
  rw [G.latticeDatum_root, AddMonoidHom.smul_apply, smul_eq_mul, zpow_mul, zpow_natCast]

/-- The scalar by which `K_i⁻¹` multiplies the vectors of degree `x`: `q_i ^ (-⟨x, α_i^∨⟩)`. -/
theorem zpow_neg_latticeDatum_root (i : I) (x : Λ) :
    q ^ (-G.latticeDatum.root i) x = ((q ^ G.cartan.d i) ^ G.coroot i x)⁻¹ := by
  rw [AddMonoidHom.neg_apply, zpow_neg, zpow_latticeDatum_root]

end Object

section Tensor

variable (V W : LusztigRep G k q)

/-- On a tensor product `K_μ` multiplies the tensors of degree `x` by `q ^ ⟨x, μ⟩`. -/
theorem tensorRep_K_apply (μ : Λ →+ ℤ) {x : Λ} {t : V.V ⊗[k] W.V}
    (ht : t ∈ Submodule.tensorGrading V.weight W.weight x) :
    RestrictedUq.tensorRep G.isFiniteType V.ρ W.ρ (RestrictedUq.K G.latticeDatum k q μ) t =
      ((q ^ μ x : kˣ) : k) • t := by
  refine Submodule.tensorGrading_induction
    (p := fun t => RestrictedUq.tensorRep G.isFiniteType V.ρ W.ρ (RestrictedUq.K G.latticeDatum k q μ) t =
      ((q ^ μ x : kˣ) : k) • t) ?_ ?_ ?_ ?_ ht
  · rw [map_zero, smul_zero]
  · rintro a b rfl v hv w hw
    rw [RestrictedUq.tensorRep_K, TensorProduct.map_tmul, V.K_apply μ a v hv,
      W.K_apply μ b w hw, TensorProduct.smul_tmul_smul, map_add, zpow_add, Units.val_mul]
  · intro s t hs ht
    rw [map_add, hs, ht, smul_add]
  · intro c t ht
    rw [map_smul, ht, smul_comm]

/-- On a tensor product the binomial element `[K_i; c choose t]` multiplies the tensors of
degree `x` by the Gaussian binomial coefficient `[⟨x, α_i^∨⟩ + c choose t]` at `q ^ d i`. -/
theorem tensorRep_kBinomial_apply (i : I) (c : ℤ) (t : ℕ) {x : Λ} {u : V.V ⊗[k] W.V}
    (hu : u ∈ Submodule.tensorGrading V.weight W.weight x) :
    RestrictedUq.tensorRep G.isFiniteType V.ρ W.ρ (RestrictedUq.kBinomial G.latticeDatum k q i c t) u =
      qBinomialInt (q ^ G.cartan.d i) (G.coroot i x + c) t • u := by
  refine RestrictedUq.kBinomial_apply_of_zero _ i (G.coroot i x) ?_ (fun t => ?_) c t
  · rw [tensorRep_K_apply V W _ hu, zpow_latticeDatum_root]
  · refine Submodule.tensorGrading_induction
      (p := fun u => RestrictedUq.tensorRep G.isFiniteType V.ρ W.ρ
          (RestrictedUq.kBinomial G.latticeDatum k q i 0 t) u =
        qBinomialInt (q ^ G.cartan.d i) (G.coroot i x) t • u) ?_ ?_ ?_ ?_ hu
    · rw [map_zero, smul_zero]
    · rintro a b rfl v hv w hw
      rw [RestrictedUq.tensorRep_kBinomial_zero, LinearMap.sum_apply, map_add, qBinomialInt_add,
        Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 := V.kBinomial_apply i 0 (t - j) a v hv
      have h2 := W.kBinomial_apply i 0 j b w hw
      rw [add_zero] at h1 h2
      rw [TensorProduct.map_tmul, map_mul, Module.End.mul_apply, h1, map_smul,
        V.K_pow_apply _ j hv, map_mul, Module.End.mul_apply, h2, map_smul,
        W.K_pow_apply _ (t - j) hw, zpow_latticeDatum_root, zpow_neg_latticeDatum_root, smul_smul,
        smul_smul, TensorProduct.smul_tmul_smul]
      congr 1
      ring
    · intro s t hs ht
      rw [map_add, hs, ht, smul_add]
    · intro c t ht
      rw [map_smul, ht, smul_comm]

/-- On a tensor product `E_i^(r)` raises the degree by `r α_i`. -/
theorem tensorRep_E_mem (i : I) (r : ℕ) {x : Λ} {t : V.V ⊗[k] W.V}
    (ht : t ∈ Submodule.tensorGrading V.weight W.weight x) :
    RestrictedUq.tensorRep G.isFiniteType V.ρ W.ρ (RestrictedUq.E G.latticeDatum k q i r) t ∈
      Submodule.tensorGrading V.weight W.weight (x + r • G.root i) := by
  refine Submodule.tensorGrading_induction
    (p := fun t => RestrictedUq.tensorRep G.isFiniteType V.ρ W.ρ (RestrictedUq.E G.latticeDatum k q i r) t ∈
      Submodule.tensorGrading V.weight W.weight (x + r • G.root i)) ?_ ?_ ?_ ?_ ht
  · rw [map_zero]; exact zero_mem _
  · rintro a b rfl v hv w hw
    rw [RestrictedUq.tensorRep_E, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun s hs => ?_
    have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have e : a + b + r • G.root i = (a + s • G.root i) + (b + (r - s) • G.root i) := by
      rw [add_add_add_comm, ← add_nsmul, Nat.add_sub_cancel' hsr]
    rw [LinearMap.smul_apply, TensorProduct.map_tmul, map_mul, Module.End.mul_apply, e]
    exact Submodule.smul_mem _ _ (Submodule.tmul_mem_tensorGrading (V.E_mem i s a v hv)
      (W.K_pow_mem _ s (W.E_mem i (r - s) b w hw)))
  · intro s t hs ht
    rw [map_add]; exact add_mem hs ht
  · intro c t ht
    rw [map_smul]; exact Submodule.smul_mem _ c ht

/-- On a tensor product `F_i^(r)` lowers the degree by `r α_i`. -/
theorem tensorRep_F_mem (i : I) (r : ℕ) {x : Λ} {t : V.V ⊗[k] W.V}
    (ht : t ∈ Submodule.tensorGrading V.weight W.weight x) :
    RestrictedUq.tensorRep G.isFiniteType V.ρ W.ρ (RestrictedUq.F G.latticeDatum k q i r) t ∈
      Submodule.tensorGrading V.weight W.weight (x - r • G.root i) := by
  refine Submodule.tensorGrading_induction
    (p := fun t => RestrictedUq.tensorRep G.isFiniteType V.ρ W.ρ (RestrictedUq.F G.latticeDatum k q i r) t ∈
      Submodule.tensorGrading V.weight W.weight (x - r • G.root i)) ?_ ?_ ?_ ?_ ht
  · rw [map_zero]; exact zero_mem _
  · rintro a b rfl v hv w hw
    rw [RestrictedUq.tensorRep_F, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun s hs => ?_
    have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have e : a + b - r • G.root i = (a - s • G.root i) + (b - (r - s) • G.root i) := by
      rw [sub_add_sub_comm, ← add_nsmul, Nat.add_sub_cancel' hsr]
    rw [LinearMap.smul_apply, TensorProduct.map_tmul, map_mul, Module.End.mul_apply, e]
    exact Submodule.smul_mem _ _ (Submodule.tmul_mem_tensorGrading
      (V.F_mem i s a _ (V.K_pow_mem _ (r - s) hv)) (W.F_mem i (r - s) b w hw))
  · intro s t hs ht
    rw [map_add]; exact add_mem hs ht
  · intro c t ht
    rw [map_smul]; exact Submodule.smul_mem _ c ht

/-- Only finitely many divided powers of `E_i` do not kill a given tensor. -/
theorem finite_tensorRep_E (i : I) (t : V.V ⊗[k] W.V) :
    {r : ℕ | RestrictedUq.tensorRep G.isFiniteType V.ρ W.ρ (RestrictedUq.E G.latticeDatum k q i r) t ≠
      0}.Finite := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v w =>
    obtain ⟨N, hN⟩ := (V.finite_E i v).bddAbove
    obtain ⟨M, hM⟩ := (W.finite_E i w).bddAbove
    refine (Set.finite_Iic (N + M)).subset fun r hr => ?_
    by_contra hlt
    refine hr ?_
    rw [RestrictedUq.tensorRep_E, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [LinearMap.smul_apply, TensorProduct.map_tmul]
    by_cases hs : s ≤ N
    · have hw : W.ρ (RestrictedUq.E G.latticeDatum k q i (r - s)) w = 0 := by
        by_contra h
        have := hM h
        simp only [Set.mem_Iic, not_le] at hlt
        omega
      rw [map_mul, Module.End.mul_apply, hw, map_zero, tmul_zero, smul_zero]
    · have hv : V.ρ (RestrictedUq.E G.latticeDatum k q i s) v = 0 := by
        by_contra h
        exact hs (hN h)
      rw [hv, zero_tmul, smul_zero]
  | add s t hs ht =>
    refine (hs.union ht).subset fun r hr => ?_
    by_contra h
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_not, not_not] at h
    exact hr (by rw [map_add, h.1, h.2, add_zero])

/-- Only finitely many divided powers of `F_i` do not kill a given tensor. -/
theorem finite_tensorRep_F (i : I) (t : V.V ⊗[k] W.V) :
    {r : ℕ | RestrictedUq.tensorRep G.isFiniteType V.ρ W.ρ (RestrictedUq.F G.latticeDatum k q i r) t ≠
      0}.Finite := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v w =>
    obtain ⟨N, hN⟩ := (V.finite_F i v).bddAbove
    obtain ⟨M, hM⟩ := (W.finite_F i w).bddAbove
    refine (Set.finite_Iic (N + M)).subset fun r hr => ?_
    by_contra hlt
    refine hr ?_
    rw [RestrictedUq.tensorRep_F, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [LinearMap.smul_apply, TensorProduct.map_tmul]
    by_cases hs : s ≤ N
    · have hw : W.ρ (RestrictedUq.F G.latticeDatum k q i (r - s)) w = 0 := by
        by_contra h
        have := hM h
        simp only [Set.mem_Iic, not_le] at hlt
        omega
      rw [hw, tmul_zero, smul_zero]
    · have hv : V.ρ (RestrictedUq.F G.latticeDatum k q i s) v = 0 := by
        by_contra h
        exact hs (hN h)
      rw [RestrictedUq.F_mul_K_pow, map_smul, LinearMap.smul_apply, map_mul,
        Module.End.mul_apply, hv, map_zero, smul_zero, zero_tmul, smul_zero]
  | add s t hs ht =>
    refine (hs.union ht).subset fun r hr => ?_
    by_contra h
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_not, not_not] at h
    exact hr (by rw [map_add, h.1, h.2, add_zero])

end Tensor

end LusztigRep

end QuantumGroup
