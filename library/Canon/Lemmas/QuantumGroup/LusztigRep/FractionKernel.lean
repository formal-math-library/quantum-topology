/-
Highest and lowest weight vectors of the generic fibre of an object of `Rep_q(G)`.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.BraidMap
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Highest and lowest weight vectors of the generic fibre

Let `V` be an object of `Rep_q(G)` over a commutative ring `k` and `L` a field that is flat over
`k` in which `q` is not a root of unity.  The vectors of the generic fibre `L ⊗ V` killed by all
`E_i` (or by all `F_i`) are the `L`-linear combinations of the vectors `1 ⊗ v` with `v` killed
by all `E_i^(1)` (or all `F_i^(1)`): kernels commute with flat extensions of scalars.

## Main results

* `LinearMap.ker_baseChange_eq_of_flat`, `LinearMap.mem_baseChange_ker_pi`: the kernel of a flat
  extension of scalars, for one map and for a finite family of maps.
* `QuantumGroup.LusztigRep.proj_comp_rho_E`, `QuantumGroup.LusztigRep.proj_comp_rho_F`: the
  divided powers shift the projections on the graded pieces.
* `QuantumGroup.LusztigRep.rho_E_apply_eq_zero_of_one`,
  `QuantumGroup.LusztigRep.rho_F_apply_eq_zero_of_one`: over a ring contained in such a field, a
  vector of a flat object that is killed by `E_i^(1)` is killed by all `E_i^(n)`, `n ≠ 0`.
* `QuantumGroup.LusztigRep.mem_baseChange_ker_of_forall_fractionRep_E`,
  `QuantumGroup.LusztigRep.mem_baseChange_ker_of_forall_fractionRep_F`: the vectors of the
  generic fibre killed by all `E_i` (all `F_i`).
-/

open scoped TensorProduct

namespace LinearMap

variable {k : Type*} [CommRing k] (L : Type*) [CommRing L] [Algebra k L] [Module.Flat k L]
  {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- **Kernels commute with flat extensions of scalars**: for an algebra `L` that is flat over
`k`, the kernel of the extension of scalars of a linear map is the extension of scalars of its
kernel. -/
theorem ker_baseChange_eq_of_flat (f : M →ₗ[k] N) :
    LinearMap.ker (f.baseChange L) = (LinearMap.ker f).baseChange L :=
  Module.Flat.ker_lTensor_eq L L f

/-- For an algebra `L` that is flat over `k`, a vector of `L ⊗ M` that is killed by the
extensions of scalars of finitely many linear maps lies in the extension of scalars of their
common kernel. -/
theorem mem_baseChange_ker_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → M →ₗ[k] N)
    {t : L ⊗[k] M} (h : ∀ i, (f i).baseChange L t = 0) :
    t ∈ (LinearMap.ker (LinearMap.pi f)).baseChange L := by
  rw [← ker_baseChange_eq_of_flat, LinearMap.mem_ker]
  have key : ∀ (s : L ⊗[k] M) (i : ι), TensorProduct.piRight k L L (fun _ : ι => N)
      ((LinearMap.pi f).baseChange L s) i = (f i).baseChange L s := by
    intro s i
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a m =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, TensorProduct.piRight_apply,
        TensorProduct.piRightHom_tmul]
      rfl
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  refine (TensorProduct.piRight k L L (fun _ : ι => N)).injective ?_
  rw [map_zero]
  funext i
  rw [key, h, Pi.zero_apply]

end LinearMap

namespace QuantumGroup

namespace LusztigRep

universe u

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  (V : LusztigRep G k q)

/-- The divided power `E_i^(r)` carries the projection on the piece of degree `x` to the
projection on the piece of degree `x + r α_i`. -/
theorem proj_comp_rho_E (i : I) (r : ℕ) (x : Λ) :
    V.proj (x + r • G.root i) ∘ₗ V.ρ (RestrictedUq.E G.latticeDatum k q i r) =
      V.ρ (RestrictedUq.E G.latticeDatum k q i r) ∘ₗ V.proj x := by
  refine V.linearMap_ext fun y v hv => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  by_cases hy : y = x
  · subst hy
    rw [V.proj_of_mem hv, V.proj_of_mem (V.E_mem i r y v hv)]
  · rw [V.proj_of_mem_of_ne hv hy, map_zero,
      V.proj_of_mem_of_ne (V.E_mem i r y v hv) fun h => hy (add_right_cancel h)]

/-- The divided power `F_i^(r)` carries the projection on the piece of degree `x` to the
projection on the piece of degree `x - r α_i`. -/
theorem proj_comp_rho_F (i : I) (r : ℕ) (x : Λ) :
    V.proj (x - r • G.root i) ∘ₗ V.ρ (RestrictedUq.F G.latticeDatum k q i r) =
      V.ρ (RestrictedUq.F G.latticeDatum k q i r) ∘ₗ V.proj x := by
  refine V.linearMap_ext fun y v hv => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  by_cases hy : y = x
  · subst hy
    rw [V.proj_of_mem hv, V.proj_of_mem (V.F_mem i r y v hv)]
  · rw [V.proj_of_mem_of_ne hv hy, map_zero,
      V.proj_of_mem_of_ne (V.F_mem i r y v hv) fun h => hy (sub_left_injective h)]

variable {L : Type*} [Field L] [Algebra k L] {qL : Lˣ} (hqL : (qL : L) = algebraMap k L q)
  (hq : ∀ n : ℕ, n ≠ 0 → qL ^ n ≠ 1)

include hqL hq in
/-- Over a ring contained in a field in which `q` is not a root of unity, a vector of a flat
object of `Rep_q(G)` that is killed by `E_i^(1)` is killed by all the divided powers `E_i^(n)`,
`n ≠ 0`. -/
theorem rho_E_apply_eq_zero_of_one [FaithfulSMul k L] [Module.Flat k V.V] {i : I} {v : V.V}
    (hv : V.ρ (RestrictedUq.E G.latticeDatum k q i 1) v = 0) {n : ℕ} (hn : n ≠ 0) :
    V.ρ (RestrictedUq.E G.latticeDatum k q i n) v = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h1 := congrArg (fun T : Module.End L (L ⊗[k] V.V) => T ((1 : L) ⊗ₜ[k] v))
    (RestrictedUq.fractionRep_E_pow G.latticeDatum q hqL
      (fun i => val_pow_sub_inv_ne_zero hq (G.cartan.d_pos i)) V.ρ i (m + 1))
  simp only [pow_succ, Module.End.mul_apply, RestrictedUq.fractionRep_E,
    LinearMap.baseChange_tmul, hv, TensorProduct.tmul_zero, map_zero, LinearMap.smul_apply]
    at h1
  have h2 := (smul_eq_zero.1 h1.symm).resolve_left (qFactorial_pow_d_ne_zero (G := G) hq i _)
  refine Module.Flat.tensorProduct_mk_injective k V.V L ?_
  rw [map_zero]
  exact h2

include hqL hq in
/-- Over a ring contained in a field in which `q` is not a root of unity, a vector of a flat
object of `Rep_q(G)` that is killed by `F_i^(1)` is killed by all the divided powers `F_i^(n)`,
`n ≠ 0`. -/
theorem rho_F_apply_eq_zero_of_one [FaithfulSMul k L] [Module.Flat k V.V] {i : I} {v : V.V}
    (hv : V.ρ (RestrictedUq.F G.latticeDatum k q i 1) v = 0) {n : ℕ} (hn : n ≠ 0) :
    V.ρ (RestrictedUq.F G.latticeDatum k q i n) v = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h1 := congrArg (fun T : Module.End L (L ⊗[k] V.V) => T ((1 : L) ⊗ₜ[k] v))
    (RestrictedUq.fractionRep_F_pow G.latticeDatum q hqL
      (fun i => val_pow_sub_inv_ne_zero hq (G.cartan.d_pos i)) V.ρ i (m + 1))
  simp only [pow_succ, Module.End.mul_apply, RestrictedUq.fractionRep_F,
    LinearMap.baseChange_tmul, hv, TensorProduct.tmul_zero, map_zero, LinearMap.smul_apply]
    at h1
  have h2 := (smul_eq_zero.1 h1.symm).resolve_left (qFactorial_pow_d_ne_zero (G := G) hq i _)
  refine Module.Flat.tensorProduct_mk_injective k V.V L ?_
  rw [map_zero]
  exact h2

variable [Module.Flat k L]

/-- **Highest weight vectors of the generic fibre**: for a field `L` that is flat over `k`, a
vector of the generic fibre `L ⊗ V` that is killed by all `E_i` is an `L`-linear combination of
vectors `1 ⊗ v` with `v` killed by all `E_i^(1)`. -/
theorem mem_baseChange_ker_of_forall_fractionRep_E [DecidableEq I] {t : L ⊗[k] V.V}
    (ht : ∀ i, V.fractionRep hqL hq (Uq.E L qL G.latticeDatum i) t = 0) :
    t ∈ (LinearMap.ker (LinearMap.pi fun i =>
      V.ρ (RestrictedUq.E G.latticeDatum k q i 1))).baseChange L :=
  LinearMap.mem_baseChange_ker_pi L _ fun i => by
    rw [← RestrictedUq.fractionRep_E]
    exact ht i

/-- **Lowest weight vectors of the generic fibre**: for a field `L` that is flat over `k`, a
vector of the generic fibre `L ⊗ V` that is killed by all `F_i` is an `L`-linear combination of
vectors `1 ⊗ v` with `v` killed by all `F_i^(1)`. -/
theorem mem_baseChange_ker_of_forall_fractionRep_F [DecidableEq I] {t : L ⊗[k] V.V}
    (ht : ∀ i, V.fractionRep hqL hq (Uq.F L qL G.latticeDatum i) t = 0) :
    t ∈ (LinearMap.ker (LinearMap.pi fun i =>
      V.ρ (RestrictedUq.F G.latticeDatum k q i 1))).baseChange L :=
  LinearMap.mem_baseChange_ker_pi L _ fun i => by
    rw [← RestrictedUq.fractionRep_F]
    exact ht i

end LusztigRep

end QuantumGroup
