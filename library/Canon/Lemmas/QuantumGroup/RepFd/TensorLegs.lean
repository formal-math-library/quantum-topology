/-
The two actions of a quantum group on a tensor product of modules, the tensor product module and
the quasi-R-matrix as an operator.
-/
import Canon.Lemmas.QuantumGroup.RepFd.Legs
import Canon.Lemmas.QuantumGroup.RepFd.QuasiLegs
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The quasi-R-matrix of two modules of a quantum group

Let `ρ` on `V` and `σ` on `W` be modules of the quantum group `U = Uq k q R` of a root datum `R`
of a Cartan datum of finite type, at a parameter that is not a root of unity.  The quantum group
acts on `V ⊗ W` through the first factor (`Uq.legL`), through the second factor (`Uq.legR`) and
through the coproduct `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`
(`Uq.tensorRep`).  When `V` has finite dimension, the quasi-R-matrix of the two legs is an
invertible operator `Θ` on `V ⊗ W` (`Uq.quasiOp`), with `Δ(u) Θ = Θ Δ̄(u)` on the generators,
where `Δ̄` is `Δ` with the `K_i` inverted.

## Main definitions

* `Uq.legL ρ W`, `Uq.legR V σ`: the actions on the two factors of `V ⊗ W`.
* `Uq.tensorRep ρ σ`: the tensor product of two modules.
* `Uq.quasiOp ρ σ`: the operator `Θ` on `V ⊗ W`.

## Main results

* `Uq.isUnit_quasiOp`: `Θ` is invertible.
* `Uq.tensorRep_E_mul_quasiOp`, `Uq.tensorRep_F_mul_quasiOp`, `Uq.tensorRep_K_mul_quasiOp`: the
  relations `Δ(u) Θ = Θ Δ̄(u)` for the generators.
* `Uq.quasiOp_apply_tmul_of_forall_E_eq_zero`: `Θ` fixes `v ⊗ w` when every `E_i` kills `v`.
* `Uq.map_comp_quasiOp`: `Θ` is natural in both modules.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Words

section apply

variable {I : Type*} {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M]

/-- The reverse evaluation of an element of non-zero weight kills the vectors killed by the
family. -/
theorem evalRev_apply_eq_zero {a : I → Module.End k M} {u : M} (hu : ∀ i, a i u = 0)
    {ν : Multiset I} (hν : ν ≠ 0) {x : List I →₀ k} (hx : x ∈ wt k ν) : evalRev a x u = 0 := by
  have h := (wt_le_comap ((LinearMap.applyₗ u).comp (evalRev a)) ⊥ ν fun w hw => ?_) hx
  · exact (Submodule.mem_bot k).mp h
  · rw [Submodule.mem_bot, LinearMap.comp_apply, evalRev_single, one_smul,
      LinearMap.applyₗ_apply_apply]
    cases w with
    | nil => exact absurd hw.symm hν
    | cons j w =>
      rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, Module.End.mul_apply, hu, map_zero]

variable [DecidableEq I] [Finite I] {q : kˣ} {C : CartanDatum I}

/-- The parts of non-zero degree of the quasi-R-matrix of two families of operators kill the
vectors killed by the second family. -/
theorem quasiLevel_apply_eq_zero_of_right {a a' : I → Module.End k M} {u : M}
    (hu : ∀ i, a' i u = 0) {m : ℕ} (hm : m ≠ 0) : quasiLevel q C a a' m u = 0 := by
  unfold quasiLevel
  rw [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun ν hν => ?_
  have hν0 : ν ≠ 0 := fun h => hm (by rw [← mem_level.mp hν, h, Multiset.card_zero])
  unfold quasiR canonSum
  have hb := (exists_isDualPair q C (k := k) ν).choose_spec.choose_spec.choose_spec
  rw [LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_eq_zero, smul_zero]
  intro s _
  rw [Module.End.mul_apply, evalRev_apply_eq_zero hu hν0 (hb.mem' s), map_zero]

/-- The parts of non-zero degree of the quasi-R-matrix of two families of operators that commute
with each other kill the vectors killed by the first family. -/
theorem quasiLevel_apply_eq_zero_of_left {a a' : I → Module.End k M}
    (hcomm : ∀ i j, Commute (a i) (a' j)) {u : M} (hu : ∀ i, a i u = 0) {m : ℕ} (hm : m ≠ 0) :
    quasiLevel q C a a' m u = 0 := by
  unfold quasiLevel
  rw [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun ν hν => ?_
  have hν0 : ν ≠ 0 := fun h => hm (by rw [← mem_level.mp hν, h, Multiset.card_zero])
  unfold quasiR canonSum
  have hb := (exists_isDualPair q C (k := k) ν).choose_spec.choose_spec.choose_spec
  rw [LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_eq_zero, smul_zero]
  intro s _
  rw [Module.End.mul_apply]
  refine evalRev_apply_eq_zero (fun i => ?_) hν0 (hb.mem s)
  have hc := commute_evalRev (fun j => hcomm i j)
    ((exists_isDualPair q C (k := k) ν).choose_spec.choose_spec.choose s)
  have h := LinearMap.congr_fun hc.eq u
  rw [Module.End.mul_apply, Module.End.mul_apply, hu, map_zero] at h
  exact h

end apply

end Words

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} {R : LatticeDatum C Λ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

section legs

variable (ρ : Uq k q R →ₐ[k] Module.End k V) (σ : Uq k q R →ₐ[k] Module.End k W)

/-- The tensor product of two modules of a quantum group: the action on `V ⊗ W` through the
coproduct `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`,
`Δ K_μ = K_μ ⊗ K_μ`. -/
noncomputable def tensorRep : Uq k q R →ₐ[k] Module.End k (V ⊗[k] W) :=
  (Algebra.TensorProduct.lift (legL ρ W) (legR V σ) (commute_legL_legR ρ σ)).comp
    (comul k q R)

/-- `E_i` acts on a tensor product as `E_i ⊗ K_i + 1 ⊗ E_i`. -/
theorem tensorRep_E (i : I) :
    tensorRep ρ σ (E k q R i) =
      legL ρ W (E k q R i) * legR V σ (K k q R (R.root i)) + legR V σ (E k q R i) := by
  rw [tensorRep, AlgHom.comp_apply, comul_E, map_add, Algebra.TensorProduct.lift_tmul,
    Algebra.TensorProduct.lift_tmul, map_one, one_mul]

/-- `F_i` acts on a tensor product as `F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`. -/
theorem tensorRep_F (i : I) :
    tensorRep ρ σ (F k q R i) =
      legL ρ W (F k q R i) + legL ρ W (K k q R (-R.root i)) * legR V σ (F k q R i) := by
  rw [tensorRep, AlgHom.comp_apply, comul_F, map_add, Algebra.TensorProduct.lift_tmul,
    Algebra.TensorProduct.lift_tmul, map_one, mul_one]

/-- `K_μ` acts on a tensor product as `K_μ ⊗ K_μ`. -/
theorem tensorRep_K (μ : Λ) :
    tensorRep ρ σ (K k q R μ) = legL ρ W (K k q R μ) * legR V σ (K k q R μ) := by
  rw [tensorRep, AlgHom.comp_apply, comul_K, Algebra.TensorProduct.lift_tmul]

/-- A word in the `E_i` acts through the first leg by its action on the first factor. -/
theorem prod_map_legL (w : List I) :
    (w.map fun i => legL ρ W (E k q R i)).prod =
      Module.End.rTensorAlgHom k V W (w.map fun i => ρ (E k q R i)).prod := by
  rw [map_list_prod, List.map_map]
  rfl

end legs

section quasiOp

variable [Fintype I] [DecidableEq I]
  (ρ : Uq k q R →ₐ[k] Module.End k V) (σ : Uq k q R →ₐ[k] Module.End k W)

/-- The quasi-R-matrix `Θ` of two modules of a quantum group, as an operator on `V ⊗ W`: the sum
of the parts `Θ⁽ᵐ⁾` of the quasi-R-matrix of the two legs.  When `V` has finite dimension the
sum is finite. -/
noncomputable def quasiOp : Module.End k (V ⊗[k] W) :=
  legQuasiSum (legL ρ W) (legR V σ)

variable {ρ σ}

omit [DecidableEq I] in
/-- In a module of finite dimension the long words in the `E_i` act by zero, also through the
first leg of a tensor product. -/
theorem exists_forall_prod_map_legL_eq_zero [FiniteDimensional k V] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (ρ : Uq k q R →ₐ[k] Module.End k V) (W : Type*)
    [AddCommGroup W] [Module k W] :
    ∃ N : ℕ, ∀ w : List I, N ≤ w.length → (w.map fun i => legL ρ W (E k q R i)).prod = 0 := by
  obtain ⟨N, hN⟩ := Words.exists_length_bound hC hq (Words.isPreRep_map ρ isPreRep_generators)
  exact ⟨N, fun w hw => by rw [prod_map_legL, (hN w hw).1, map_zero]⟩

variable [FiniteDimensional k V]

/-- The quasi-R-matrix of two modules is invertible, when the first has finite dimension. -/
theorem isUnit_quasiOp (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    IsUnit (quasiOp ρ σ) := by
  obtain ⟨N, hN⟩ := exists_forall_prod_map_legL_eq_zero hC hq ρ W
  exact isUnit_legQuasiSum (commute_legL_legR ρ σ) hN

/-- **`Δ(E_i) Θ = Θ Δ̄(E_i)`** on a tensor product of two modules. -/
theorem tensorRep_E_mul_quasiOp (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (i : I) :
    tensorRep ρ σ (E k q R i) * quasiOp ρ σ =
      quasiOp ρ σ * (legR V σ (E k q R i) +
        legL ρ W (E k q R i) * legR V σ (K k q R (-R.root i))) := by
  obtain ⟨N, hN⟩ := exists_forall_prod_map_legL_eq_zero hC hq ρ W
  rw [tensorRep_E, add_comm]
  exact map_E_add_mul_legQuasiSum hC hq (commute_legL_legR ρ σ) hN i

/-- **`Δ(F_i) Θ = Θ Δ̄(F_i)`** on a tensor product of two modules. -/
theorem tensorRep_F_mul_quasiOp (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (i : I) :
    tensorRep ρ σ (F k q R i) * quasiOp ρ σ =
      quasiOp ρ σ * (legL ρ W (F k q R i) +
        legL ρ W (K k q R (R.root i)) * legR V σ (F k q R i)) := by
  obtain ⟨N, hN⟩ := exists_forall_prod_map_legL_eq_zero hC hq ρ W
  rw [tensorRep_F]
  exact map_F_add_mul_legQuasiSum hC hq (commute_legL_legR ρ σ) hN i

/-- **`Δ(K_μ) Θ = Θ Δ(K_μ)`** on a tensor product of two modules. -/
theorem tensorRep_K_mul_quasiOp (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (μ : Λ) :
    tensorRep ρ σ (K k q R μ) * quasiOp ρ σ = quasiOp ρ σ * tensorRep ρ σ (K k q R μ) := by
  obtain ⟨N, hN⟩ := exists_forall_prod_map_legL_eq_zero hC hq ρ W
  rw [tensorRep_K]
  exact map_K_mul_map_K_mul_legQuasiSum (commute_legL_legR ρ σ) hN μ

/-- The quasi-R-matrix of two modules fixes `v ⊗ w` when every `E_i` kills `v`. -/
theorem quasiOp_apply_tmul_of_forall_E_eq_zero (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {v : V} (hv : ∀ i, ρ (E k q R i) v = 0) (w : W) :
    quasiOp ρ σ (v ⊗ₜ[k] w) = v ⊗ₜ[k] w := by
  obtain ⟨N, hN⟩ := exists_forall_prod_map_legL_eq_zero hC hq ρ W
  have h0 : ∀ m, N + 1 ≤ m → legQuasi (legL ρ W) (legR V σ) m = 0 := fun m hm =>
    legQuasi_eq_zero (commute_legL_legR ρ σ) hN (by omega)
  rw [quasiOp, legQuasiSum, finsum_eq_sum_range h0, Finset.sum_range_succ', legQuasi_zero,
    LinearMap.add_apply, LinearMap.sum_apply, Module.End.one_apply, add_eq_right]
  refine Finset.sum_eq_zero fun m _ => ?_
  exact Words.quasiLevel_apply_eq_zero_of_left (fun i j => commute_legL_legR ρ σ _ _)
    (fun i => by rw [legL_apply_tmul, hv, TensorProduct.zero_tmul]) (Nat.succ_ne_zero m)

/-- The quasi-R-matrix of two modules fixes `v ⊗ w` when every `F_i` kills `w`. -/
theorem quasiOp_apply_tmul_of_forall_F_eq_zero (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (v : V) {w : W} (hw : ∀ i, σ (F k q R i) w = 0) :
    quasiOp ρ σ (v ⊗ₜ[k] w) = v ⊗ₜ[k] w := by
  obtain ⟨N, hN⟩ := exists_forall_prod_map_legL_eq_zero hC hq ρ W
  have h0 : ∀ m, N + 1 ≤ m → legQuasi (legL ρ W) (legR V σ) m = 0 := fun m hm =>
    legQuasi_eq_zero (commute_legL_legR ρ σ) hN (by omega)
  rw [quasiOp, legQuasiSum, finsum_eq_sum_range h0, Finset.sum_range_succ', legQuasi_zero,
    LinearMap.add_apply, LinearMap.sum_apply, Module.End.one_apply, add_eq_right]
  refine Finset.sum_eq_zero fun m _ => ?_
  exact Words.quasiLevel_apply_eq_zero_of_right
    (fun i => by rw [legR_apply_tmul, hw, TensorProduct.tmul_zero]) (Nat.succ_ne_zero m)

/-- **The quasi-R-matrix is natural**: linear maps `f : V → V'` and `g : W → W'` that commute
with the `E_i` and with the `F_i` intertwine the quasi-R-matrices of the two pairs of modules. -/
theorem map_comp_quasiOp {V' W' : Type*} [AddCommGroup V'] [Module k V'] [AddCommGroup W']
    [Module k W'] [FiniteDimensional k V'] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {ρ' : Uq k q R →ₐ[k] Module.End k V'}
    {σ' : Uq k q R →ₐ[k] Module.End k W'} (f : V →ₗ[k] V') (g : W →ₗ[k] W')
    (hf : ∀ i, f ∘ₗ ρ (E k q R i) = ρ' (E k q R i) ∘ₗ f)
    (hg : ∀ i, g ∘ₗ σ (F k q R i) = σ' (F k q R i) ∘ₗ g) :
    TensorProduct.map f g ∘ₗ quasiOp ρ σ = quasiOp ρ' σ' ∘ₗ TensorProduct.map f g := by
  obtain ⟨N, hN⟩ := exists_forall_prod_map_legL_eq_zero hC hq ρ W
  obtain ⟨N', hN'⟩ := exists_forall_prod_map_legL_eq_zero hC hq ρ' W'
  have h0 : ∀ m, N + N' ≤ m → legQuasi (legL ρ W) (legR V σ) m = 0 := fun m hm =>
    legQuasi_eq_zero (commute_legL_legR ρ σ) hN (by omega)
  have h0' : ∀ m, N + N' ≤ m → legQuasi (legL ρ' W') (legR V' σ') m = 0 := fun m hm =>
    legQuasi_eq_zero (commute_legL_legR ρ' σ') hN' (by omega)
  refine LinearMap.ext fun x => ?_
  rw [quasiOp, quasiOp, legQuasiSum, legQuasiSum, finsum_eq_sum_range h0,
    finsum_eq_sum_range h0', LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  refine LinearMap.congr_fun (Words.quasiLevel_comp_of_intertwine (TensorProduct.map f g)
    (fun i => TensorProduct.ext' fun v w => ?_) (fun i => TensorProduct.ext' fun v w => ?_) m) x
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, legL_apply_tmul, TensorProduct.map_tmul,
      TensorProduct.map_tmul, legL_apply_tmul]
    exact congrArg (· ⊗ₜ[k] g w) (LinearMap.congr_fun (hf i) v)
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, legR_apply_tmul, TensorProduct.map_tmul,
      TensorProduct.map_tmul, legR_apply_tmul]
    exact congrArg (f v ⊗ₜ[k] ·) (LinearMap.congr_fun (hg i) w)

end quasiOp

end Uq

end QuantumGroup
