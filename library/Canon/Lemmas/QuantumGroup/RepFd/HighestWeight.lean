/-
Highest weight vectors generate the modules of finite dimension of a quantum group.
-/
import Canon.Lemmas.QuantumGroup.RepFd.LowestWeight

/-!
# Highest weight vectors generate

Let `V` be a module of finite dimension of the quantum group of a connected reductive group over
an algebraically closed field in which `2 ≠ 0`, at a parameter which is not a root of unity.
By complete reducibility the vectors killed by all `E_i` generate `V`
(`QuantumGroup.Uq.eq_top_of_forall_E_apply_eq_zero_mem`); this is the mirror, under the Chevalley
involution, of the statement for the vectors killed by all `F_i`.
-/

namespace QuantumGroup

namespace Uq

/-- **The highest weight vectors generate.**  Let `V` be a module of finite dimension of the
quantum group of a connected reductive group over an algebraically closed field in which
`2 ≠ 0`, at a parameter which is not a root of unity.  A subspace of `V` that is stable under
the quantum group and contains every vector killed by all `E_i` is the whole of `V`. -/
theorem eq_top_of_forall_E_apply_eq_zero_mem {I : Type*} [Fintype I] {Λ : Type*}
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}
    {k : Type*} [Field k] [IsAlgClosed k] {q : kˣ} {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (h2 : (2 : k) ≠ 0) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ρ : Uq k q G.latticeDatum →ₐ[k] Module.End k V) (N : Submodule k V)
    (hN : ∀ a, ∀ v ∈ N, ρ a v ∈ N)
    (hE : ∀ v, (∀ i, ρ (E k q G.latticeDatum i) v = 0) → v ∈ N) : N = ⊤ :=
  eq_top_of_forall_F_apply_eq_zero_mem h2 hq (ρ.comp (chevalleyHom k q G.latticeDatum)) N
    (fun _ v hv => hN _ v hv) fun v hv => hE v fun i => by
      have h := hv i
      rwa [AlgHom.comp_apply, chevalleyHom_F] at h

end Uq

end QuantumGroup
