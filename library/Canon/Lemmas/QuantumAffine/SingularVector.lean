import Canon.Lemmas.LinearAlgebra.MaximalWeightVector
import Canon.Lemmas.QuantumAffine.Node

/-!
# Singular vectors

When only the currents at one node act on a finite-dimensional space, some common eigenvector of
the Cartan modes is killed by all raising currents.
-/

open Module

namespace QuantumAffine

variable {K I V : Type*} [Field K] [AddCommGroup V] [Module K V]

namespace LoopAction

variable {C : I → I → ℤ} {d : I → ℕ} {q : Kˣ} (A : LoopAction C d q V)

/-- With currents at one node only, a nonzero finite-dimensional space has a singular common
eigenvector of the Cartan modes. -/
theorem exists_singular_eigenvector [IsAlgClosed K] [FiniteDimensional K V] [Nontrivial V] {i : I}
    (hdiag : C i i = 2) (hd : 0 < d i) (hq : ¬ IsOfFinOrder q) (hA : A.OnlyNode i) :
    ∃ (v : V) (p : CartanIndex I → K), v ≠ 0 ∧ (∀ j n, A.xPlus j n v = 0) ∧
      ∀ x, A.cartan x v = p x • v := by
  set k := A.cartan (.inl (i, 0)) with hk
  set t : Kˣ := q ^ ((d i : ℤ) * C i i) with ht
  have htf : ¬ IsOfFinOrder t := by
    rw [ht, hdiag, show (d i : ℤ) * 2 = ((d i * 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    exact fun h => hq (h.of_pow (by omega))
  have hne : ∀ c, k.HasEigenvalue c → c ≠ 0 := by
    rintro c hc rfl
    obtain ⟨u, hu⟩ := hc.exists_hasEigenvector
    refine hu.2 ?_
    rw [← Module.End.one_apply (R := K) u, ← A.cartan_zero_mul i, (A.cartan_comm _ _).eq,
      Module.End.mul_apply, hu.apply_eq_smul, zero_smul, map_zero]
  -- an eigenvalue of `k` that is not the lower end of a step
  obtain ⟨c, hc, hc'⟩ : ∃ c, k.HasEigenvalue c ∧ ¬ k.HasEigenvalue ((t : K) * c) := by
    by_contra hall
    push Not at hall
    obtain ⟨c, hc⟩ := End.exists_eigenvalue k
    have hpow : ∀ n : ℕ, k.HasEigenvalue ((t : K) ^ n * c) := fun n => by
      induction n with
      | zero => simpa using hc
      | succ n ih => rw [pow_succ', mul_assoc]; exact hall _ ih
    refine (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (t : K) ^ n * c) ?_
      (s := {c | k.HasEigenvalue c}) hpow) (End.finite_hasEigenvalue k)
    intro n n' h
    refine injective_pow_iff_not_isOfFinOrder.mpr htf (Units.ext ?_)
    simpa only [Units.val_pow_eq_pow_val] using mul_right_cancel₀ (hne c hc) h
  have hkill : ∀ u ∈ k.eigenspace c, ∀ j n, A.xPlus j n u = 0 := by
    intro u hu j n
    by_cases hj : j = i
    · subst hj
      by_contra h0
      refine hc' (End.hasEigenvalue_of_hasEigenvector (x := A.xPlus j n u) ⟨?_, h0⟩)
      rw [End.mem_eigenspace_iff, hk, ← Module.End.mul_apply, (A.raising_exchange j).zero j n,
        LinearMap.smul_apply, Module.End.mul_apply, ← hk, End.mem_eigenspace_iff.mp hu, map_smul,
        smul_smul]
    · rw [(hA j hj n).1, LinearMap.zero_apply]
  obtain ⟨v, hv, hv0, he⟩ := LinearMap.exists_mem_ne_zero_forall_apply_eq_smul A.cartan
    (k.eigenspace c) (End.hasEigenvalue_iff.mp hc)
    (fun a b u _ => LinearMap.congr_fun (A.cartan_comm a b).eq u) fun a u hu => by
      rw [End.mem_eigenspace_iff] at hu ⊢
      rw [hk, ← Module.End.mul_apply, (A.cartan_comm _ a).eq, Module.End.mul_apply, ← hk, hu,
        map_smul]
  choose p hp using he
  exact ⟨v, p, hv0, hkill v hv, hp⟩

end LoopAction

end QuantumAffine
