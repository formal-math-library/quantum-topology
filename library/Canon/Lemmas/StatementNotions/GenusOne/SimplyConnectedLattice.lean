/-
The lattice of a covering group with simply connected derived group.
-/
import Canon.Lemmas.RootSystem.CartanDet
import Canon.Lemmas.StatementNotions.CommutingPairs.FundamentalWeights
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# A lattice on which the simple coroots take all values

For a reductive group with weight lattice `Λ` there is a larger lattice `M` on which the simple
coroots take all integral values: the weights of a covering group with simply connected derived
group. Here `M` is given by its multiple `N M ⊆ Λ`: the weights of `Λ` on which the simple coroots
are divisible by `N`. If the group and a root of unity of order `ℓ` satisfy the standing assumption,
`N` may be taken prime to `ℓ`.

## Main results

* `StatementNotions.GenusOne.exists_pos_forall_exists_coroot_eq`: the numbers `N`.
* `StatementNotions.GenusOne.exists_reductiveDatum_of_coroot_eq`: the lattice.
* `StatementNotions.GenusOne.exists_reductiveDatum_forall_exists_coroot_eq`: `N` prime to `ℓ`.
-/

open QuantumGroup ChainFactorization

namespace StatementNotions.GenusOne

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- Multiples of the fundamental weights lie in the weight lattice. -/
theorem exists_pos_forall_exists_coroot_eq (G : ReductiveDatum I Λ) :
    ∃ N : ℕ, 0 < N ∧ ∀ μ : I → ℤ, ∃ x, ∀ i, G.coroot i x = N * μ i := by
  classical
  set A := G.cartan.cartan
  refine ⟨A.det.natAbs, Int.natAbs_pos.2 G.isFiniteType.det_cartan_pos.ne', fun μ =>
    ⟨A.det.sign • ∑ j, A.adjugate.mulVec μ j • G.root j, fun i => ?_⟩⟩
  have h := congrFun (show A.mulVec (A.adjugate.mulVec μ) = A.det • μ by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]) i
  rw [map_zsmul, map_sum, ← Int.sign_mul_self_eq_natAbs, smul_eq_mul, mul_assoc]
  congr 1
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
  rw [map_zsmul, G.coroot_root, smul_eq_mul, mul_comm]

/-- **The lattice of a covering group with simply connected derived group**, multiplied by a number
`N` such that the multiples by `N` of the fundamental weights lie in the weight lattice. -/
theorem exists_reductiveDatum_of_coroot_eq {N : ℕ} (hN : 0 < N)
    (h : ∀ μ : I → ℤ, ∃ x, ∀ i, G.coroot i x = N * μ i) :
    ∃ (M : Submodule ℤ Λ) (G' : ReductiveDatum I M), (∀ x : Λ, N • x ∈ M) ∧
      G'.cartan = G.cartan ∧ (∀ i, (G'.root i : Λ) = N • G.root i) ∧
      (∀ i x, N * G'.coroot i x = G.coroot i x) ∧
      ∀ μ : I → ℤ, ∃ x, ∀ i, G'.coroot i x = μ i := by
  let M : Submodule ℤ Λ :=
    { carrier := {x | ∀ i, (N : ℤ) ∣ G.coroot i x}
      zero_mem' := fun i => by simp
      add_mem' := fun hx hy i => by rw [map_add]; exact dvd_add (hx i) (hy i)
      smul_mem' := fun c x hx i => by rw [map_zsmul, smul_eq_mul]; exact (hx i).mul_left c }
  have hM (x : Λ) : N • x ∈ M := fun i => ⟨G.coroot i x, by rw [map_nsmul, nsmul_eq_mul]⟩
  have hN' : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hdiv (i) (x : M) : N * (G.coroot i x / N) = G.coroot i x := Int.mul_ediv_cancel' (x.2 i)
  let G' : ReductiveDatum I M :=
    { cartan := G.cartan
      isFiniteType := G.isFiniteType
      isNormalized := G.isNormalized
      root := fun i => ⟨N • G.root i, hM _⟩
      coroot := fun i => AddMonoidHom.mk' (fun x => G.coroot i x / N) fun x y =>
        mul_left_cancel₀ hN' (by rw [mul_add, hdiv, hdiv, hdiv]; exact map_add _ _ _)
      coroot_root := fun i j => mul_left_cancel₀ hN' <| (hdiv i _).trans <| by
        rw [map_nsmul, G.coroot_root, nsmul_eq_mul] }
  refine ⟨M, G', hM, rfl, fun i => rfl, hdiv, fun μ => ?_⟩
  obtain ⟨x, hx⟩ := h μ
  exact ⟨⟨x, fun i => ⟨_, hx i⟩⟩, fun i => mul_left_cancel₀ hN' ((hdiv i _).trans (hx i))⟩

/-- If the group and a root of unity satisfy the standing assumption, the number `N` may be taken
prime to the order of the root of unity. -/
theorem exists_reductiveDatum_forall_exists_coroot_eq (hGq : SatisfiesRootOfUnityAssumption G q) :
    ∃ (N : ℕ) (M : Submodule ℤ Λ) (G' : ReductiveDatum I M), 0 < N ∧ N.Coprime (orderOf q) ∧
      (∀ x : Λ, N • x ∈ M) ∧ G'.cartan = G.cartan ∧ (∀ i, (G'.root i : Λ) = N • G.root i) ∧
      (∀ i x, N * G'.coroot i x = G.coroot i x) ∧
      ∀ μ : I → ℤ, ∃ x, ∀ i, G'.coroot i x = μ i := by
  obtain ⟨N, hN, hNq, h⟩ := CommutingPairs.exists_coroot_eq_mul hGq
  obtain ⟨M, G', h⟩ := exists_reductiveDatum_of_coroot_eq hN h
  exact ⟨N, M, G', hN, hNq, h⟩

end StatementNotions.GenusOne
