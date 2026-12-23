/-
A weight is in the root lattice when its multiple by the order of the root of unity is.
-/
import Canon.ChainFactorization.RootOfUnityAssumption
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Int.Basic

/-!
# The root lattice at a root of unity

Under the standing assumption on a reductive group and a root of unity of order `ℓ` the quotient of
the weights by the root lattice has no `ℓ`-torsion: it is free for a general linear group, and its
order is the Cartan determinant for a simple one.

* `StatementNotions.AzumayaFibre.mem_span_root_of_nsmul_mem`.
-/

open QuantumGroup ChainFactorization Submodule

namespace StatementNotions.AzumayaFibre

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {ℓ : ℕ} {P : Submodule ℤ Λ} {S : Set I} {x : Λ}

/-- The case of a general linear group. -/
private theorem mem_of_isGLFactor (h : IsGLFactor G P S) (hℓ : ℓ ≠ 0) (hx : x ∈ P)
    (h' : ℓ • x ∈ span ℤ (G.root '' S)) : x ∈ span ℤ (G.root '' S) := by
  obtain ⟨n, ε, e, he⟩ := h
  let σ : P →ₗ[ℤ] ℤ := ε.constr ℤ fun _ => (1 : ℤ)
  have hσ : σ ⟨x, hx⟩ = 0 := by
    have hle : span ℤ (G.root '' S) ≤ (LinearMap.ker σ).map P.subtype := by
      rw [span_le]
      rintro _ ⟨i, hi, rfl⟩
      obtain ⟨p, hp⟩ := e.surjective ⟨i, hi⟩
      refine ⟨ε ⟨p, by omega⟩ - ε ⟨p + 1, by omega⟩, ?_, ?_⟩
      · simp [σ]
      · rw [show i = (e p : I) from (congrArg Subtype.val hp).symm]
        exact (he p).1.symm
    obtain ⟨z, hz, hzx⟩ := hle h'
    rw [show z = ℓ • (⟨x, hx⟩ : P) from Subtype.ext hzx, SetLike.mem_coe, LinearMap.mem_ker,
      map_nsmul, nsmul_eq_mul] at hz
    exact (mul_eq_zero.1 hz).resolve_left (Nat.cast_ne_zero.2 hℓ)
  have hsum : x = ∑ a, ε.repr ⟨x, hx⟩ a • (ε a : Λ) :=
    (congrArg Subtype.val (ε.sum_repr ⟨x, hx⟩)).symm.trans (Submodule.coe_sum _ _ _)
  rcases n with _ | n
  · rw [hsum]
    simp
  have hε (a : Fin (n + 1)) : (ε a : Λ) - ε 0 ∈ span ℤ (G.root '' S) := by
    obtain ⟨a, ha⟩ := a
    induction a with
    | zero => exact (sub_self (ε 0 : Λ)).symm ▸ zero_mem _
    | succ a ih =>
      have h1 := (he ⟨a, by omega⟩).1
      have h2 : G.root (e ⟨a, by omega⟩) ∈ span ℤ (G.root '' S) :=
        subset_span ⟨_, (e ⟨a, by omega⟩).2, rfl⟩
      have h3 := sub_mem (ih (by omega)) h2
      rw [h1] at h3
      simpa using h3
  have hσ' : ∑ a, ε.repr ⟨x, hx⟩ a = 0 := by
    rw [← hσ]
    simp [σ, Module.Basis.constr_apply_fintype]
  have h2 : x = ∑ a, ε.repr ⟨x, hx⟩ a • ((ε a : Λ) - ε 0) := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← hsum, ← Finset.sum_smul, hσ', zero_smul, sub_zero]
  rw [h2]
  exact sum_mem fun a _ => Submodule.smul_mem _ _ (hε a)

/-- The case of a simple group. -/
private theorem mem_of_isSimpleFactor (h : IsSimpleFactor G ℓ P S) (hℓ : ℓ ≠ 0)
    (h' : ℓ • x ∈ span ℤ (G.root '' S)) : x ∈ span ℤ (G.root '' S) := by
  classical
  obtain ⟨T, rfl⟩ : ∃ T : Finset I, ↑T = S := ⟨S.toFinset, Set.coe_toFinset S⟩
  let A : Matrix T T ℤ := G.cartan.cartan.submatrix (↑) (↑)
  have hN : IsCoprime (ℓ : ℤ) A.det :=
    Int.isCoprime_iff_gcd_eq_one.2 ((Int.gcd_eq_natAbs ..).trans (h.2.2.2 T rfl))
  rw [Set.image_eq_range, mem_span_range_iff_exists_fun] at h' ⊢
  obtain ⟨n, hn⟩ := h'
  have h1 : A.mulVec n = (ℓ : ℤ) • fun i : T => G.coroot i x := funext fun i => by
    have h2 := congrArg (G.coroot i) hn
    rw [map_sum, map_nsmul] at h2
    simp only [map_zsmul, G.coroot_root, smul_eq_mul, nsmul_eq_mul] at h2
    rw [Pi.smul_apply, smul_eq_mul, ← h2]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h2 (j : T) : (ℓ : ℤ) ∣ n j := by
    refine hN.dvd_of_dvd_mul_left ⟨A.adjugate.mulVec (fun i : T => G.coroot i x) j, ?_⟩
    have h3 := congrFun (congrArg A.adjugate.mulVec h1) j
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul] at h3
    exact h3
  choose k hk using h2
  refine ⟨k, smul_right_injective Λ (Nat.cast_ne_zero.2 hℓ : (ℓ : ℤ) ≠ 0) ?_⟩
  change (ℓ : ℤ) • _ = (ℓ : ℤ) • x
  rw [natCast_zsmul x, ← hn, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [hk j, smul_smul]

/-- **The weights modulo the root lattice have no `ℓ`-torsion.** -/
theorem mem_span_root_of_nsmul_mem (h : IsAllowedProduct G ℓ) (hℓ : ℓ ≠ 0)
    (hx : ℓ • x ∈ span ℤ (Set.range G.root)) : x ∈ span ℤ (Set.range G.root) := by
  classical
  obtain ⟨m, c, P, hP, hr, -, hf⟩ := h
  let _ := hP.chooseDecomposition
  have hpart (t : Fin m) : (DirectSum.decompose P x t : Λ) ∈ span ℤ (G.root '' {i | c i = t}) := by
    have h1 : ℓ • (DirectSum.decompose P x t : Λ) ∈ span ℤ (G.root '' {i | c i = t}) := by
      let π : Λ →ₗ[ℤ] Λ := (P t).subtype ∘ₗ DirectSum.component ℤ (Fin m) (fun t => P t) t ∘ₗ
        (DirectSum.decomposeLinearEquiv P).toLinearMap
      have hle : span ℤ (Set.range G.root) ≤ (span ℤ (G.root '' {i | c i = t})).comap π := by
        rw [span_le]
        rintro _ ⟨i, rfl⟩
        change (DirectSum.decompose P (G.root i) t : Λ) ∈ span ℤ (G.root '' {i | c i = t})
        by_cases hi : c i = t
        · subst hi
          rw [DirectSum.decompose_of_mem_same P (hr i)]
          exact subset_span ⟨i, rfl, rfl⟩
        · rw [DirectSum.decompose_of_mem_ne P (hr i) hi]
          exact zero_mem _
      exact (map_nsmul π ℓ x) ▸ (hle hx : π (ℓ • x) ∈ span ℤ (G.root '' {i | c i = t}))
    exact (hf t).elim (fun h => mem_of_isGLFactor h hℓ (Submodule.coe_mem _) h1)
      fun h => mem_of_isSimpleFactor h hℓ h1
  rw [← DirectSum.sum_support_decompose P x]
  exact sum_mem fun t _ => span_mono (Set.image_subset_range _ _) (hpart t)

end StatementNotions.AzumayaFibre
