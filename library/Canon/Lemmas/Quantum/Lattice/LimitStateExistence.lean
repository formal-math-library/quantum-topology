/-
States on spectral subspaces of finite systems, and existence of their limits.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.States
import Canon.Lemmas.Quantum.Lattice.LimitStates
import Canon.Lemmas.Quantum.Lattice.SpectralProjection
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Bases
import Mathlib.Topology.Sequences

/-!
# States of value one on a spectral projection, and existence of limit states

On a finite-dimensional system a state has value one on the projection onto a subspace exactly
when it is a mixture of vector states of that subspace; for the spectral projection of a half-line
these are the mixtures of eigenstates, and their superpositions, of energy in the half-line. In a
separable algebra states of value one on nonzero projections have limit points along sequences, so
the limit states of the low-energy spectral projections of a countable lattice exist.

* `Quantum.Lattice.isState_apply_starProjection_eq_one_iff`
* `Quantum.Lattice.isState_apply_spectralProjection_eq_one_iff`
* `Quantum.Lattice.exists_limit_of_supported`
* `Quantum.Lattice.limitStates_spectralProjection_nonempty`
-/

open Filter Topology Set Matrix
open Quantum.SpectralFlow
open scoped ComplexOrder InnerProductSpace MatrixOrder ComplexConjugate

namespace Quantum.Lattice

open CStarAlgebra (IsState)

section finite

variable {n : Type*} [Fintype n]

/-- A positive functional on operators of a finite-dimensional space is a sum of vector
functionals. -/
theorem _root_.CStarAlgebra.IsState.exists_vectors {ω : (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) →ₗ[ℂ] ℂ}
    (hω : IsState ω) :
    ∃ w : n → EuclideanSpace ℂ n, ∀ a, ω a = ∑ i, ⟪w i, a (w i)⟫_ℂ := by
  classical
  set Φ := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) with hΦ
  set R : Matrix n n ℂ := Matrix.of fun j k => ω (Φ (Matrix.single j k 1)) with hR
  have hexp : ∀ M : Matrix n n ℂ, ω (Φ M) = ∑ j, ∑ k, M j k * R j k := fun M => by
    conv_lhs => rw [matrix_eq_sum_single M]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [show Matrix.single j k (M j k) = M j k • Matrix.single j k (1 : ℂ) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, map_smul, smul_eq_mul]
    rfl
  have hherm : R.IsHermitian := by
    ext j k
    rw [conjTranspose_apply, hR, Matrix.of_apply, Matrix.of_apply, RCLike.star_def,
      ← hω.apply_star, ← map_star, star_eq_conjTranspose, conjTranspose_single, star_one]
  have hpos : R.PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.2 ⟨hherm, fun x => ?_⟩
    rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
    · simp [dotProduct]
    · have h := hω.apply_star_mul_self_nonneg (Φ (vecMulVec (Pi.single i₀ 1) x))
      rw [← map_star, ← map_mul, hexp] at h
      refine h.trans_eq ?_
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [star_eq_conjTranspose, mul_apply, Finset.sum_eq_single i₀ (fun i _ hi => by
        simp [vecMulVec_apply, hi]) (by simp)]
      simp only [conjTranspose_apply, vecMulVec_apply, Pi.single_eq_same, one_mul, Pi.star_apply]
      ring
  set B := CFC.sqrt R
  have hB : Bᴴ * B = R := by
    rw [(Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg R)).1.eq]
    exact CFC.sqrt_mul_sqrt_self R (Matrix.nonneg_iff_posSemidef.2 hpos)
  refine ⟨fun i => WithLp.toLp 2 (B i), fun a => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, Φ M = a := ⟨Φ.symm a, StarAlgEquiv.apply_symm_apply Φ a⟩
  rw [hexp, ← hB]
  simp only [hΦ, EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanCLM, dotProduct, mulVec,
    mul_apply, conjTranspose_apply, Finset.mul_sum, Finset.sum_mul, Pi.star_apply]
  conv_rhs => rw [Finset.sum_comm]; enter [2, j]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The states of value one on the projection onto a subspace are the mixtures of vector states of
that subspace. -/
theorem isState_apply_starProjection_eq_one_iff (K : Submodule ℂ (EuclideanSpace ℂ n))
    (ω : (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) →ₗ[ℂ] ℂ) :
    IsState ω ∧ ω K.starProjection = 1 ↔
      ∃ v : n → EuclideanSpace ℂ n, (∀ i, v i ∈ K) ∧ ∑ i, ‖v i‖ ^ 2 = 1 ∧
        ∀ a, ω a = ∑ i, ⟪v i, a (v i)⟫_ℂ := by
  constructor
  · rintro ⟨hω, h1⟩
    obtain ⟨w, hw⟩ := hω.exists_vectors
    refine ⟨fun i => K.starProjection (w i), fun i => Submodule.starProjection_apply_mem K _, ?_,
      fun a => ?_⟩
    · have h : ((∑ i, ‖K.starProjection (w i)‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← h1, hw]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (K.starProjection (w i))
        rw [Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem K _)] at h2
        exact h2.symm
      exact_mod_cast h
    · rw [hω.apply_corner isStarProjection_starProjection h1, hw]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_apply_eq_comp, mul_apply_eq_comp,
        Submodule.inner_starProjection_left_eq_right]
  · rintro ⟨v, hv, hn, hω⟩
    have hsum : ∑ i, ⟪v i, v i⟫_ℂ = 1 := by
      simp only [inner_self_eq_norm_sq_to_K]
      simpa using congrArg (fun r : ℝ => (r : ℂ)) hn
    refine ⟨⟨fun a => ?_, ?_⟩, ?_⟩
    · rw [hω]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      exact pow_nonneg (RCLike.ofReal_nonneg.2 (norm_nonneg _)) _
    · rw [hω]
      simpa using hsum
    · rw [hω, ← hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Submodule.starProjection_eq_self_iff.2 (hv i)]

/-- The states of value one on the spectral projection of a half-line are the mixtures of vector
states of energy in the half-line: of combinations of eigenvectors with eigenvalue at most `μ`. -/
theorem isState_apply_spectralProjection_eq_one_iff
    (H : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) (μ : ℝ)
    (ω : (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) →ₗ[ℂ] ℂ) :
    IsState ω ∧ ω (spectralProjection H (Iic μ)) = 1 ↔
      ∃ v : n → EuclideanSpace ℂ n,
        (∀ i, v i ∈ ⨆ e ∈ Iic μ, Module.End.eigenspace H.toLinearMap (e : ℂ)) ∧
          ∑ i, ‖v i‖ ^ 2 = 1 ∧ ∀ a, ω a = ∑ i, ⟪v i, a (v i)⟫_ℂ :=
  isState_apply_starProjection_eq_one_iff _ ω

end finite

variable {A : Type*} [CStarAlgebra A]

/-- Every nonzero star projection has a state of value one on it. -/
theorem exists_isState_apply_eq_one {p : A} (hp : IsStarProjection p) (hne : p ≠ 0) :
    ∃ η : A →ₗ[ℂ] ℂ, IsState η ∧ η p = 1 := by
  have : Nontrivial A := nontrivial_of_ne p 0 hne
  obtain ⟨φ, hφ, h⟩ := CStarAlgebra.exists_state_apply_star_mul_self p
  have hnorm : ‖p‖ = 1 := by
    refine le_antisymm hp.norm_le ?_
    have h2 : ‖p‖ * ‖p‖ = ‖p‖ := by
      rw [← CStarRing.norm_star_mul_self, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
    exact ((mul_eq_left₀ (norm_ne_zero_iff.2 hne)).1 h2).ge
  refine ⟨φ.toLinearMap, hφ, ?_⟩
  rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq, hnorm] at h
  simpa using h

/-- In a separable algebra the states of value one on nonzero projections have a limit state. -/
theorem exists_limit_of_supported [TopologicalSpace.SeparableSpace A] {p : ℕ → A}
    (hp : ∀ k, IsStarProjection (p k)) (hne : ∀ k, p k ≠ 0) :
    ∃ (ω : A →ₗ[ℂ] ℂ) (n : ℕ → ℕ) (η : ℕ → A →ₗ[ℂ] ℂ), Tendsto n atTop atTop ∧
      (∀ k, IsState (η k) ∧ η k (p (n k)) = 1) ∧
        ∀ a, Tendsto (fun k => η k a) atTop (𝓝 (ω a)) := by
  choose η hη using fun k => exists_isState_apply_eq_one (hp k) (hne k)
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq A
  obtain ⟨g, -, σ, hσ, hg⟩ :=
    (isCompact_univ_pi fun j => isCompact_closedBall (0 : ℂ) ‖u j‖).tendsto_subseq
      (x := fun k j => η k (u j))
      fun k j _ => mem_closedBall_zero_iff.2 ((hη k).1.norm_apply_le (u j))
  have hu' : ∀ j, CauchySeq fun k => η (σ k) (u j) := fun j =>
    ((tendsto_pi_nhds.1 hg) j).cauchySeq
  have hlim : ∀ a, ∃ L, Tendsto (fun k => η (σ k) a) atTop (𝓝 L) := fun a => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨j, hj⟩ := hu.exists_dist_lt a (show (0 : ℝ) < ε / 3 by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hu' j) (ε / 3) (by positivity)
    refine ⟨N, fun k hk l hl => ?_⟩
    have hb : ∀ k, dist (η (σ k) a) (η (σ k) (u j)) < ε / 3 := fun k => by
      rw [dist_eq_norm, ← map_sub]
      exact ((hη (σ k)).1.norm_apply_le _).trans_lt (by rwa [← dist_eq_norm])
    linarith [dist_triangle4 (η (σ k) a) (η (σ k) (u j)) (η (σ l) (u j)) (η (σ l) a), hb k, hb l,
      hN k hk l hl, dist_comm (η (σ l) a) (η (σ l) (u j))]
  choose L hL using hlim
  exact ⟨{ toFun := L
           map_add' := fun x y => tendsto_nhds_unique (hL _)
             (((hL x).add (hL y)).congr fun k => (map_add _ x y).symm)
           map_smul' := fun r x => tendsto_nhds_unique (hL _)
             (((hL x).const_mul r).congr fun k => (map_smul (η (σ k)) r x).symm) },
    σ, fun k => η (σ k), hσ.tendsto_atTop, fun k => hη (σ k), hL⟩

variable {V : Type*} [DecidableEq V] [Countable V] {d : V → ℕ}
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

/-- The quasi-local algebra of countably many sites is separable. -/
theorem IsQuasiLocalAlgebra.separableSpace (hι : IsQuasiLocalAlgebra d ι) :
    TopologicalSpace.SeparableSpace A := by
  have hs : TopologicalSpace.IsSeparable (⋃ X, range (ι X)) :=
    TopologicalSpace.IsSeparable.iUnion fun X =>
      have := TopologicalSpace.SecondCountableTopology.to_separableSpace (α := VolumeOp d X)
      TopologicalSpace.isSeparable_range
        (AddMonoidHomClass.continuous_of_bound (ι X) 1 fun a => by
          simpa using NonUnitalStarAlgHom.norm_apply_le (ι X) a)
  exact TopologicalSpace.isSeparable_univ_iff.1 (hι.dense.closure_eq ▸ hs.closure)

/-- Limit states exist: along any volumes, for levels not below the least energies. -/
theorem limitStates_spectralProjection_nonempty (hι : IsQuasiLocalAlgebra d ι)
    (hd : ∀ x, 0 < d x) (Λ : ℕ → Finset V) (Φ : ∀ X : Finset V, VolumeOp d X)
    (hH : ∀ k, IsSelfAdjoint (volumeHamiltonian Φ (Λ k))) {μ : ℕ → ℝ}
    (hμ : ∀ k, sInf (spectrum ℝ (volumeHamiltonian Φ (Λ k))) ≤ μ k) :
    (limitStates hι Φ Λ fun k => Iic (μ k)).Nonempty := by
  have := hι.separableSpace
  set H := fun k => volumeHamiltonian Φ (Λ k)
  refine exists_limit_of_supported
    (p := fun k => ι (Λ k) (spectralProjection (H k) (Iic (μ k))))
    (fun k => isStarProjection_starProjection.map _) fun k h => ?_
  have h0 : spectralProjection (H k) (Iic (μ k)) = 0 := hι.injective _ (h.trans (map_zero _).symm)
  have : Nonempty (∀ x : Λ k, Fin (d x)) := ⟨fun x => ⟨0, hd x⟩⟩
  obtain ⟨e, he, hle⟩ : ∃ e ∈ spectrum ℝ (H k), e ≤ μ k :=
    ⟨_, (ContinuousFunctionalCalculus.spectrum_nonempty (H k) (hH k)).csInf_mem
      (LatticeDynamics.finite_spectrum_real (H k)), hμ k⟩
  obtain ⟨v, hv⟩ :=
    ((LatticeDynamics.mem_spectrum_real_iff_hasEigenvalue (hH k) e).1 he).exists_hasEigenvector
  have hmem : v ∈ ⨆ e ∈ Iic (μ k), Module.End.eigenspace (H k).toLinearMap (e : ℂ) :=
    Submodule.mem_iSup_of_mem e (Submodule.mem_iSup_of_mem (mem_Iic.2 hle) hv.1)
  refine hv.2 ?_
  rw [← Submodule.starProjection_eq_self_iff.2 hmem]
  exact congrArg (fun P : VolumeOp d (Λ k) => P v) h0

end Quantum.Lattice
