/-
Ground states and their transport by the infinite-volume spectral flow.
-/
import Canon.Lemmas.Quantum.Lattice.LimitStates
import Canon.Lemmas.Quantum.Lattice.PathTerms
import Canon.Lemmas.Quantum.Lattice.QuasiLocalNet
import Canon.Lemmas.Quantum.Lattice.SpectralProjection
import Canon.Quantum.Lattice.Interaction
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Low-energy limit states in infinite volume

In a quasi-local algebra the commutator of a local element with the Hamiltonians of large volumes
is constant for an interaction of finite range, so limits of states on the spectral subspaces
below levels tending to the ground energy are ground states, and a limit of the finite-volume
spectral flows carries the limit states of one parameter bijectively onto those of another.

* `Quantum.Lattice.isGroundState_of_mem_limitStates`
* `Quantum.Lattice.IsAdmissibleFamily.isGroundState_of_mem_limitStates`
* `Quantum.Lattice.bijOn_limit_flow`
-/

open Filter Topology Set
open Quantum.SpectralFlow LatticeDynamics

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

/-- The image of a volume Hamiltonian is the sum of the images of its terms. -/
theorem IsQuasiLocalAlgebra.apply_volumeHamiltonian (hι : IsQuasiLocalAlgebra d ι)
    (Φ : ∀ X : Finset V, VolumeOp d X) (Λ : Finset V) :
    ι Λ (volumeHamiltonian Φ Λ) = ∑ X ∈ Λ.powerset, ι X (Φ X) := by
  rw [volumeHamiltonian, map_sum]
  exact (Finset.sum_congr rfl fun X _ => hι.apply_includeOp _ _).trans
    (Finset.sum_coe_sort Λ.powerset fun X => ι X (Φ X))

/-- Beyond the range of the interaction around a local element, its commutator with the volume
Hamiltonian does not depend on the volume. -/
theorem IsQuasiLocalAlgebra.exists_commutator_volumeHamiltonian_eq
    (hι : IsQuasiLocalAlgebra d ι) (Φ : ∀ X : Finset V, VolumeOp d X) (X N : Finset V)
    (hN : ∀ Y : Finset V, ¬ Disjoint Y X → ¬ Y ⊆ N → Φ Y = 0) (a : VolumeOp d X) :
    ∃ c, ∀ Λ, N ⊆ Λ →
      ι Λ (volumeHamiltonian Φ Λ) * ι X a - ι X a * ι Λ (volumeHamiltonian Φ Λ) = c := by
  refine ⟨∑ Y ∈ N.powerset, (ι Y (Φ Y) * ι X a - ι X a * ι Y (Φ Y)), fun Λ hΛ => ?_⟩
  rw [hι.apply_volumeHamiltonian, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.sum_subset (Finset.powerset_mono.2 hΛ) fun Y _ hY => ?_).symm
  by_cases hd : Disjoint Y X
  · exact sub_eq_zero.2 (hι.commute_apply hd _ _).eq
  · rw [hN Y hd (fun h => hY (Finset.mem_powerset.2 h)), map_zero, zero_mul, mul_zero, sub_self]

/-- **Limits of low-energy states are ground states**, for an interaction whose terms near each
finite set stay in a finite set, along volumes that eventually contain every finite set. -/
theorem isGroundState_of_mem_limitStates (hι : IsQuasiLocalAlgebra d ι)
    {Φ : ∀ X : Finset V, VolumeOp d X}
    (hrange : ∀ X : Finset V, ∃ N, ∀ Y : Finset V, ¬ Disjoint Y X → ¬ Y ⊆ N → Φ Y = 0)
    {Λ : ℕ → Finset V} (hΛ : Monotone Λ) (hΛ' : ∀ x, ∃ n, x ∈ Λ n)
    (hΦsa : ∀ X, IsSelfAdjoint (Φ X)) {μ ε : ℕ → ℝ}
    (hlow : ∀ n, sInf (spectrum ℝ (volumeHamiltonian Φ (Λ n))) ≤ μ n)
    (hhigh : ∀ n, μ n ≤ sInf (spectrum ℝ (volumeHamiltonian Φ (Λ n))) + ε n)
    (hε : Tendsto ε atTop (𝓝 0)) {ω : A →ₗ[ℂ] ℂ}
    (hω : ω ∈ limitStates hι Φ Λ fun n => Iic (μ n)) :
    IsGroundState ι Φ ω := by
  classical
  have hsa : ∀ n, IsSelfAdjoint (volumeHamiltonian Φ (Λ n)) := fun n => by
    refine hι.injective _ ?_
    rw [map_star, hι.apply_volumeHamiltonian, star_sum]
    exact Finset.sum_congr rfl fun X _ => by rw [← map_star, (hΦsa X).star_eq]
  refine ⟨hι, isState_of_mem_limitStates hω, hΦsa, fun X a => ?_⟩
  obtain ⟨n, η, hn, hη, hlim⟩ := hω
  obtain ⟨N, hN⟩ := hrange X
  obtain ⟨c, hc⟩ := hι.exists_commutator_volumeHamiltonian_eq Φ X N hN a
  choose f hf using hΛ'
  refine ⟨_, tendsto_const_nhds.congr'
    ((eventually_ge_atTop N).mono fun Λ' hΛ' => (hc Λ' hΛ').symm), ?_⟩
  set H := fun k => volumeHamiltonian Φ (Λ (n k)) with hH
  set E := fun k => sInf (spectrum ℝ (H k)) with hE
  have hEle : ∀ k, ∀ x ∈ spectrum ℝ (H k), E k ≤ x := fun k x hx =>
    csInf_le (finite_spectrum_real (H k)).bddBelow hx
  have hP : ∀ k, spectralProjection (H k) (Iic (μ (n k))) = gapProjection (H k) (μ (n k)) := fun k =>
    spectralProjection_eq_gapProjection (hsa (n k)) _
  refine nonneg_apply_of_lowEnergy (η := η) (a := ι X a)
    (H := fun k => ι (Λ (n k)) (H k))
    (p := fun k => ι (Λ (n k)) (spectralProjection (H k) (Iic (μ (n k))))) (E := E) (ε := ε ∘ n)
    (fun k => (hη k).1) (fun k => ?_) (fun k => (hη k).2) (fun k => ?_) (fun k => ?_)
    (hε.comp hn) ?_ (hlim _)
  · rw [hP k]
    exact (isStarProjection_gapProjection _ (finite_spectrum_real _) _).map _
  · obtain ⟨b, hb⟩ := exists_star_mul_self_eq_sub_smul (hsa (n k)) (hEle k)
    refine ⟨ι (Λ (n k)) b, ?_⟩
    rw [← map_star, ← map_mul, ← hb, map_sub, map_smul, map_one]
  · show ‖(ι (Λ (n k)) (H k) - (E k : ℂ) • (1 : A)) * _‖ ≤ ε (n k)
    rw [← map_one (ι (Λ (n k))), ← map_smul, ← map_sub, ← map_mul]
    refine (NonUnitalStarAlgHom.norm_apply_le (ι (Λ (n k))) _).trans ?_
    rw [hP k]
    exact (norm_sub_smul_mul_gapProjection_le (hsa (n k)) (finite_spectrum_real _) (hEle k)
      (hlow (n k))).trans (sub_le_iff_le_add'.2 (hhigh (n k)))
  · filter_upwards [hn.eventually_ge_atTop (N.sup f)] with k hk
    rw [hc _ (fun x hx => hΛ ((Finset.le_sup hx).trans hk) (hf x))]

/-- For an interaction of range `R` in a space with finite balls, the terms meeting a finite set
stay in a finite set. -/
theorem exists_finset_of_range (ρ : V → V → ℝ) (R : ℝ) (hball : ∀ x, {y | ρ x y ≤ R}.Finite)
    {Φ : ∀ X : Finset V, VolumeOp d X}
    (hΦ : ∀ X : Finset V, (∃ x ∈ X, ∃ y ∈ X, R < ρ x y) → Φ X = 0) (X : Finset V) :
    ∃ N, ∀ Y : Finset V, ¬ Disjoint Y X → ¬ Y ⊆ N → Φ Y = 0 := by
  refine ⟨X.biUnion fun x => (hball x).toFinset, fun Y hY hYN => ?_⟩
  obtain ⟨x, hxY, hxX⟩ := Finset.not_disjoint_iff.1 hY
  obtain ⟨y, hyY, hy⟩ := Finset.not_subset.1 hYN
  refine hΦ Y ⟨x, hxY, y, hyY, lt_of_not_ge fun h => hy ?_⟩
  exact Finset.mem_biUnion.2 ⟨x, hxX, (hball x).mem_toFinset.2 h⟩

/-- Balls of the lattice `ℤ ^ ν` are finite. -/
theorem finite_dist_le {ν : ℕ} (x : Fin ν → ℤ) (R : ℝ) :
    {y : Fin ν → ℤ | dist x y ≤ R}.Finite := by
  refine ((isCompact_closedBall x R).finite_of_discrete).subset fun y hy => ?_
  rw [Metric.mem_closedBall, dist_comm]
  exact hy

/-- Limits of low-energy states of an admissible path on `ℤ ^ ν` are ground states. -/
theorem IsAdmissibleFamily.isGroundState_of_mem_limitStates {ν : ℕ} {d : (Fin ν → ℤ) → ℕ}
    {ι : ∀ X : Finset (Fin ν → ℤ), VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι)
    {R C : ℝ} {Φ : ℝ → ∀ X : Finset (Fin ν → ℤ), VolumeOp d X}
    (hΦ : IsAdmissibleFamily dist R C Φ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {Λ : ℕ → Finset (Fin ν → ℤ)} (hΛ : Monotone Λ) (hΛ' : ∀ x, ∃ n, x ∈ Λ n) {μ ε : ℕ → ℝ}
    (hlow : ∀ n, sInf (spectrum ℝ (volumeHamiltonian (Φ s) (Λ n))) ≤ μ n)
    (hhigh : ∀ n, μ n ≤ sInf (spectrum ℝ (volumeHamiltonian (Φ s) (Λ n))) + ε n)
    (hε : Tendsto ε atTop (𝓝 0)) {ω : A →ₗ[ℂ] ℂ}
    (hω : ω ∈ limitStates hι (Φ s) Λ fun n => Iic (μ n)) :
    IsGroundState ι (Φ s) ω :=
  Quantum.Lattice.isGroundState_of_mem_limitStates hι
    (exists_finset_of_range dist R (fun x => finite_dist_le x R) (hΦ.eq_zero_of_lt s hs))
    hΛ hΛ' (hΦ.isSelfAdjoint s hs) hlow hhigh hε hω

/-- **Transport of limit states by the spectral flow.** A limit of the flows of uniformly gapped
finite-volume paths carries the limit states at `0` bijectively onto those at `s`. -/
theorem bijOn_limit_flow (hι : IsQuasiLocalAlgebra d ι) {Φ : ℝ → ∀ X : Finset V, VolumeOp d X}
    {Λ : ℕ → Finset V} {W : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hWi : MeasureTheory.Integrable W)
    (hWF : ∀ ω : ℝ, γ ≤ |ω| → ∫ t, (W t : ℂ) * Complex.exp (Complex.I * ω * t) = -Complex.I / ω)
    {H' : ∀ n, ℝ → VolumeOp d (Λ n)} {μ : ℕ → ℝ → ℝ}
    (hsa : ∀ n, ∀ r ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (volumeHamiltonian (Φ r) (Λ n)))
    (hsa' : ∀ n, ∀ r ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (H' n r))
    (hder : ∀ n, ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun r => volumeHamiltonian (Φ r) (Λ n)) (H' n r) (Icc 0 1) r)
    (hμ : ∀ n, ContinuousOn (μ n) (Icc 0 1))
    (hgap : ∀ n, ∀ r ∈ Icc (0 : ℝ) 1,
      Disjoint (spectrum ℝ (volumeHamiltonian (Φ r) (Λ n))) (Ioo (μ n r) (μ n r + γ)))
    {U : ∀ n, ℝ → VolumeOp d (Λ n)}
    (hU : ∀ n, IsPropagator (fun r => generator W (volumeHamiltonian (Φ r) (Λ n)) (H' n r)) 0 (U n))
    (hUu : ∀ n, ∀ r ∈ Icc (0 : ℝ) 1, U n r ∈ unitary (VolumeOp d (Λ n)))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (α : A ≃⋆ₐ[ℂ] A)
    (hα : ∀ a, Tendsto (fun n => star (ι (Λ n) (U n s)) * a * ι (Λ n) (U n s)) atTop (𝓝 (α a))) :
    BijOn (fun ω : A →ₗ[ℂ] ℂ => ω ∘ₗ α.toAlgEquiv.toLinearMap)
      (limitStates hι (Φ 0) Λ fun n => Iic (μ n 0)) (limitStates hι (Φ s) Λ fun n => Iic (μ n s)) := by
  refine bijOn_comp_limitStates hι (fun _ => rfl) (fun _ => rfl) (u := fun n => ι (Λ n) (U n s))
    (fun n => Unitary.map_mem _ (hUu n s hs)) (fun n => ?_) α hα
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h := spectralFlow_conj_gapProjection hWi hγ
    (fun ω hω => by
      rw [← hWF ω hω]
      refine MeasureTheory.integral_congr_ae (.of_forall fun t => ?_)
      dsimp only
      push_cast
      ring_nf)
    (hsa n) (hsa' n) (fun r _ => finite_spectrum_real _)
    (fun r hr => disjoint_iff_inter_eq_empty.1 (hgap n r hr)) (hμ n) (hder n) (hUu n)
    (fun r hr => ((hU n).hasDerivWithinAt r hr).congr_deriv (by
      simp only [generatorField, generator_eq_smearedEvolution, neg_smul])) h0 hs
  rw [(hU n).apply_self, star_one, mul_one] at h
  rw [← map_mul, ← map_mul, spectralProjection_eq_gapProjection (hsa n 0 h0),
    spectralProjection_eq_gapProjection (hsa n s hs), h]

end Quantum.Lattice
