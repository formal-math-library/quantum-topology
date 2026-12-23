/-
Almost eigenspinors of the Dirac operator at a reducible zero subconverge to eigenspinors.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.Operator
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Inverse
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearPair
import Canon.Lemmas.SpectralFlow.AlmostEigenvectors

/-!
# Almost eigenspinors

If the functional is Morse at a reducible pair, the perturbed Dirac operator there gains one
derivative in all Sobolev norms.  So spinors of unit length which satisfy the equation of an
eigenspinor up to a small multiple of the spinor, in these norms, subconverge to an eigenspinor with
all derivatives.

## Main definition and result

* `MonopoleFloer.spinorNorm he k`: the Sobolev norm of order `k` of smooth spinors.
* `MonopoleFloer.exists_subseq_tendsto_eigenspinor`: limits of almost eigenspinors.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter FurtherProofs.MonopoleKnot
open SeibergWitten (spinorSMul)
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The Sobolev norm of order `k` of smooth spinors. -/
def spinorNorm (k : ℕ) : Seminorm ℝ (FrameFields he ℍ[ℝ]) :=
  .of (fun φ => fieldNorm e k (0, ⇑φ))
    (fun φ ψ => by
      simpa using fieldNorm_add_le he k (x := (0, ⇑φ)) (y := (0, ⇑ψ)) ⟨contMDiff_const, φ.contMDiff⟩
        ⟨contMDiff_const, ψ.contMDiff⟩)
    fun r φ => by
      simpa using fieldNorm_smul he k (x := (0, ⇑φ)) ⟨contMDiff_const, φ.contMDiff⟩ r

/-- The norm of order zero is that of `L²`. -/
theorem spinorNorm_zero (φ : FrameFields he ℍ[ℝ]) : spinorNorm he 0 φ = ‖φ‖ := by
  refine (sq_eq_sq₀ (apply_nonneg _ _) (norm_nonneg _)).1 ((fieldNorm_zero_sq _).trans ?_)
  rw [← real_inner_self_eq_norm_sq, FrameFields.inner_def]
  simp

variable {he} [T2Space Y] {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  {a : Y → Fin 3 → ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (ha : IsMorseAt he u q (a, 0))

include ha in
/-- **Almost eigenspinors subconverge** to eigenspinors of the Dirac operator at a reducible pair,
if the functional is Morse there. -/
theorem exists_subseq_tendsto_eigenspinor {φ : ℕ → FrameFields he ℍ[ℝ]}
    (hφ : ∀ n, ‖φ n‖ = 1) {μ : ℕ → ℝ} {μ₀ : ℝ} (hμ : Tendsto μ atTop (𝓝 μ₀))
    (h : ∀ k, 2 ≤ k → (fun n => spinorNorm he k (reducibleOperator hu hu0 hq ha.smooth.1 (φ n) -
      μ n • φ n)) =o[atTop] fun n => spinorNorm he k (φ n)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ w : FrameFields he ℍ[ℝ],
      reducibleDirac he u q a w = μ₀ • w ∧
        ∀ k, Tendsto (fun n => spinorNorm he k (φ (ψ n) - w)) atTop (𝓝 0) := by
  have gain (k : ℕ) : ∃ C : ℝ, ∀ φ : FrameFields he ℍ[ℝ], spinorNorm he (k + 1) φ ≤
      C * spinorNorm he k (reducibleOperator hu hu0 hq ha.smooth.1 φ) := by
    obtain ⟨C, -, hC⟩ := ha.exists_orbitDirection_add hu hu0 hq k
    refine ⟨C, fun φ => ?_⟩
    have h1 := hC (0, ⇑φ) ⟨contMDiff_const, φ.contMDiff⟩ (funext fun y => by
      simp [orbitAdjoint, spinorSMul, FrameHodge.frameDeriv_constant])
    rwa [fieldDerivative_reducible_spinor hu hu0 hq ha.smooth.1 φ.contMDiff] at h1
  obtain ⟨ψ, hψ, w, hw, hlim⟩ := (solvableOperator_reducibleOperator hu hu0 hq
    ha.smooth.1).toRegularOperator.exists_subseq_tendsto_eigenvector
      (fun j k hjk φ => fieldNorm_mono hjk _) (spinorNorm_zero he) gain hφ hμ h
  exact ⟨ψ, hψ, w, congrArg DFunLike.coe hw, hlim⟩

end MonopoleFloer
