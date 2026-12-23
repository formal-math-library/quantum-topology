/-
The diagonal parts of the propagators over the quotients of the unit quaternions.
-/
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.AmplitudeExample
import Canon.Lemmas.StatementNotions.AxelrodSinger.PolarBoundary
import Canon.Lemmas.StatementNotions.AxelrodSinger.ZeroContraction

/-!
# The diagonal part over the quotients of the unit quaternions

If the holonomy lies in the group of the eight quaternions `±1, ±i, ±j, ±k`, the propagator is
symmetric in its two indices and its diagonal part is zero.  Over the quotient by a large binary
dihedral group there is a propagator with a diagonal part that is not zero.

* `StatementNotions.Berger.IsDevelopment.diagonalPart_eq_zero`.
* `StatementNotions.Berger.exists_diagonalPart_ne_zero`.
-/

open Metric Module Set Filter MulOpposite Gauge Gauge.AxelrodSinger StatementNotions.AxelrodSinger
open scoped Quaternion Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.Berger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle S3 M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) (𝓡 3) I'} {Θ : P.flatConnections (𝓡 3) I' hP} {Γ : Subgroup S3}
  {ρ : S3 → S3} {π : S3 → M} {σ : S3 → P.E}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}
  {B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 3))}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i p => τ p (EuclideanSpace.single i 1)) univ}
  {L L₀ : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)}
  {ρ₀ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ]
    (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)}

/-- **Holonomy in the group with eight elements leaves no diagonal part.** -/
theorem IsDevelopment.diagonalPart_eq_zero (hd : IsDevelopment Θ Γ ρ π σ) (hΘ : IsAcyclic Θ)
    (hL : IsPropagatorKernel Θ g o B L) (hρ : ∀ γ ∈ Γ, ρ γ ∈ dihedral 1)
    (hp : IsPolarKernel Θ B τ hτ L₀ ρ₀) (heq : ∀ p q, P.proj p ≠ P.proj q → L p q = L₀ p q) :
    ρ₀ = 0 := by
  have hsymm : ∀ x v ξ ζ, ρ₀ (σ x) v ξ ζ = ρ₀ (σ x) v ζ ξ := by
    intro x v ξ ζ
    obtain ⟨U, ψ, hs, hx, -, hψ, hψx⟩ := hd.exists_section x
    obtain ⟨-, F, hF, hpos, hzero⟩ := exists_polarExtension hp heq (π x) hs
    obtain ⟨u, hu⟩ := exists_ne (0 : E₃)
    let T : (E₃ →L[ℝ] E₃ →L[ℝ] ℝ) →L[ℝ] E₃ →L[ℝ] E₃ →L[ℝ] ℝ :=
      (ContinuousLinearMap.flipₗᵢ ℝ E₃ E₃ ℝ).toContinuousLinearEquiv
    set z : E₃ := extChartAt (𝓡 3) (π x) (π x) with hz
    have hmem : (z, 0, u) ∈ chartPairDomain (π x) U := by
      simpa [chartPairDomain, chartPair, Manifold.polarMap, hu, z] using hx
    have h := eq_of_polarExtension (F := F) (F' := fun q => T.compContinuousAlternatingMap (F q))
      hs.1 (hF.continuousOn.mono fun q hq => hq.1)
      (((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ PolarSpace _ _ (Fin 2)
        T).continuous.comp_continuousOn hF.continuousOn).mono fun q hq => hq.1)
      (fun q hq h => ?_) hmem
    · have hval : Manifold.formInChartB (𝓡 3) (π x) (fun y => ρ₀ ((σ ∘ ψ) y)) z ![v 0, v 1] =
          ρ₀ (σ x) v := by
        refine (formInChartB_self (fun y => ρ₀ ((σ ∘ ψ) y)) _ _).trans ?_
        rw [Function.comp_apply, hψx.self_of_nhds]
        exact congrArg (ρ₀ (σ x)) (funext fun i => by fin_cases i <;> rfl)
      have h1 := hzero z u hmem (v 0, 0) (v 1, 0) ξ ζ
      have h2 := hzero z u hmem (v 0, 0) (v 1, 0) ζ ξ
      rw [hval] at h1 h2
      rw [h] at h1
      have hB : B ξ ζ = B ζ ξ := hL.1.1.eq ξ ζ
      have h3 := h1.symm.trans h2
      rw [hB] at h3
      exact add_left_cancel h3
    · rw [hpos q hq h]
      refine ContinuousAlternatingMap.ext fun v => ContinuousLinearMap.ext fun ξ =>
        ContinuousLinearMap.ext fun ζ => ?_
      refine hd.kernel_symm hΘ hL hρ ?_ _ _ _
      exact fun h' => chartPair_ne hq h.ne'
        ((hψ _ hq.2.2.1).symm.trans (h'.trans (hψ _ hq.2.2.2.1)))
  funext p
  obtain ⟨x, a, rfl⟩ := hd.exists_smul_eq p
  refine ContinuousAlternatingMap.ext fun v => ContinuousLinearMap.ext fun ξ =>
    ContinuousLinearMap.ext fun ζ => ?_
  have h1 := hp.antisymm_rho (op a • σ x) v ξ ζ
  have h2 := hp.equivariant_rho a (σ x) v ξ ζ
  have h3 := hp.equivariant_rho a (σ x) v ζ ξ
  have h4 := h2.trans ((hsymm x v _ _).trans h3.symm)
  rw [h1] at h4
  exact self_eq_neg.1 h4

/-- **There are propagators whose diagonal part is not zero.** -/
theorem exists_diagonalPart_ne_zero :
    ∃ (X : FramedFlatBundle (𝓡 3) S3)
      (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : X.manifold.carrier => TangentSpace (𝓡 3) x)),
      ConnectedSpace X.manifold.carrier ∧
      IsAcyclic (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ ∧
      (∃ L, IsPropagatorKernel (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g
        X.manifold.orientation bilin L) ∧
      ∀ L L₀ τ hτ ρ, IsPropagatorKernel (hP := X.isSmooth)
          ⟨X.form, X.mem_connections, X.isFlat⟩ g X.manifold.orientation bilin L →
        IsPolarKernel (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ bilin τ hτ L₀ ρ →
          (∀ p q, X.bundle.proj p ≠ X.bundle.proj q → L p q = L₀ p q) → ρ ≠ 0 := by
  obtain ⟨X, g, a, r, hX, ha, hr, hne⟩ := exists_loopContribution_ne_looplessContribution
  refine ⟨X, g, hX, hr.1, hr.2.1, fun L L₀ τ hτ ρ hL hp heq h0 => hne ?_⟩
  have hρ : HasZeroContraction (𝓡 3) S3 bilin ρ := fun b _ p v a => by
    rw [h0]
    exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => mul_zero _
  exact (existsUnique_isLoopContribution X bilin_props hr.1 g le_rfl).unique ha
    ((isLoopContribution_iff_of_hasZeroContraction X bilin_props hr.1 hL hp heq hρ).2 hr)

end StatementNotions.Berger

end
