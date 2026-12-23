/-
The smooth part of a propagator on the diagonal is closed.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Family.DiagonalValue
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.BoundaryValue

/-!
# The smooth part of a propagator is closed

The propagator is closed at pairs of distinct points, so its extension to the blow-up of the
diagonal is closed.  The part antisymmetric in the indices is on the boundary the pull-back of a form
on the manifold, the diagonal part, which is therefore closed as well.

## Main results

* `StatementNotions.AxelrodSinger.extDeriv_diagComponent_eq_zero`: the diagonal part is closed.
-/

open Set Filter Gauge Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {B : LinearMap.BilinForm ℝ E}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) univ}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}

/-- **The diagonal part of a polar kernel is closed.** -/
theorem extDeriv_diagComponent_eq_zero (hL : IsPolarKernel Θ B τ hτ L ρ)
    (hB : ∀ ξ ζ, B ξ ζ = B ζ ξ) {U : Set M} {s : M → P.E} (hs : IsParallelSection Θ U s) {x : M}
    (hx : x ∈ U) (ξ ζ : E) : Manifold.extDeriv (𝓡 3) (diagComponent ρ s ξ ζ) x = 0 := by
  obtain ⟨F, hF, hp, h0⟩ := hL.boundary x U s hs ξ ζ
  obtain ⟨F', hF', hp', h0'⟩ := hL.boundary x U s hs ζ ξ
  obtain ⟨u, hu⟩ := exists_ne (0 : E₃)
  set φ := extChartAt (𝓡 3) x
  have hD := isOpen_chartPairDomain x hs.1
  let A : PolarSpace → PolarSpace [⋀^Fin 2]→L[ℝ] ℝ := fun q => F q + (-1 : ℝ) • F' q
  have hA : ContDiffOn ℝ ∞ A (chartPairDomain x U) := hF.add (hF'.const_smul (-1))
  let ι : E₃ → PolarSpace := fun z => (z, 0, u)
  have hι : ∀ z, HasFDerivAt ι (ContinuousLinearMap.inl ℝ E₃ (ℝ × E₃)) z := fun z =>
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const (0, u) z)
  have hmem : ∀ᶠ z in 𝓝 (φ x), z ∈ φ.target ∧ φ.symm z ∈ U :=
    Eventually.and (extChartAt_target_mem_nhds (I := 𝓡 3) x)
      ((continuousAt_extChartAt_symm x).eventually (by
        rw [extChartAt_to_inv]; exact hs.1.mem_nhds hx))
  have hιD : ∀ z, z ∈ φ.target ∧ φ.symm z ∈ U → ι z ∈ chartPairDomain x U := fun z hz => by
    simpa [chartPairDomain, chartPair, Manifold.polarMap, hu, ι, φ] using hz
  -- the extension is closed up to the boundary
  have hcl : ∀ q ∈ chartPairDomain x U, 0 < q.2.1 → _root_.extDeriv A q = 0 := fun q hq hr => by
    have hd := (hF.contDiffAt (hD.mem_nhds hq)).differentiableAt (by simp)
    have hd' : DifferentiableAt ℝ (fun q => (-1 : ℝ) • F' q) q :=
      ((hF'.contDiffAt (hD.mem_nhds hq)).differentiableAt (by simp)).fun_const_smul (-1)
    have hc := fun z h1 h2 => hL.closed U U s s hs hs z h1 h2
    refine (_root_.extDeriv_fun_add hd hd').trans ?_
    rw [show _root_.extDeriv (fun q => (-1 : ℝ) • F' q) q = _ from _root_.extDeriv_smul (-1) F',
      extDeriv_eq_zero_of_pullback hs (hL.smooth U U s s hs hs) hc x ξ ζ hp q hq hr,
      extDeriv_eq_zero_of_pullback hs (hL.smooth U U s s hs hs) hc x ζ ξ hp' q hq hr, smul_zero,
      add_zero]
  have hA0 : _root_.extDeriv A (ι (φ x)) = 0 := by
    have hc : ContDiffOn ℝ ∞ (_root_.extDeriv A) (chartPairDomain x U) :=
      (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 2) ℝ PolarSpace ℝ).contDiff
        |>.comp_contDiffOn (hA.fderiv_of_isOpen hD (by simp))
    have hq := hιD _ hmem.self_of_nhds
    exact eq_of_eventually_pos hD (ℓ := (ContinuousLinearMap.fst ℝ ℝ E₃).comp
      (ContinuousLinearMap.snd ℝ E₃ (ℝ × E₃))) (e := (0, 1, 0)) one_pos hq rfl
      (hc.continuousOn.continuousAt (hD.mem_nhds hq)) continuousAt_const hcl
  -- the diagonal part is half the restriction to the boundary
  have heq : Manifold.formInChartB (𝓡 3) x (diagComponent ρ s ξ ζ) =ᶠ[𝓝 (φ x)]
      (2⁻¹ : ℝ) • fun z => (A (ι z)).compContinuousLinearMap (fderiv ℝ ι z) := by
    filter_upwards [hmem] with z hz
    refine ContinuousAlternatingMap.ext fun v => ?_
    let w := ![tangentCoordChange (𝓡 3) x (φ.symm z) (φ.symm z) (v 0),
      tangentCoordChange (𝓡 3) x (φ.symm z) (φ.symm z) (v 1)]
    have h1 : _ = ρ (s (φ.symm z)) w ξ ζ - _ :=
      h0 (ι z) (hιD z hz) rfl (v 0, 0, 0) (v 1, 0, 0) rfl rfl
    have h2 : _ = ρ (s (φ.symm z)) w ζ ξ - _ :=
      h0' (ι z) (hιD z hz) rfl (v 0, 0, 0) (v 1, 0, 0) rfl rfl
    have hv : (fun i => fderiv ℝ ι z (v i)) = ![(v 0, 0, 0), (v 1, 0, 0)] := by
      rw [(hι z).fderiv]
      exact funext fun i => by fin_cases i <;> rfl
    have hw : (fun i => tangentCoordChange (𝓡 3) x (φ.symm z) (φ.symm z) (v i)) = w :=
      funext fun i => by fin_cases i <;> rfl
    show ρ (s (φ.symm z)) (fun i => tangentCoordChange (𝓡 3) x (φ.symm z) (φ.symm z) (v i)) ξ ζ =
      2⁻¹ * (F (ι z) (fun i => fderiv ℝ ι z (v i)) + -1 * F' (ι z) fun i => fderiv ℝ ι z (v i))
    rw [hv, hw, h1, h2, hB ζ ξ, hL.antisymm_rho _ _ ξ ζ]
    ring
  show extDerivWithin (Manifold.formInChartB (𝓡 3) x (diagComponent ρ s ξ ζ)) (range (𝓡 3)) (φ x) = 0
  rw [show range (𝓡 3) = univ by simp, extDerivWithin_univ, heq.extDeriv_eq, _root_.extDeriv_smul,
    _root_.extDeriv_pullback (r := ∞) ((hA.contDiffAt (hD.mem_nhds (hιD _ hmem.self_of_nhds))
      ).differentiableAt (by simp)) (by fun_prop)
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out), hA0]
  exact smul_zero _

end StatementNotions.AxelrodSinger

end
