/-
A polar kernel does not vanish on the directions at a point.
-/
import Canon.Lemmas.StatementNotions.AxelrodSinger.PolarBoundary

/-!
# A polar kernel on the directions at a point

The boundary value of a polar kernel on the blow-up of the diagonal is not zero on the directions at
a point, so the kernel is singular at the diagonal.

## Main results

* `StatementNotions.AxelrodSinger.exists_polarExtension_ne_zero`.
-/

open Set Filter Module Gauge Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The real form of an orthonormal framing is not zero on the directions at a point. -/
theorem exists_polarSingularForm_ne_zero
    {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)}
    {o : Manifold.Orientation (𝓡 3) M} (h : IsOrthonormalFraming g o τ) {x₀ : M}
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ (extChartAt (𝓡 3) x₀).target) :
    ∃ u v w : EuclideanSpace ℝ (Fin 3), u ≠ 0 ∧
      polarSingularForm h.smooth x₀ (z, u) ![(0, v), (0, w)] ≠ 0 := by
  obtain ⟨Ω, Γ, hskew, hsym, hrel, -⟩ := FormCoeff.exists_connection
    (((Manifold.contDiffOn_positiveFrameInChart (g := g) (o := o) x₀).contDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz)).differentiableAt (by simp))
    (Manifold.isInvertible_positiveFrameInChart (g := g) (o := o) hz)
  simp only [Parametrix.stdBasis_three] at hskew
  set A := Manifold.positiveFrameInChart g o x₀ z with hA
  let e : Fin 3 → E₃ := fun i => EuclideanSpace.single i 1
  have hAe : ∀ i, A.inverse (A (e i)) = e i := fun i => by
    obtain ⟨A', hA'⟩ := Manifold.isInvertible_positiveFrameInChart (g := g) (o := o) hz
    rw [hA, ← hA', ContinuousLinearMap.inverse_equiv]
    exact A'.symm_apply_apply _
  have h0 : A (e 0) ≠ 0 := fun h => by
    have := hAe 0
    rw [h, map_zero] at this
    simpa [e] using this.symm
  refine ⟨A (e 0), A (e 1), A (e 2), h0, fun h1 => ?_⟩
  have h2 := h.angularForm_vertical (q := (z, 0, A (e 0))) hz h0 hskew hsym hrel (0, 0, A (e 1))
    (0, 0, A (e 2)) rfl
  simp only [map_zero, add_zero] at h2
  rw [← hA, hAe, hAe, hAe, Manifold.SolidAngle.apply_eq_det] at h2
  have h3 : polarSingularForm h.smooth x₀ (z, A (e 0)) ![(0, A (e 1)), (0, A (e 2))] =
      -angularForm (fun q : PolarSpace => Manifold.framedDirection x₀ τ (q.1, q.2.2))
        (polarConnection h.smooth x₀) (z, 0, A (e 0)) ![(0, 0, A (e 1)), (0, 0, A (e 2))] :=
    congrArg (-angularForm (fun q : PolarSpace => Manifold.framedDirection x₀ τ (q.1, q.2.2))
      (polarConnection h.smooth x₀) (z, 0, A (e 0))) (funext fun i => by fin_cases i <;> rfl)
  rw [h3, h2, neg_eq_zero] at h1
  simp [e, Matrix.det_fin_three, Real.pi_ne_zero] at h1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {B : LinearMap.BilinForm ℝ E}
  {hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i p => τ p (EuclideanSpace.single i 1)) univ}
  {L L₀ : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ₀ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}

/-- **A polar kernel is singular at the diagonal**: its extension is not zero on the directions at a
point. -/
theorem exists_polarExtension_ne_zero
    {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)}
    {o : Manifold.Orientation (𝓡 3) M} (hτ : IsOrthonormalFraming g o τ)
    (hL : IsPolarKernel Θ B τ hτ.smooth L₀ ρ₀) (heq : ∀ p q, P.proj p ≠ P.proj q → L p q = L₀ p q)
    {U : Set M} {s : M → P.E} (hs : IsParallelSection Θ U s) {x : M} (hx : x ∈ U) :
    ∃ u v w : EuclideanSpace ℝ (Fin 3), (extChartAt (𝓡 3) x x, 0, u) ∈ chartPairDomain x U ∧
      ∀ F : PolarSpace → PolarSpace [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ),
        ContinuousOn F {q | q ∈ chartPairDomain x U ∧ 0 ≤ q.2.1} →
        (∀ q ∈ chartPairDomain x U, 0 < q.2.1 →
          F q = Manifold.polarPullback x (kernelSectionForm L s s) q) →
        ∀ ξ, B ξ ξ ≠ 0 → F (extChartAt (𝓡 3) x x, 0, u) ![(0, 0, v), (0, 0, w)] ξ ξ ≠ 0 := by
  obtain ⟨u, v, w, hu, h⟩ := exists_polarSingularForm_ne_zero hτ
    (mem_extChartAt_target (I := 𝓡 3) x)
  have hmem : (extChartAt (𝓡 3) x x, 0, u) ∈ chartPairDomain x U := by
    simpa [chartPairDomain, chartPair, Manifold.polarMap, hu] using hx
  refine ⟨u, v, w, hmem, fun F hF hpos ξ hξ h0 => mul_ne_zero h hξ ?_⟩
  obtain ⟨-, F', hF', hpos', hzero⟩ := exists_polarExtension hL heq x hs
  rw [eq_of_polarExtension hs.1 hF (hF'.continuousOn.mono fun q hq => hq.1)
    (fun q hq h => (hpos q hq h).trans (hpos' q hq h).symm) hmem] at h0
  have h1 := (hzero _ _ hmem (0, v) (0, w) ξ ξ).symm.trans h0
  have h2 : ∀ A : E₃ [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ), A ![0, 0] ξ ξ = 0 := fun A => by
    rw [A.map_coord_zero 0 rfl]
    rfl
  exact (add_zero _).symm.trans ((congrArg _ (h2 _)).symm.trans h1)

end StatementNotions.AxelrodSinger

end
