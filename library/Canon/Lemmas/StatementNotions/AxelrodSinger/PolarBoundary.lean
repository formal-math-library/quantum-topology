/-
The boundary value of a polar kernel on the blow-up of the diagonal.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.ChartPairDomain
import Canon.Lemmas.Gauge.AxelrodSinger.Family.Polar
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.AngularVertical
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.ChartPairForm

/-!
# The boundary value of a polar kernel

In polar coordinates at the diagonal a polar kernel extends smoothly to the directions, where it is
a real form on the nonzero tangent vectors times the inner product, plus the diagonal part.  The
real form does not depend on the parallel section.

## Main results

* `StatementNotions.AxelrodSinger.polarSingularForm`: the real form.
* `StatementNotions.AxelrodSinger.exists_polarExtension`: the extension.
* `StatementNotions.AxelrodSinger.eq_of_polarExtension`: the extension is unique.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module Gauge Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

section Components

variable {Q W E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}

/-- **A form with smooth components**: smooth real forms that are at each point the components of
bilinear forms on a space of finite dimension are the components of a smooth form. -/
theorem exists_contDiffOn_of_components {S : Set Q} {f : E → E → Q → W [⋀^Fin k]→L[ℝ] ℝ}
    (hf : ∀ ξ ζ, ContDiffOn ℝ ∞ (f ξ ζ) S) :
    ∃ F : Q → W [⋀^Fin k]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ), ContDiffOn ℝ ∞ F S ∧
      ∀ q v (A : E →L[ℝ] E →L[ℝ] ℝ), (∀ ξ ζ, f ξ ζ q v = A ξ ζ) → F q v = A := by
  let b := finBasis ℝ E
  let c : Fin (finrank ℝ E) → E →L[ℝ] ℝ := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  let T : Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ := fun i j =>
    ContinuousLinearMap.toSpanSingleton ℝ ((c i).smulRight (c j))
  refine ⟨fun q => ∑ i, ∑ j, (T i j).compContinuousAlternatingMap (f (b i) (b j) q),
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ W ℝ (E →L[ℝ] E →L[ℝ] ℝ) (Fin k)
        (T i j)).contDiff.comp_contDiffOn (hf _ _), fun q v A hA => ?_⟩
  refine ContinuousLinearMap.ext fun ξ => ContinuousLinearMap.ext fun ζ => ?_
  have h : A ξ ζ = ∑ i, ∑ j, A (b i) (b j) * (b.repr ξ i * b.repr ζ j) := by
    conv_lhs => rw [← b.sum_repr ξ, ← b.sum_repr ζ]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      ring)
  rw [h]
  simp only [ContinuousAlternatingMap.sum_apply, _root_.sum_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [← hA]
    rfl

end Components

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A form read in the chart at a point has there its own value. -/
theorem formInChartB_self {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] V) (x : M)
    (v : Fin k → EuclideanSpace ℝ (Fin 3)) :
    Manifold.formInChartB (𝓡 3) x η (extChartAt (𝓡 3) x x) v = η x v := by
  unfold Manifold.formInChartB
  rw [extChartAt_to_inv]
  exact congrArg (η x) (funext fun j =>
    tangentCoordChange_self (v := v j) (mem_extChartAt_source (I := 𝓡 3) x))

omit [IsManifold (𝓡 3) ∞ M] in
/-- A form that extends continuously to the directions tends to the value of the extension at the
direction `u` as the second point tends to the first from that direction. -/
theorem tendsto_polarExtension {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x₀ : M}
    {U : Set M} (hU : IsOpen U) {F A : PolarSpace → PolarSpace [⋀^Fin 2]→L[ℝ] V}
    (hF : ContinuousOn F {q | q ∈ chartPairDomain x₀ U ∧ 0 ≤ q.2.1})
    (h : ∀ q ∈ chartPairDomain x₀ U, 0 < q.2.1 → F q = A q) {z u : EuclideanSpace ℝ (Fin 3)}
    (hz : (z, 0, u) ∈ chartPairDomain x₀ U) :
    Tendsto (fun r => A (z, r, u)) (𝓝[>] 0) (𝓝 (F (z, 0, u))) := by
  let c : ℝ → PolarSpace := fun r => (z, r, u)
  have hc : Continuous c := by fun_prop
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), c r ∈ chartPairDomain x₀ U ∧ 0 < r := by
    filter_upwards [nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds
      ((isOpen_chartPairDomain x₀ hU).mem_nhds hz)), self_mem_nhdsWithin] with r h1 h2 using
      ⟨h1, h2⟩
  exact ((hF _ ⟨hz, le_rfl⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, hpos.mono fun r hr =>
      ⟨hr.1, hr.2.le⟩⟩)).congr' (hpos.mono fun r hr => h _ hr.1 hr.2)

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The extension to the directions is unique.** -/
theorem eq_of_polarExtension {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x₀ : M}
    {U : Set M} (hU : IsOpen U) {F F' : PolarSpace → PolarSpace [⋀^Fin 2]→L[ℝ] V}
    (hF : ContinuousOn F {q | q ∈ chartPairDomain x₀ U ∧ 0 ≤ q.2.1})
    (hF' : ContinuousOn F' {q | q ∈ chartPairDomain x₀ U ∧ 0 ≤ q.2.1})
    (h : ∀ q ∈ chartPairDomain x₀ U, 0 < q.2.1 → F q = F' q) {z u : EuclideanSpace ℝ (Fin 3)}
    (hz : (z, 0, u) ∈ chartPairDomain x₀ U) : F (z, 0, u) = F' (z, 0, u) :=
  tendsto_nhds_unique (tendsto_polarExtension hU hF h hz)
    (tendsto_polarExtension hU hF' (fun _ _ _ => rfl) hz)

variable {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The real form on the nonzero tangent vectors by which the inner product is multiplied in the
boundary value of a polar kernel, in the chart at `x₀`. -/
def polarSingularForm (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i p => τ p (EuclideanSpace.single i 1)) univ) (x₀ : M)
    (q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ :=
  (-angularForm (fun q : PolarSpace => Manifold.framedDirection x₀ τ (q.1, q.2.2))
    (polarConnection hτ x₀) (q.1, 0, q.2)).compContinuousLinearMap
      (.prodMap (.id ℝ (EuclideanSpace ℝ (Fin 3))) (.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3))))

/-- The real form is smooth. -/
theorem contDiffOn_polarSingularForm (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i p => τ p (EuclideanSpace.single i 1)) univ) (x₀ : M) :
    ContDiffOn ℝ ∞ (polarSingularForm hτ x₀)
      {q | q.1 ∈ (extChartAt (𝓡 3) x₀).target ∧ q.2 ≠ 0} := by
  intro q hq
  let J : E₃ × E₃ →L[ℝ] PolarSpace := .prodMap (.id ℝ E₃) (.inr ℝ ℝ E₃)
  have h : ContDiffAt ℝ ∞ (angularForm
      (fun q : PolarSpace => Manifold.framedDirection x₀ τ (q.1, q.2.2)) (polarConnection hτ x₀))
      (J q) :=
    contDiffAt_angularForm (contDiffAt_polarDirection hτ x₀ hq.1)
      (contDiffAt_polarConnection hτ x₀ hq.1) (polarDirection_ne_zero x₀ hq.1 hq.2)
  exact ((ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (F := ℝ) (ι := Fin 2)
    J).contDiff.contDiffAt.comp q (h.comp q J.contDiff.contDiffAt).neg).contDiffWithinAt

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

/-- **The extension of a polar kernel to the directions.** -/
theorem exists_polarExtension (hL : IsPolarKernel Θ B τ hτ L₀ ρ₀)
    (heq : ∀ p q, P.proj p ≠ P.proj q → L p q = L₀ p q) (x₀ : M) {U : Set M} {s : M → P.E}
    (hs : IsParallelSection Θ U s) :
    ContDiffOn ℝ ∞ (Manifold.formInChartB (𝓡 3) x₀ fun x => ρ₀ (s x))
        ((extChartAt (𝓡 3) x₀).target ∩ (extChartAt (𝓡 3) x₀).symm ⁻¹' U) ∧
      ∃ F : PolarSpace → PolarSpace [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ),
        ContDiffOn ℝ ∞ F (chartPairDomain x₀ U) ∧
        (∀ q ∈ chartPairDomain x₀ U, 0 < q.2.1 →
          F q = Manifold.polarPullback x₀ (kernelSectionForm L s s) q) ∧
        ∀ z u, (z, 0, u) ∈ chartPairDomain x₀ U →
          ∀ (v w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
            F (z, 0, u) ![(v.1, 0, v.2), (w.1, 0, w.2)] ξ ζ =
              polarSingularForm hτ x₀ (z, u) ![v, w] * B ξ ζ +
                Manifold.formInChartB (𝓡 3) x₀ (fun x => ρ₀ (s x)) z ![v.1, w.1] ξ ζ := by
  let σ : E₃ → E₃ [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
    Manifold.formInChartB (𝓡 3) x₀ fun x => ρ₀ (s x)
  choose f hf hpos hzero using hL.boundary x₀ U s hs
  have hface : ∀ z u, (z, 0, u) ∈ chartPairDomain x₀ U → ∀ (v w : E₃ × E₃) (ξ ζ : E),
      f ξ ζ (z, 0, u) ![(v.1, 0, v.2), (w.1, 0, w.2)] =
        polarSingularForm hτ x₀ (z, u) ![v, w] * B ξ ζ + σ z ![v.1, w.1] ξ ζ := by
    intro z u hq v w ξ ζ
    rw [hzero ξ ζ _ hq rfl _ _ rfl rfl]
    have h1 : polarSingularForm hτ x₀ (z, u) ![v, w] =
        -angularForm (fun q : PolarSpace => Manifold.framedDirection x₀ τ (q.1, q.2.2))
          (polarConnection hτ x₀) (z, 0, u) ![(v.1, 0, v.2), (w.1, 0, w.2)] :=
      congrArg (-angularForm (fun q : PolarSpace => Manifold.framedDirection x₀ τ (q.1, q.2.2))
        (polarConnection hτ x₀) (z, 0, u)) (funext fun i => by fin_cases i <;> rfl)
    have h2 : σ z ![v.1, w.1] = ρ₀ (s (chartPair x₀ (z, 0, u)).1)
        ![tangentCoordChange (𝓡 3) x₀ (chartPair x₀ (z, 0, u)).1 (chartPair x₀ (z, 0, u)).1 v.1,
          tangentCoordChange (𝓡 3) x₀ (chartPair x₀ (z, 0, u)).1 (chartPair x₀ (z, 0, u)).1 w.1] :=
      congrArg (ρ₀ (s (chartPair x₀ (z, 0, u)).1)) (funext fun i => by fin_cases i <;> rfl)
    rw [h1, h2]
    ring
  obtain ⟨F, hF, hFA⟩ := exists_contDiffOn_of_components hf
  refine ⟨?_, F, hF, fun q hq h => ?_, fun z u hq v w ξ ζ => ?_⟩
  · -- the diagonal part is read off at a fixed direction
    obtain ⟨u, hu⟩ := exists_ne (0 : E₃)
    have hmem : ∀ z ∈ (extChartAt (𝓡 3) x₀).target ∩ (extChartAt (𝓡 3) x₀).symm ⁻¹' U,
        ((z, 0, u) : PolarSpace) ∈ chartPairDomain x₀ U := fun z hz => by
      simpa [chartPairDomain, chartPair, Manifold.polarMap, hu] using hz
    have hpull : ∀ ξ ζ : E, ContDiffOn ℝ ∞ (fun z : E₃ =>
        (f ξ ζ (z, 0, u)).compContinuousLinearMap (.inl ℝ E₃ (ℝ × E₃)) -
          B ξ ζ • (polarSingularForm hτ x₀ (z, u)).compContinuousLinearMap (.inl ℝ E₃ E₃))
        ((extChartAt (𝓡 3) x₀).target ∩ (extChartAt (𝓡 3) x₀).symm ⁻¹' U) := fun ξ ζ =>
      ((ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (F := ℝ) (ι := Fin 2)
        (.inl ℝ E₃ (ℝ × E₃))).contDiff.comp_contDiffOn ((hf ξ ζ).comp (by fun_prop) hmem)).sub
        (((ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (F := ℝ) (ι := Fin 2)
          (.inl ℝ E₃ E₃)).contDiff.comp_contDiffOn ((contDiffOn_polarSingularForm hτ x₀).comp
            (by fun_prop) fun z hz => ⟨hz.1, hu⟩)).const_smul (B ξ ζ))
    obtain ⟨F', hF', hFA'⟩ := exists_contDiffOn_of_components hpull
    refine hF'.congr fun z hz => ContinuousAlternatingMap.ext fun v =>
      (hFA' z v _ fun ξ ζ => ?_).symm
    have hv : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
    have h1 := hface z u (hmem z hz) (v 0, 0) (v 1, 0) ξ ζ
    have h2 : ((f ξ ζ (z, 0, u)).compContinuousLinearMap (.inl ℝ E₃ (ℝ × E₃)) -
          B ξ ζ • (polarSingularForm hτ x₀ (z, u)).compContinuousLinearMap (.inl ℝ E₃ E₃)) v =
        f ξ ζ (z, 0, u) ![(v 0, 0, 0), (v 1, 0, 0)] -
          B ξ ζ * polarSingularForm hτ x₀ (z, u) ![(v 0, 0), (v 1, 0)] :=
      congrArg₂ (fun a b => f ξ ζ (z, 0, u) a - B ξ ζ * polarSingularForm hτ x₀ (z, u) b)
        (funext fun i => by fin_cases i <;> rfl) (funext fun i => by fin_cases i <;> rfl)
    rw [h2, h1, ← hv]
    show _ = σ z v ξ ζ
    ring
  · refine ContinuousAlternatingMap.ext fun v => hFA q v _ fun ξ ζ => ?_
    rw [hpos ξ ζ q hq h, pullback_chartPair_eq hq.1 hq.2.1]
    have hLq : kernelSectionForm L s s
        ((extChartAt ((𝓡 3).prod (𝓡 3)) (x₀, x₀)).symm (Manifold.polarMap q)) =
        kernelSectionForm L₀ s s
          ((extChartAt ((𝓡 3).prod (𝓡 3)) (x₀, x₀)).symm (Manifold.polarMap q)) := by
      rw [extChartAt_prod]
      refine heq _ _ ?_
      show P.proj (s (chartPair x₀ q).1) ≠ P.proj (s (chartPair x₀ q).2)
      rw [(hs.2.2 _ hq.2.2.1).1, (hs.2.2 _ hq.2.2.2.1).1]
      exact chartPair_ne hq h.ne'
    exact (congrArg (fun A : (E₃ × E₃) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) => A _ ξ ζ) hLq).symm
  · rw [hFA _ _ (polarSingularForm hτ x₀ (z, u) ![v, w] • B.toContinuousBilinearMap +
      σ z ![v.1, w.1]) fun ξ ζ => hface z u hq v w ξ ζ]
    rfl

end StatementNotions.AxelrodSinger

end
