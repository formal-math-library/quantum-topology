/-
The sign of a configuration glued from pieces with ends.
-/
import Canon.Lemmas.Analysis.LongNeck.GluedEssential
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.NeckBound
import Canon.Lemmas.SeibergWitten.Cylinder.EndOperator
import Canon.Lemmas.SeibergWitten.Cylinder.GluedSign.Comparison

/-!
# The sign rule on manifolds with ends

Manifolds, closed or with ends, with longer and longer necks are identified with fixed pieces
away from the middle of the necks.  Along paths of configurations and of fields of order zero the
operators of the pieces have a gap and are invertible at the ends of the paths; the configurations
are close and the fields agree where the cut-offs live; on the middle of the necks the operators
are bounded below.  For long necks the parity of the flow on the manifold is the product of the
parities of the pieces.  No windows are assumed, and no uniform gap of the glued operators.

## Main results

* `SeibergWitten.Cylinder.exists_isNeckComparison_perturbed`: the comparison.
* `SeibergWitten.Cylinder.mul_norm_tripleIncl_le_perturbed`: the bound on a neck.
* `SeibergWitten.Cylinder.eventually_segmentFlow_glued_endPieces`: the flows add.
* `SeibergWitten.Cylinder.eventually_negOnePow_segmentFlow_glued_endPieces`: the signs multiply.
-/

open scoped Manifold ContDiff ENNReal Topology Quaternion RealInnerProductSpace
open Set Filter Manifold Quaternion MeasureTheory Module

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- Bounded terms of order zero keep a comparison. -/
private theorem isNeckComparison_add {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {j T : X →L[ℝ] W} {ι : Type*} [Fintype ι]
    {Z Q : ι → Type*} [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
    [∀ i, NormedAddCommGroup (Q i)] [∀ i, InnerProductSpace ℝ (Q i)]
    {k t : ∀ i, Z i →L[ℝ] Q i} {glue : ∀ i, Z i →ₗ[ℝ] X} {cut : ∀ i, X →ₗ[ℝ] Z i}
    {glueH : ∀ i, Q i →ₗ[ℝ] W} {cutH : ∀ i, W →ₗ[ℝ] Q i} {neck : X →ₗ[ℝ] X}
    {neckH : W →ₗ[ℝ] W} {e : ℝ}
    (h : LongNeck.IsNeckComparison j T (fun i => (k i : Z i →ₗ[ℝ] Q i))
      (fun i => (t i : Z i →ₗ[ℝ] Q i)) glue cut glueH cutH neck neckH e)
    (P : W →L[ℝ] W) (P' : ∀ i, Q i →L[ℝ] Q i)
    (hglue : ∀ i f, glueH i (P' i f) = P (glueH i f))
    (hcut : ∀ i F, cutH i (P F) = P' i (cutH i F)) (hneck : ∀ F, neckH (P F) = P (neckH F)) :
    LongNeck.IsNeckComparison j (T + P ∘L j) (fun i => (k i : Z i →ₗ[ℝ] Q i))
      (fun i => ((t i + P' i ∘L k i : Z i →L[ℝ] Q i) : Z i →ₗ[ℝ] Q i)) glue cut glueH cutH neck
      neckH e :=
  h.add_comp P (fun i => (P' i : Q i →ₗ[ℝ] Q i)) hglue hcut hneck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- **Cutting off and glueing compare the perturbed operators.** -/
theorem exists_isNeckComparison_perturbed {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] {e : Fin 3 → (x : M) → TangentSpace I x}
    {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x}
    {ι : Type*} [Fintype ι] {N : ι → Type*} [∀ i, TopologicalSpace (N i)]
    [∀ i, ChartedSpace H (N i)] [∀ i, IsManifold I ∞ (N i)] [∀ i, MeasurableSpace (N i)]
    [∀ i, BorelSpace (N i)] [∀ i, BoundarylessManifold I (N i)] [∀ i, SigmaCompactSpace (N i)]
    [∀ i, T2Space (N i)] {e' : ∀ i, Fin 3 → (x : N i) → TangentSpace I x}
    {he' : ∀ i, IsLocalFrameOn I E ∞ (e' i) univ} {u' : ∀ i, (x : N i) → TangentSpace I x}
    {j : ∀ i, OpenPartialHomeomorph (N i) M} {d : ℝ}
    {χ φ : ∀ i, N i → ℝ} {χ' φ' : ι → M → ℝ} {U : Set M} {ψ : M → ℝ}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hu' : ∀ i, ContMDiff I I.tangent ∞ (fun x => (⟨x, u' i x⟩ : TangentBundle I (N i))) ∧
      ∀ x, u' i x ≠ 0)
    (hj : ∀ i, IsFrameIdentification (e' i) e (j i))
    (hdir : ∀ i, ∀ x ∈ (j i).source, direction (he' i) (u' i) x = direction he u (j i x))
    (hU : IsOpen U) (hψ : IsSharedCutoff e (OpenPartialHomeomorph.ofSet U hU) d ψ ψ)
    (hχ : ∀ i, IsSharedCutoff e (j i) d (χ i) (χ' i))
    (hsum : ∀ y, (∑ i, χ' i y ^ 2) + ψ y ^ 2 = 1)
    (hφ : ∀ i, IsSharedCutoff e (j i) d (φ i) (φ' i))
    (hdisj : ∀ i k, i ≠ k → ∀ y, φ' i y * φ' k y = 0) :
    ∃ (glue : ∀ i, ↥(frameSobolevJets V₈ (he' i)) →L[ℝ] ↥(frameSobolevJets V₈ he))
      (cutφ : ∀ i, ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ (he' i)))
      (glueH : ∀ i, Lp TripleSpace 2 (frameVolume (e' i)) →L[ℝ] Lp TripleSpace 2 (frameVolume e))
      (cutHφ : ∀ i, Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume (e' i)))
      (cut : ∀ i, ↥(frameSobolevJets V₈ he) →ₗ[ℝ] ↥(frameSobolevJets V₈ (he' i)))
      (cutH : ∀ i, Lp TripleSpace 2 (frameVolume e) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume (e' i)))
      (neck : ↥(frameSobolevJets V₈ he) →ₗ[ℝ] ↥(frameSobolevJets V₈ he))
      (neckH : Lp TripleSpace 2 (frameVolume e) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e)),
      (∀ i, IsCutPair he (he' i) (j i) d (φ i) (φ' i) (cutφ i) (glue i) (cutHφ i) (glueH i)) ∧
      (∀ J, ∀ᵐ y ∂frameVolume e, y ∉ tsupport ψ → (neck J).1 y = 0) ∧
      ∀ (c : M → C₇) (c' : ∀ i, N i → C₇)
        (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
        (hc' : ∀ i, MemLp (linearizationField (he' i) (u' i) (c' i)) ∞ (frameVolume (e' i)))
        (A : M → TripleSpace →L[ℝ] TripleSpace) (hA : MemLp A ∞ (frameVolume e))
        (A' : ∀ i, N i → TripleSpace →L[ℝ] TripleSpace)
        (hA' : ∀ i, MemLp (A' i) ∞ (frameVolume (e' i))) (η : ℝ), 0 ≤ η →
        (∀ i, ∀ᵐ y ∂frameVolume e, y ∈ (j i).target → (χ' i y ≠ 0 ∨ φ' i y ≠ 0) →
          ‖c' i ((j i).symm y) - c y‖ ≤ η) →
        (∀ i, ∀ᵐ y ∂frameVolume e, y ∈ (j i).target → (χ' i y ≠ 0 ∨ φ' i y ≠ 0) →
          A' i ((j i).symm y) = A y) →
        LongNeck.IsNeckComparison (tripleIncl he)
          (boundedLinearization he u c hc + fieldMulL (frameVolume e) A hA ∘L tripleIncl he)
          (fun i => (tripleIncl (he' i) : _ →ₗ[ℝ] Lp TripleSpace 2 (frameVolume (e' i))))
          (fun i => ((boundedLinearization (he' i) (u' i) (c' i) (hc' i) +
            fieldMulL (frameVolume (e' i)) (A' i) (hA' i) ∘L tripleIncl (he' i) :) :
              _ →ₗ[ℝ] Lp TripleSpace 2 (frameVolume (e' i))))
          (fun i => (glue i : _ →ₗ[ℝ] ↥(frameSobolevJets V₈ he))) cut
          (fun i => (glueH i : _ →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e))) cutH neck neckH
          (cutConstant * (d + η)) := by
  obtain ⟨glue, cutφ, glueH, cutHφ, cut, cutH, neck, neckH, hQ, hsupp, hcomp, hcomm⟩ :=
    exists_isNeckComparison (he := he) (he' := he') hu hu' hj hdir hU hψ hχ hsum hφ hdisj
  refine ⟨glue, cutφ, glueH, cutHφ, cut, cutH, neck, neckH, hQ, hsupp,
    fun c c' hc hc' A hA A' hA' η hη hclose hagree => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hcomm A hA A' hA' hagree
  have hb := fun i => coeFn_boundedLinearization (hc' i)
  exact isNeckComparison_add (t := fun i => boundedLinearization (he' i) (u' i) (c' i) (hc' i))
    (hcomp c c' _ _ η hη (coeFn_boundedLinearization hc) hb hclose)
    (fieldMulL (frameVolume e) A hA) (fun i => fieldMulL (frameVolume (e' i)) (A' i) (hA' i))
    h1 h2 h3

/-- **The bound on a neck** of parallel direction near a constant spinor, where the term of order
zero vanishes. -/
theorem mul_norm_tripleIncl_le_perturbed {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] {e : Fin 3 → (x : M) → TangentSpace I x}
    {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {U K : Set M} (hU : IsParallelRegion he u U) (hK : IsCompact K) (hKU : K ⊆ U) {s η : ℝ}
    (hs : MemLp (linearizationField he u fun _ => ((s : ℍ[ℝ]), 0)) ∞ (frameVolume e))
    {c : M → C₇} (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
    (hclose : ∀ᵐ x ∂frameVolume e, x ∈ K → ‖c x - ((s : ℍ[ℝ]), 0)‖ ≤ η)
    {A : M → TripleSpace →L[ℝ] TripleSpace} (hA : MemLp A ∞ (frameVolume e))
    (hA0 : ∀ᵐ x ∂frameVolume e, x ∈ K → A x = 0) {J : ↥(frameSobolevJets V₈ he)}
    (hJ : J ∈ supportedJets he K) :
    (|s| / 2 - cutConstant * η) * ‖tripleIncl he J‖ ≤
      ‖(boundedLinearization he u c hc + fieldMulL (frameVolume e) A hA ∘L tripleIncl he) J‖ := by
  have h0 : fieldMulL (frameVolume e) A hA (tripleIncl he J) = 0 := by
    refine Lp.ext ?_
    filter_upwards [coeFn_fieldMulL hA (tripleIncl he J), coeFn_tripleIncl he J, hA0,
      Lp.coeFn_zero TripleSpace 2 (frameVolume e),
      show ∀ᵐ x ∂frameVolume e, x ∉ K → J.1 x = 0 from hJ] with x h1 h2 h3 h4 h5
    rw [h1, h4, h2, Pi.zero_apply]
    by_cases hx : x ∈ K
    · rw [h3 hx, _root_.zero_apply]
    · simp [h5 hx]
  rw [_root_.add_apply, ContinuousLinearMap.comp_apply, h0, add_zero]
  exact mul_norm_tripleIncl_le_of_parallel hu hU hK hKU hs hclose (coeFn_boundedLinearization hc)
    hJ

variable
  {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : α → Fin 3 → (x : M) → TangentSpace I x} {he : ∀ n, IsLocalFrameOn I E ∞ (e n) univ}
  {u : α → (x : M) → TangentSpace I x}
  {ι : Type*} [Fintype ι] {N : ι → Type*} [∀ i, TopologicalSpace (N i)]
  [∀ i, ChartedSpace H (N i)] [∀ i, IsManifold I ∞ (N i)] [∀ i, MeasurableSpace (N i)]
  [∀ i, BorelSpace (N i)] [∀ i, BoundarylessManifold I (N i)] [∀ i, SigmaCompactSpace (N i)]
  [∀ i, T2Space (N i)]
  {e' : ∀ i, Fin 3 → (x : N i) → TangentSpace I x}
  {he' : ∀ i, IsLocalFrameOn I E ∞ (e' i) univ} {u' : ∀ i, (x : N i) → TangentSpace I x}
  {j : α → ∀ i, OpenPartialHomeomorph (N i) M} {d η : α → ℝ}
  {χ φ : α → ∀ i, N i → ℝ} {χ' φ' : α → ι → M → ℝ} {U : α → Set M} {ψ : α → M → ℝ}
  {c : α → ℝ → M → C₇} {c' : ℝ → ∀ i, N i → C₇}
  {A : α → ℝ → M → TripleSpace →L[ℝ] TripleSpace}
  {A' : ℝ → ∀ i, N i → TripleSpace →L[ℝ] TripleSpace} {g : ℝ}
  (hu : ∀ n, ContMDiff I I.tangent ∞ (fun x => (⟨x, u n x⟩ : TangentBundle I M)) ∧ ∀ x, u n x ≠ 0)
  (hu' : ∀ i, ContMDiff I I.tangent ∞ (fun x => (⟨x, u' i x⟩ : TangentBundle I (N i))) ∧
    ∀ x, u' i x ≠ 0)
  (hj : ∀ n i, IsFrameIdentification (e' i) (e n) (j n i))
  (hdir : ∀ n i, ∀ x ∈ (j n i).source,
    direction (he' i) (u' i) x = direction (he n) (u n) (j n i x))
  (hU : ∀ n, IsOpen (U n))
  (hψ : ∀ n, IsSharedCutoff (e n) (OpenPartialHomeomorph.ofSet (U n) (hU n)) (d n) (ψ n) (ψ n))
  (hχ : ∀ n i, IsSharedCutoff (e n) (j n i) (d n) (χ n i) (χ' n i))
  (hsum : ∀ n y, (∑ i, χ' n i y ^ 2) + ψ n y ^ 2 = 1)
  (hφ : ∀ n i, IsSharedCutoff (e n) (j n i) (d n) (φ n i) (φ' n i))
  (hdisj : ∀ n i k, i ≠ k → ∀ y, φ' n i y * φ' n k y = 0)
  (hφlim : ∀ i, ∀ᵐ x ∂frameVolume (e' i), Tendsto (fun n => φ n i x) l (𝓝 1))
  (hd0 : ∀ n, 0 ≤ d n) (hη0 : ∀ n, 0 ≤ η n) (hd : Tendsto d l (𝓝 0)) (hη : Tendsto η l (𝓝 0))
  (hc : ∀ n s, MemLp (linearizationField (he n) (u n) (c n s)) ∞ (frameVolume (e n)))
  (hc' : ∀ s i, MemLp (linearizationField (he' i) (u' i) (c' s i)) ∞ (frameVolume (e' i)))
  (hA : ∀ n s, MemLp (A n s) ∞ (frameVolume (e n)))
  (hA' : ∀ s i, MemLp (A' s i) ∞ (frameVolume (e' i)))
  (hclose : ∀ᶠ n in l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ᵐ y ∂frameVolume (e n),
    y ∈ (j n i).target → (χ' n i y ≠ 0 ∨ φ' n i y ≠ 0) →
      ‖c' s i ((j n i).symm y) - c n s y‖ ≤ η n)
  (hagree : ∀ᶠ n in l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ᵐ y ∂frameVolume (e n),
    y ∈ (j n i).target → (χ' n i y ≠ 0 ∨ φ' n i y ≠ 0) → A' s i ((j n i).symm y) = A n s y)
  (hg : 0 < g)
  (hneck : ∀ᶠ n in l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ J : ↥(frameSobolevJets V₈ (he n)),
    (∀ᵐ y ∂frameVolume (e n), y ∉ tsupport (ψ n) → J.1 y = 0) →
      g * ‖tripleIncl (he n) J‖ ≤ ‖(boundedLinearization (he n) (u n) (c n s) (hc n s) +
        fieldMulL (frameVolume (e n)) (A n s) (hA n s) ∘L tripleIncl (he n)) J‖)
  (hcr : ∀ n, ∃ g' > 0, ∀ s ∈ Icc (0 : ℝ) 1, SpectralFlow.GapResolvent (tripleIncl (he n))
    (boundedLinearization (he n) (u n) (c n s) (hc n s) +
      fieldMulL (frameVolume (e n)) (A n s) (hA n s) ∘L tripleIncl (he n)) g')
  (hS : ∀ n, ContinuousOn (fun s => boundedLinearization (he n) (u n) (c n s) (hc n s) +
    fieldMulL (frameVolume (e n)) (A n s) (hA n s) ∘L tripleIncl (he n)) (Icc 0 1))
  (ht : ∀ i, ContinuousOn (fun s => boundedLinearization (he' i) (u' i) (c' s i) (hc' s i) +
    fieldMulL (frameVolume (e' i)) (A' s i) (hA' s i) ∘L tripleIncl (he' i)) (Icc 0 1))
  (htr : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, SpectralFlow.GapResolvent (tripleIncl (he' i))
    (boundedLinearization (he' i) (u' i) (c' s i) (hc' s i) +
      fieldMulL (frameVolume (e' i)) (A' s i) (hA' s i) ∘L tripleIncl (he' i)) g)
  (ht0 : ∀ i, Function.Injective (boundedLinearization (he' i) (u' i) (c' 0 i) (hc' 0 i) +
    fieldMulL (frameVolume (e' i)) (A' 0 i) (hA' 0 i) ∘L tripleIncl (he' i)))
  (ht1 : ∀ i, Function.Injective (boundedLinearization (he' i) (u' i) (c' 1 i) (hc' 1 i) +
    fieldMulL (frameVolume (e' i)) (A' 1 i) (hA' 1 i) ∘L tripleIncl (he' i)))

include hu hu' hj hdir hU hψ hχ hsum hφ hdisj hφlim hd0 hη0 hd hη hclose hagree hg hneck hcr hS ht
  htr ht0 ht1 in
/-- **The flow of a configuration glued from pieces with ends** is that of the pieces. -/
theorem eventually_segmentFlow_glued_endPieces :
    ∀ᶠ n in l, SpectralFlow.segmentFlow (tripleIncl (he n))
        (fun s => boundedLinearization (he n) (u n) (c n s) (hc n s) +
          fieldMulL (frameVolume (e n)) (A n s) (hA n s) ∘L tripleIncl (he n)) 0 1 =
      ∑ i, SpectralFlow.segmentFlow (tripleIncl (he' i))
        (fun s => boundedLinearization (he' i) (u' i) (c' s i) (hc' s i) +
          fieldMulL (frameVolume (e' i)) (A' s i) (hA' s i) ∘L tripleIncl (he' i)) 0 1 := by
  have hcompl := fun n => completeSpace_frameSobolevJets (V := V₈) (he n)
  have hcompl' := fun i => completeSpace_frameSobolevJets (V := V₈) (he' i)
  choose glue cutφ glueH cutHφ cut cutH neck neckH hQ hsupp hcomp using fun n =>
    exists_isNeckComparison_perturbed (he := he n) (he' := he') (hu n) hu' (hj n) (hdir n) (hU n)
      (hψ n) (hχ n) (hsum n) (hφ n) (hdisj n)
  have herr : Tendsto (fun n => cutConstant * (d n + η n)) l (𝓝 0) := by
    simpa using (hd.add hη).const_mul cutConstant
  refine LongNeck.eventually_segmentFlow_glued_of_ends (j := fun n => tripleIncl (he n))
    (k := fun i => tripleIncl (he' i))
    (t := fun s i => boundedLinearization (he' i) (u' i) (c' s i) (hc' s i) +
      fieldMulL (frameVolume (e' i)) (A' s i) (hA' s i) ∘L tripleIncl (he' i))
    (e := fun n => cutConstant * (d n + η n))
    (glue := fun n i => (glue n i : _ →ₗ[ℝ] ↥(frameSobolevJets V₈ (he n)))) (cut := cut)
    (glueH := fun n i => (glueH n i : _ →ₗ[ℝ] Lp TripleSpace 2 (frameVolume (e n))))
    (cutH := cutH) (neck := neck) (neckH := neckH) hg hcr ht htr
    (fun n => mul_nonneg cutConstant_nonneg (add_nonneg (hd0 n) (hη0 n))) herr ?_
    (hneck.mono fun n hn s hs J => hn s hs _ (hsupp n J)) (fun i V _ θ hθ => ?_) hS ht0 ht1
  · filter_upwards [hclose, hagree] with n hn ha s hs
    exact hcomp n (c n s) (c' s) (hc n s) (hc' s) (A n s) (hA n s) (A' s) (hA' s) (η n) (hη0 n)
      (hn s hs) (ha s hs)
  · filter_upwards [eventually_le_norm_glue (fun n => hQ n i) (hφlim i) V hθ] with n hn z hz
    have h := hn z hz
    rw [(hQ n i).symm.tripleIncl_cut] at h
    rcases le_or_gt (1 - θ) 0 with h1 | h1
    · exact (mul_nonpos_of_nonpos_of_nonneg h1 (norm_nonneg _)).trans (norm_nonneg _)
    refine (sq_le_sq₀ (mul_nonneg h1.le (norm_nonneg _)) (norm_nonneg _)).1 ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)).trans h

include hu hu' hj hdir hU hψ hχ hsum hφ hdisj hφlim hd0 hη0 hd hη hclose hagree hg hneck hcr hS ht
  htr ht0 ht1 in
/-- **The sign rule with ends**: the parity on long necks is the product of the signs of the
pieces. -/
theorem eventually_negOnePow_segmentFlow_glued_endPieces :
    ∀ᶠ n in l, (SpectralFlow.segmentFlow (tripleIncl (he n))
        (fun s => boundedLinearization (he n) (u n) (c n s) (hc n s) +
          fieldMulL (frameVolume (e n)) (A n s) (hA n s) ∘L tripleIncl (he n)) 0 1).negOnePow =
      ∏ i, (SpectralFlow.segmentFlow (tripleIncl (he' i))
        (fun s => boundedLinearization (he' i) (u' i) (c' s i) (hc' s i) +
          fieldMulL (frameVolume (e' i)) (A' s i) (hA' s i) ∘L tripleIncl (he' i))
        0 1).negOnePow := by
  filter_upwards [eventually_segmentFlow_glued_endPieces hu hu' hj hdir hU hψ hχ hsum hφ hdisj
    hφlim hd0 hη0 hd hη hc hc' hA hA' hclose hagree hg hneck hcr hS ht htr ht0 ht1] with n hn
  rw [hn, LongNeck.negOnePow_sum]

end SeibergWitten.Cylinder
