/-
The linearised monopole operator is bounded below on triples supported in a neck.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.Splitting
import Canon.Lemmas.SeibergWitten.Cylinder.EndEstimate
import Canon.Lemmas.SeibergWitten.Cylinder.ParallelEstimate

/-!
# The neck

Over a region of parallel direction, such as one flat up to a rotation, the linearised operator
at a configuration near the constant spinor `s` bounds the value of triples with compact support
there below, with a constant which depends on `s` and the distance alone.  So the neck of a long
cylinder, seen through a cut-off supported in its collar, has no small eigenvalues.

## Main results

* `SeibergWitten.Cylinder.mul_norm_tripleIncl_le_of_parallel`: the bound from below.
* `SeibergWitten.Cylinder.IsCutPair.cut_mem_supportedJets`: triples cut off are supported in the
  support of the cut-off.
-/

open scoped Manifold ContDiff ENNReal Topology Quaternion RealInnerProductSpace
open Set Filter Manifold Quaternion MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

/-- **The operator is bounded below in a region of parallel direction** near the constant
spinor. -/
theorem mul_norm_tripleIncl_le_of_parallel [T2Space M] [SigmaCompactSpace M]
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {U K : Set M} (hU : IsParallelRegion he u U) (hK : IsCompact K) (hKU : K ⊆ U) {s η : ℝ}
    (hs : MemLp (linearizationField he u fun _ => ((s : ℍ[ℝ]), 0)) ∞ (frameVolume e))
    {c : M → C₇}
    (hc : ∀ᵐ x ∂frameVolume e, x ∈ K → ‖c x - ((s : ℍ[ℝ]), 0)‖ ≤ η)
    {B : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hB : ∀ J, B J =ᵐ[frameVolume e]
      fun x => tripleEquiv (linearizationSymbol he u x (c x).1 (c x).2 (J.1 x)))
    {J : ↥(frameSobolevJets V₈ he)} (hJ : J ∈ supportedJets he K) :
    (|s| / 2 - cutConstant * η) * ‖tripleIncl he J‖ ≤ ‖B J‖ := by
  have h1 := abs_mul_norm_tripleIncl_le_of_parallel hU hs (fun _ _ => rfl) hK hKU hJ
  have h2 : ‖B J - boundedLinearization he u _ hs J‖ ≤ cutConstant * η * ‖tripleIncl he J‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (B J) (boundedLinearization he u _ hs J), hB J,
      coeFn_boundedLinearization hs J, coeFn_tripleIncl he J, hc,
      (show ∀ᵐ x ∂frameVolume e, x ∉ K → J.1 x = 0 from hJ)] with x hx hxB hxS hxv hxc hx0
    rw [hx, Pi.sub_apply, hxB, hxS, hxv]
    by_cases hxK : x ∈ K
    · have h := norm_symbol_cut_le (he := he) (he' := he) (u := u) (u' := u)
        (IsFrameIdentification.ofSet (e := e) hU.isOpen) hu (fun _ _ => rfl) (hKU hxK)
        (c x) ((s : ℍ[ℝ]), 0) 1 0 (J.1 x)
      simp only [one_smul, Pi.zero_apply, zero_smul, add_zero, norm_zero, zero_add, abs_one,
        one_mul, OpenPartialHomeomorph.ofSet_apply, id_eq] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hxc hxK) cutConstant_nonneg) (norm_nonneg _))
    · have hz : ∀ p : C₇, linearizationSymbol he u x p.1 p.2 (0 : V₈ × (Fin 3 → V₈)) = 0 :=
        fun p => by
        have := linearizationSymbol_smul he u x p.1 p.2 0 (0 : V₈ × (Fin 3 → V₈))
        rwa [zero_smul, zero_smul] at this
      rw [hx0 hxK, hz (c x), hz ((s : ℍ[ℝ]), 0)]
      simp
  nlinarith [norm_le_norm_add_norm_sub' (boundedLinearization he u _ hs J) (B J),
    norm_sub_rev (B J) (boundedLinearization he u _ hs J)]

/-- Triples cut off vanish outside the support of the cut-off. -/
theorem IsCutPair.cut_mem_supportedJets {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I N]
    {e' : Fin 3 → (x : N) → TangentSpace I x} {he' : IsLocalFrameOn I E ∞ e' univ}
    {j : OpenPartialHomeomorph N M} {δ : ℝ} {χ : N → ℝ} {χ' : M → ℝ}
    {cut : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he')}
    {glue : ↥(frameSobolevJets V₈ he') →L[ℝ] ↥(frameSobolevJets V₈ he)}
    {cutH : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    {glueH : Lp TripleSpace 2 (frameVolume e') →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (P : IsCutPair he he' j δ χ χ' cut glue cutH glueH) (J : ↥(frameSobolevJets V₈ he)) :
    cut J ∈ supportedJets he' (tsupport χ) := by
  filter_upwards [P.coeFn_cut J] with x hx hxt
  rw [hx]
  simp [image_eq_zero_of_notMem_tsupport hxt, frameDeriv_eq_zero_of_notMem_tsupport e' _ hxt]
  rfl

end SeibergWitten.Cylinder
