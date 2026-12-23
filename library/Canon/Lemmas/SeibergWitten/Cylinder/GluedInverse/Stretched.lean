/-
The operators at glued configurations on stretched manifolds.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.GluedInverse.Neck
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch.SobolevBound

/-!
# The inverse at glued configurations on stretched manifolds

On the stretched frames of a collar let the cut-offs of the glueing have squares with sum one,
derivatives tending to zero and be, near every compact set of the manifold with ends, eventually
one.  If the reference is the constant spinor on the middle of the collar, the glued configuration
decays and the operator of the ends is bounded below, then for all long necks the operators at the
glued configurations are bijective with one bound.

## Main results

* `SeibergWitten.Cylinder.IsCollar.eventually_bijective_glued`: the uniform inverse.
-/

open scoped Manifold ContDiff ENNReal Topology Quaternion
open Set Filter Manifold Quaternion MeasureTheory Module

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- A common size of the errors which meets the three conditions of a long neck. -/
private theorem exists_small {P Q t : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (ht : 0 < t) :
    ∃ ε > 0, ε ≤ 1 ∧ Q * ε ≤ t ∧ P * (ε + 2 * ε) ≤ 1 := by
  refine ⟨min (min 1 (t / (Q + 1))) (1 / (3 * P + 1)), by positivity,
    (min_le_left _ _).trans (min_le_left _ _), ?_, ?_⟩
  · calc Q * _ ≤ (Q + 1) * (t / (Q + 1)) := mul_le_mul (by linarith)
          ((min_le_left _ _).trans (min_le_right _ _)) (by positivity) (by linarith)
      _ = t := mul_div_cancel₀ _ (by positivity)
  · calc P * _ = 3 * P * min (min 1 (t / (Q + 1))) (1 / (3 * P + 1)) := by ring
      _ ≤ (3 * P + 1) * (1 / (3 * P + 1)) :=
        mul_le_mul (by linarith) (min_le_right _ _) (by positivity) (by positivity)
      _ = 1 := mul_div_cancel₀ _ (by positivity)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N]
  {e e₀ : Fin 3 → (x : M) → TangentSpace I x} {he₀ : IsLocalFrameOn I E ∞ e₀ univ}
  {u₀ : (x : M) → TangentSpace I x} {U : Set M} {τ : M → ℝ}
  {e' : Fin 3 → (x : N) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [MeasurableSpace N] [BorelSpace N] [IsManifold I ∞ N] in
/-- The support of the cut-off of the neck lies in the middle half of the collar and avoids the
image of a set near which the cut-off of the ends is one. -/
private theorem mem_middle_of_mem_tsupport (hU : IsCollar he₀ u₀ U τ)
    {j : OpenPartialHomeomorph N M} {δ : ℝ} {χ : N → ℝ} {χ' ψ : M → ℝ}
    (hχ : IsSharedCutoff e j δ χ χ')
    (hψ : IsSharedCutoff e (OpenPartialHomeomorph.ofSet U hU.isOpen) δ ψ ψ)
    (hsum : ∀ y, χ' y ^ 2 + ψ y ^ 2 = 1) (hfar : ∀ y, (y ∈ U → 1 / 4 ≤ |τ y|) → χ' y = 1)
    {K : Set N} (hK : ∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1) {y : M} (hy : y ∈ tsupport ψ) :
    y ∈ U ∧ |τ y| ≤ 1 / 4 ∧ (y ∈ j.target → j.symm y ∉ K) := by
  have hyU : y ∈ U := hψ.tsupport_subset hy
  have hoff : ¬ ∀ᶠ z in 𝓝 y, χ' z = 1 := fun h => (notMem_tsupport_iff_eventuallyEq.2 (by
    filter_upwards [h] with z hz
    have h1 := hsum z
    rw [hz, one_pow, add_eq_left] at h1
    exact pow_eq_zero_iff two_ne_zero |>.1 h1)) hy
  refine ⟨hyU, le_of_not_gt fun hlt => hoff ?_, fun hyt hyK => hoff ?_⟩
  · filter_upwards [((hU.contMDiffOn.continuousOn.continuousAt
      (hU.isOpen.mem_nhds hyU)).abs.eventually_const_lt hlt)] with z hz
    exact hfar z fun _ => hz.le
  · filter_upwards [j.open_target.mem_nhds hyt,
      ((j.continuousAt_symm hyt).tendsto.eventually (hK _ hyK))] with z hzt hz
    rw [← hχ.apply_symm hzt, hz]

variable [CompactSpace M] [BoundarylessManifold I N] [T2Space N] [SigmaCompactSpace N]
  {he' : IsLocalFrameOn I E ∞ e' univ} {u' : (x : N) → TangentSpace I x}

/-- **The uniform inverse on stretched manifolds**: for all long necks every operator given by
the pointwise formula at the glued configuration is bijective, with the bound
`4 (a + neckConstant s b)`. -/
theorem IsCollar.eventually_bijective_glued (hU : IsCollar he₀ u₀ U τ) (hE : finrank ℝ E = 3)
    {α : Type*} {l : Filter α} {ρ : α → ℝ → ℝ} (hρ : ∀ n, IsNeckProfile (ρ n))
    {u : α → (x : M) → TangentSpace I x}
    (hu : ∀ n, ContMDiff I I.tangent ∞ (fun x => (⟨x, u n x⟩ : TangentBundle I M)) ∧
      ∀ x, u n x ≠ 0)
    {j : α → OpenPartialHomeomorph N M} {δ : α → ℝ} {χ : α → N → ℝ} {χ' ψ : α → M → ℝ}
    (hj : ∀ n, IsFrameIdentification e' (stretchFrame U τ (ρ n) e₀) (j n))
    (hχ : ∀ n, IsSharedCutoff (stretchFrame U τ (ρ n) e₀) (j n) (δ n) (χ n) (χ' n))
    (hdir : ∀ n, ∀ x ∈ (j n).source, direction he' u' x =
      direction (hU.isLocalFrameOn_stretchFrame (hρ n)) (u n) (j n x))
    (hψ : ∀ n, IsSharedCutoff (stretchFrame U τ (ρ n) e₀)
      (OpenPartialHomeomorph.ofSet U hU.isOpen) (δ n) (ψ n) (ψ n))
    (hsum : ∀ n y, χ' n y ^ 2 + ψ n y ^ 2 = 1)
    (hfar : ∀ n y, (y ∈ U → 1 / 4 ≤ |τ y|) → χ' n y = 1)
    (hone : ∀ K, IsCompact K → ∀ᶠ n in l, ∀ x ∈ K, χ n =ᶠ[𝓝 x] fun _ => 1)
    (hδ : Tendsto δ l (𝓝 0))
    (hpar : ∀ n, IsParallelRegion (hU.isLocalFrameOn_stretchFrame (hρ n)) (u n) U) {b : ℝ}
    (hb : ∀ x ∈ U, ∀ i k m, |structureFunction he₀ i k m x| ≤ b) {s : ℝ} (hs : s ≠ 0)
    {R : ∀ n, Configuration (hU.isLocalFrameOn_stretchFrame (hρ n))}
    (hR : ∀ n, ∀ᵐ y ∂frameVolume (stretchFrame U τ (ρ n) e₀),
      y ∈ U → |τ y| ≤ 1 / 4 → ((R n).1 y).1 = ((s : ℍ[ℝ]), 0))
    {d : Configuration he'}
    (hd : ∀ ε > 0, ∃ K, IsCompact K ∧
      ∀ᵐ x ∂frameVolume e', x ∉ K → ‖(d.1 x).1‖ ≤ ε)
    {c : ∀ n, Configuration (hU.isLocalFrameOn_stretchFrame (hρ n))}
    (hc : ∀ n, IsGlued (j n) (χ' n) (R n) d (c n)) {c' : N → C₇}
    (hc' : ∀ n, ∀ᵐ x ∂frameVolume e', x ∈ (j n).source →
      c' x = ((R n).1 (j n x)).1 + (d.1 x).1)
    {T' : ↥(frameSobolevJets V₈ he') →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    (hT' : ∀ J, T' J =ᵐ[frameVolume e']
      fun x => tripleEquiv (linearizationSymbol he' u' x (c' x).1 (c' x).2 (J.1 x)))
    {a : ℝ} (ha : 0 ≤ a) (hbound : ∀ J, ‖J‖ ≤ a * ‖T' J‖) :
    ∀ᶠ n in l, ∀ T : ↥(frameSobolevJets V₈ (hU.isLocalFrameOn_stretchFrame (hρ n))) →L[ℝ]
        Lp TripleSpace 2 (frameVolume (stretchFrame U τ (ρ n) e₀)),
      (∀ J, T J =ᵐ[frameVolume (stretchFrame U τ (ρ n) e₀)] fun y => tripleEquiv
        (linearizationSymbol (hU.isLocalFrameOn_stretchFrame (hρ n)) (u n) y
          ((c n).1 y).1.1 ((c n).1 y).1.2 (J.1 y))) →
      Function.Bijective T ∧ ∀ J, ‖J‖ ≤ 4 * (a + neckConstant s b) * ‖T J‖ := by
  set κ := ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖
  have hκ : 0 ≤ κ := ContinuousLinearMap.opNorm_nonneg _
  set P := 4 * (a + neckConstant s b) * cutConstant * κ
  have hP : 0 ≤ P :=
    mul_nonneg (mul_nonneg (by linarith [neckConstant_nonneg s b]) cutConstant_nonneg) hκ
  obtain ⟨ε, hε, hε1, hεs, hεP⟩ := exists_small hP cutConstant_nonneg
    (show 0 < |s| / 4 by positivity)
  obtain ⟨K, hK, hdK⟩ := hd ε hε
  obtain ⟨S, -, hS⟩ := hU.exists_eLpNorm_four_le_stretchFrame (V := C₇) hE
  filter_upwards [hone K hK, hδ.eventually (ge_mem_nhds hε)] with n hn hδn T hT
  set f := fun y => ((c n).1 y).1
  have hf : MemLp f 4 (frameVolume (stretchFrame U τ (ρ n) e₀)) :=
    ⟨continuous_fst.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (c n).1),
      (hS _ (hρ n) (c n)).trans_lt ENNReal.ofReal_lt_top⟩
  have hend : ∀ᵐ x ∂frameVolume e', χ n x ≠ 0 → |1 - χ n x| * ‖(d.1 x).1‖ ≤ 2 * ε := by
    filter_upwards [hdK] with x hx _
    by_cases hxK : x ∈ K
    · rw [(hn x hxK).self_of_nhds, sub_self, abs_zero, zero_mul]
      linarith
    · have h1 := abs_le.1 ((hχ n).abs_le_left x)
      exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (hx hxK) (norm_nonneg _) zero_le_two
  have hneck : ∀ᵐ y ∂frameVolume (stretchFrame U τ (ρ n) e₀),
      y ∈ tsupport (ψ n) → ‖hf.toLp f y - ((s : ℍ[ℝ]), 0)‖ ≤ ε := by
    filter_upwards [hf.coeFn_toLp, hc n, hR n,
      (hj n).symm.ae_eq_comp (show (fun x => x ∉ K → ‖(d.1 x).1‖ ≤ ε) =ᵐ[frameVolume e']
        fun _ => True from hdK.mono fun x hx => eq_true hx)] with y hy hcy hRy hdy hyψ
    obtain ⟨hyU, hyτ, hyK⟩ :=
      mem_middle_of_mem_tsupport hU (hχ n) (hψ n) (hsum n) (hfar n) hn hyψ
    rw [hy, show f y = ((R n).1 y).1 + χ' n y • (d.1 ((j n).symm y)).1 by simp [f, hcy],
      hRy hyU hyτ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    by_cases hyt : y ∈ (j n).target
    · exact (mul_le_mul ((hχ n).abs_le y) (of_eq_true (hdy hyt) (hyK hyt)) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul ε)
    · rw [(hχ n).eq_zero' hyt, abs_zero, zero_mul]
      exact hε.le
  have hT'' : ∀ J, T J =ᵐ[frameVolume (stretchFrame U τ (ρ n) e₀)] fun y => tripleEquiv
      (linearizationSymbol (hU.isLocalFrameOn_stretchFrame (hρ n)) (u n) y
        (hf.toLp f y).1 (hf.toLp f y).2 (J.1 y)) := fun J => by
    filter_upwards [hT J, hf.coeFn_toLp] with y h1 h2
    rw [h1, h2]
  refine bijective_linearization_of_pieces hE (hu n) (hf.toLp f) (by linarith : 0 ≤ 2 * ε) ha
    (neckConstant_nonneg s b)
    (isModelPiece_glued (hj n) (hχ n) (hχ n) (hdir n) (hc n) hend hf.coeFn_toLp (hc' n) hT' hbound)
    (isModelPiece_parallel (hu n) hT'' (hpar n) (hψ n).contMDiff (hψ n).abs_le (hψ n).nonneg
      (hψ n).abs_frameDeriv_le (hψ n).tsupport_subset (fun x hx i k m => by
        rw [hU.structureFunction_stretchFrame (hρ n)]
        exact hb x hx i k m) hs hε1 hεs hneck (by linarith))
    (fun y => by rw [← sq, ← sq]; exact hsum n y) hT'' (hδn.trans hε1) ?_
  calc 4 * (a + neckConstant s b) * (cutConstant * (δ n + 2 * ε) * κ) = P * (δ n + 2 * ε) := by ring
    _ ≤ P * (ε + 2 * ε) := mul_le_mul_of_nonneg_left (by linarith) hP
    _ ≤ 1 := hεP

end SeibergWitten.Cylinder
