/-
Compactness of the zeros of the equations in the slice with bounded harmonic coordinates.
-/
import Canon.Lemmas.SeibergWitten.Compactness.CompactPiece
import Canon.Lemmas.SeibergWitten.Generic.OwnFrame
import Canon.Lemmas.SeibergWitten.Generic.SliceMap

/-!
# The zeros in the slice subconverge

A zero of the equations in the slice whose function vanishes is a monopole with co-closed
one-form.  When the harmonic coordinates of such zeros are bounded and the perturbations converge
in mean square, the zeros are bounded in `L²_1` by the a priori bound, the quadratic part then
subconverges in `L²` and the estimate of the operator of the trivial configuration makes a
subsequence converge in `L²_1`.

## Main results

* `SeibergWitten.isMonopole_of_sliceEquation`: zeros without function are co-closed monopoles.
* `SeibergWitten.exists_subseq_tendsto_slice_zeros`: the zeros subconverge.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold
open Manifold.SobolevEmbedding
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)
private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

/-- A bounded sequence with Cauchy images under an operator which is bounded below modulo a
compact one has a convergent subsequence. -/
theorem exists_subseq_tendsto_of_estimate {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {T : X →L[ℝ] Y} {K : X →L[ℝ] Z} (hK : IsCompactOperator K) {C : ℝ}
    (hC0 : 0 ≤ C) (hest : ∀ x, ‖x‖ ≤ C * (‖T x‖ + ‖K x‖)) {x : ℕ → X} {R : ℝ}
    (hx : ∀ n, ‖x n‖ ≤ R) (hT : CauchySeq fun n => T (x n)) :
    ∃ (φ : ℕ → ℕ) (x₀ : X), StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 x₀) := by
  obtain ⟨B, hB, hKB⟩ := hK.image_closedBall_subset_compact R
  obtain ⟨k, -, φ, hφ, hk⟩ := hB.tendsto_subseq (x := fun n => K (x n)) fun n =>
    hKB ⟨x n, mem_closedBall_zero_iff.2 (hx n), rfl⟩
  refine ⟨φ, ?_⟩
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete (u := x ∘ φ) (by
    have h1 := hT.comp_tendsto hφ.tendsto_atTop
    have h2 := hk.cauchySeq
    rw [Metric.cauchySeq_iff] at h1 h2 ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := h1 (ε / (2 * C + 1)) (by positivity)
    obtain ⟨N₂, hN₂⟩ := h2 (ε / (2 * C + 1)) (by positivity)
    refine ⟨max N₁ N₂, fun m hm n hn => ?_⟩
    have e1 := hN₁ m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
    have e2 := hN₂ m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
    have h := hest (x (φ m) - x (φ n))
    rw [map_sub, map_sub] at h
    simp only [dist_eq_norm, Function.comp_apply] at e1 e2 ⊢
    calc ‖x (φ m) - x (φ n)‖ ≤ C * (ε / (2 * C + 1) + ε / (2 * C + 1)) :=
          h.trans (mul_le_mul_of_nonneg_left (add_le_add e1.le e2.le) hC0)
      _ < ε := by
          rw [← two_mul, ← mul_assoc, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
          nlinarith)
  exact ⟨x₀, hφ, hx₀⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The equations at the jet of a pair are the Seiberg-Witten map and the divergence. -/
theorem sliceEquation_pairJetToTriple (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (K : C₇ × (Fin 3 → C₇)) :
    sliceEquation he u η x (pairJetToTriple K) = pairToTriple (seibergWittenAt he u η x K) +
      (0, 0, -2 * ∑ i, ((K.2 i).2 i + frameDivergence he i x * K.1.2 i)) := by
  have h1 : pairOfJet (pairJetToTriple K) = K := by
    simp [pairOfJet]
  have h2 : functionJet (pairJetToTriple K) = (0 : V₈ × (Fin 3 → V₈)) := by
    simp [functionJet]
    rfl
  have h3 : ∀ (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ), linearizationSymbol he u x ψ a 0 = 0 := fun ψ a =>
    map_zero ({ toFun := linearizationSymbol he u x ψ a
                map_add' := linearizationSymbol_add he u x ψ a
                map_smul' := linearizationSymbol_smul he u x ψ a } :
      (V₈ × (Fin 3 → V₈)) →ₗ[ℝ] V₈)
  rw [sliceEquation, h1, h2, h3]
  simp [linearizationSymbol, linearizationFunction, spinorInner, spinorSMul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {u : (x : M) → TangentSpace I x}

/-- A triple of class `L²_1` whose function vanishes is the pair with function zero. -/
theorem eq_comp_of_function_eq_zero {he : IsLocalFrameOn I E ∞ e univ}
    {p : ↥(frameSobolevJets V₈ he) →L[ℝ] Configuration he}
    (hp : ∀ J, ∀ᵐ x ∂frameVolume e, (p J).1 x = pairOfJet (J.1 x))
    {ι : Configuration he →L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hι : ∀ c, ∀ᵐ x ∂frameVolume e, (ι c).1 x = pairJetToTriple (c.1 x))
    {J : ↥(frameSobolevJets V₈ he)} (hf : ∀ᵐ x ∂frameVolume e, (J.1 x).1.2.2 = 0) :
    J = ι (p J) := by
  refine sub_eq_zero.1 (frameSobolevJets_eq_zero_of_fst_ae_eq_zero he _ ?_)
  filter_upwards [Lp.coeFn_sub J.1 (ι (p J)).1, hι (p J), hp J, hf] with x h1 h2 h3 h4
  rw [Submodule.coe_sub, h1, Pi.sub_apply, h2, h3, Prod.fst_sub]
  simp [pairOfJet, Prod.ext_iff, h4]

/-- **Zeros without function** are monopoles with co-closed one-form. -/
theorem isMonopole_of_sliceEquation {he : IsLocalFrameOn I E ∞ e univ}
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {p : ↥(frameSobolevJets V₈ he) →L[ℝ] Configuration he}
    (hp : ∀ J, ∀ᵐ x ∂frameVolume e, (p J).1 x = pairOfJet (J.1 x))
    {ι : Configuration he →L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hι : ∀ c, ∀ᵐ x ∂frameVolume e, (ι c).1 x = pairJetToTriple (c.1 x))
    {J : ↥(frameSobolevJets V₈ he)} (hf : ∀ᵐ x ∂frameVolume e, (J.1 x).1.2.2 = 0)
    (h0 : ∀ᵐ x ∂frameVolume e, sliceEquation he u η x (J.1 x) = 0) :
    IsMonopole he u η (p J) ∧ ∀ᵐ x ∂frameVolume e,
      ∑ i, ((((p J).1 x).2 i).2 i + frameDivergence he i x * ((p J).1 x).1.2 i) = 0 := by
  rw [eq_comp_of_function_eq_zero hp hι hf] at h0
  constructor <;>
    filter_upwards [hι (p J), h0] with x hx h <;>
    rw [hx, sliceEquation_pairJetToTriple] at h
  · have h1 := congrArg tripleToPair h
    simpa [Prod.ext_iff] using h1
  · simpa using congrArg (fun v : V₈ => v.2.2) h

variable {he : IsLocalFrameOn I E ∞ e univ} {n : ℕ}
  {π : ↥(frameSobolevJets (Fin 3 → ℝ) he) →L[ℝ] (Fin n → ℝ)}

/-- **The zeros subconverge.**  Zeros without function with bounded coordinates, for
perturbations converging in mean square, have a convergent subsequence. -/
theorem exists_subseq_tendsto_slice_zeros (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hπ : ∀ J : ↥(frameSobolevJets (Fin 3 → ℝ) he),
      (∀ᵐ x ∂frameVolume e, ∑ i, ((J.1 x).2 i i + frameDivergence he i x * (J.1 x).1 i) = 0) →
      (∀ᵐ x ∂frameVolume e, ∀ k : Fin 3, (J.1 x).2 (k + 1) (k + 2) - (J.1 x).2 (k + 2) (k + 1)
        - ∑ m, structureFunction he (k + 1) (k + 2) m x * (J.1 x).1 m = 0) →
      π J = 0 → J = 0)
    {P : Configuration he →L[ℝ] ↥(frameSobolevJets (Fin 3 → ℝ) he)}
    (hP : ∀ f, ∀ᵐ x ∂frameVolume e, (P f).1 x = ((f.1 x).1.2, fun i => ((f.1 x).2 i).2))
    {p : ↥(frameSobolevJets V₈ he) →L[ℝ] Configuration he}
    (hp : ∀ J, ∀ᵐ x ∂frameVolume e, (p J).1 x = pairOfJet (J.1 x))
    {J : ℕ → ↥(frameSobolevJets V₈ he)} {η : ℕ → (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {G : ℕ → Lp TripleSpace 2 (frameVolume e)} {G₀ : Lp TripleSpace 2 (frameVolume e)}
    (hG : ∀ m, ⇑(G m) =ᵐ[frameVolume e]
      fun x => tripleEquiv (pairToTriple (seibergWittenAt he u (η m) x 0)))
    (hlim : Tendsto G atTop (𝓝 G₀)) {R : ℝ} (hR : ∀ m, ‖π (P (p (J m)))‖ ≤ R)
    (hf : ∀ m, ∀ᵐ x ∂frameVolume e, ((J m).1 x).1.2.2 = 0)
    (h0 : ∀ m, ∀ᵐ x ∂frameVolume e, sliceEquation he u (η m) x ((J m).1 x) = 0) :
    ∃ (φ : ℕ → ℕ) (J₀ : ↥(frameSobolevJets V₈ he)),
      StrictMono φ ∧ Tendsto (J ∘ φ) atTop (𝓝 J₀) := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  obtain ⟨ι, hι⟩ := exists_jetComp he pairToTriple
  replace hι : ∀ c : Configuration he, ∀ᵐ x ∂frameVolume e,
      (ι c).1 x = pairJetToTriple (c.1 x) := fun c => (hι c).mono fun x hx => hx
  -- the bound
  obtain ⟨B₀, hB₀⟩ := exists_bound_components he hu.1 hu.2
  obtain ⟨BG, hBG⟩ := hlim.norm.bddAbove_range
  set q := tripleToPair.comp (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)
  obtain ⟨C, hC⟩ := exists_bound_configuration_of_coordinates he (e' := fun _ => e)
    (fun _ => he) (u' := fun _ => u) (fun _ => rfl) hπ hP hE
    (fun i j => (contMDiff_frameMatrix he he i j).comp contMDiff_snd) hu.1 hu.2
    (isCompact_singleton (x := (0 : ℝ)))
    (max R (B₀ + 6 * (‖q.compLpL 2 (frameVolume e)‖ * BG) ^ 2))
  have hbd : ∀ m, ‖J m‖ ≤ ‖ι‖ * C := fun m => by
    obtain ⟨hmon, hdiv⟩ := isMonopole_of_sliceEquation hp hι (hf m) (h0 m)
    have hF : ⇑(q.compLpL 2 (frameVolume e) (G m)) =ᵐ[frameVolume e]
        fun x => seibergWittenAt he u (η m) x 0 := by
      filter_upwards [q.coeFn_compLp (G m), hG m] with x h1 h2
      refine h1.trans ?_
      rw [h2]
      simp [q]
    obtain ⟨hm, hle⟩ := hB₀ (η m) _ hF
    have hn : ‖q.compLpL 2 (frameVolume e) (G m)‖ ≤ ‖q.compLpL 2 (frameVolume e)‖ * BG :=
      ((q.compLpL 2 (frameVolume e)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hBG ⟨m, rfl⟩) (norm_nonneg _))
    have hc := hC 0 rfl (η m) hm (hle.trans (le_trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2)
        (by norm_num : (0 : ℝ) ≤ 6))) (le_max_right _ _))) (p (J m)) hmon (p (J m))
      (ae_of_all _ fun x => (transportJet_self he x _).symm) hdiv
      ((hR m).trans (le_max_left _ _))
    rw [eq_comp_of_function_eq_zero hp hι (hf m)]
    exact (ι.le_opNorm _).trans (mul_le_mul_of_nonneg_left hc ι.opNorm_nonneg)
  -- the linear part converges
  obtain ⟨Bs, hB, -⟩ := exists_sliceBilinear hE he hu
  let B : M → V₈ →L[ℝ] V₈ →L[ℝ] TripleSpace := fun x => (sliceField he hu x).comp tripleToPair
  have hBc : Continuous B :=
    (ContinuousLinearMap.precomp (V₈ →L[ℝ] TripleSpace) tripleToPair).continuous.comp
      (sliceField he hu).continuous
  obtain ⟨φ₁, L, hφ₁, hL⟩ := exists_subseq_tendsto_bilin hE he hBc (T := Bs)
    (fun J h => (hB J h).trans (ae_of_all _ fun x => (sliceFieldAt_apply _ _ _).symm)) hbd hbd
  have hT : ∀ m, linearizationL hE he hu 0 (J m) = -G m - Bs (J m) (J m) := fun m => by
    rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, add_comm _ (G m), ← add_assoc]
    have hT₀ : linearizationL hE he hu 0 (J m) =ᵐ[frameVolume e]
        fun x => tripleEquiv (linearizationSymbol he u x 0 0 ((J m).1 x)) := by
      filter_upwards [coeFn_linearizationL hE he hu 0 (J m),
        Lp.coeFn_zero C₇ 4 (frameVolume e)] with x h1 h2
      rw [h1, h2]
      rfl
    refine Lp.ext ((coeFn_add_add (hG m) hT₀ (hB (J m) (J m))).trans ?_)
    filter_upwards [h0 m, Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with x h1 h2
    rw [h2, ← map_add, ← map_add, ← sliceEquation_eq, h1, map_zero]
    rfl
  obtain ⟨C', hC'0, hC'⟩ := (compactResolvent_linearizationL hE he hu 0).exists_norm_le
  obtain ⟨φ₂, J₀, hφ₂, hJ₀⟩ := exists_subseq_tendsto_of_estimate (isCompactOperator_tripleIncl he)
    hC'0 hC' (x := J ∘ φ₁) (fun m => hbd (φ₁ m)) (by
      simp only [Function.comp_apply, hT]
      exact ((hlim.comp hφ₁.tendsto_atTop).neg.sub hL).cauchySeq)
  exact ⟨φ₁ ∘ φ₂, J₀, hφ₁.comp hφ₂, hJ₀⟩

end SeibergWitten

end
