/-
The linearised operators of varying frames, carried to one frame.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.FrameTransport
import Canon.Lemmas.SeibergWitten.Cylinder.EndOperator

/-!
# The operators of varying frames on a fixed space

Let the frames `e'` differ boundedly from `e`.  Carried to the jets and the square integrable
triples of `e`, the linearised operator of a configuration in `e'` is a first order operator
whose principal coefficients are those of the change of frame.  So if the frames tend uniformly
to `e` and the parts of order zero converge uniformly, these operators converge in norm to the
operator in `e`, and they are invertible exactly when the operators in `e'` are.

## Main results

* `SeibergWitten.Cylinder.norm_sub_le_of_coeFn_field`: operators given by close fields are close.
* `SeibergWitten.Cylinder.exists_pulledOperator`: the operator carried to the frame `e`.
* `SeibergWitten.Cylinder.exists_pulledBilin`: a bilinear map carried to the frame `e`.
* `SeibergWitten.Cylinder.tendsto_of_pulledField`: the carried operators converge in norm.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Quaternion Manifold MeasureTheory Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- A matrix near the identity changes jets little. -/
theorem norm_jetMatrix_sub_apply_le {A : Matrix (Fin 3) (Fin 3) ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hA : ∀ i k, |A i k - (1 : Matrix (Fin 3) (Fin 3) ℝ) i k| ≤ δ) (J : V₈ × (Fin 3 → V₈)) :
    ‖jetMatrix A J - J‖ ≤ 3 * δ * ‖J‖ := by
  have hsum : ∀ i, J.2 i = ∑ k, (1 : Matrix (Fin 3) (Fin 3) ℝ) i k • J.2 k := fun i => by
    simp [Matrix.one_apply]
  rw [jetMatrix_apply]
  refine max_le ?_ ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)
  · show ‖J.1 - J.1‖ ≤ _
    rw [sub_self, norm_zero]
    positivity
  show ‖(∑ k, A i k • J.2 k) - J.2 i‖ ≤ _
  rw [hsum i, ← Finset.sum_sub_distrib]
  have h : ∀ k ∈ Finset.univ,
      ‖A i k • J.2 k - (1 : Matrix (Fin 3) (Fin 3) ℝ) i k • J.2 k‖ ≤ δ * ‖J‖ := fun k _ => by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hA i k) ((norm_le_pi_norm _ k).trans (norm_snd_le J)) (norm_nonneg _) hδ
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans (le_of_eq ?_))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

/-- Operators given almost everywhere by fields on jets are as close as the fields. -/
theorem norm_sub_le_of_coeFn_field {P Q : ↥(frameSobolevJets V₈ he) →L[ℝ]
      Lp TripleSpace 2 (frameVolume e)}
    {F G : M → V₈ × (Fin 3 → V₈) → TripleSpace}
    (hP : ∀ J, P J =ᵐ[frameVolume e] fun x => F x (J.1 x))
    (hQ : ∀ J, Q J =ᵐ[frameVolume e] fun x => G x (J.1 x)) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ᵐ x ∂frameVolume e, ∀ v, ‖F x v - G x v‖ ≤ ε * ‖v‖) : ‖P - Q‖ ≤ ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun J =>
    Lp.norm_le_mul_norm_of_ae_le_mul (g := J.1) ?_
  filter_upwards [Lp.coeFn_sub (P J) (Q J), hP J, hQ J, h] with x h1 h2 h3 h4
  rw [sub_apply, h1, Pi.sub_apply, h2, h3]
  exact h4 _

/-- **The carried operators converge in norm**: operators given by the principal part in frames
tending uniformly to `e` and parts of order zero tending uniformly to that of `c₀` in `e`. -/
theorem tendsto_of_pulledField {α : Type*} {l : Filter α} {A : α → M → Matrix (Fin 3) (Fin 3) ℝ}
    {F : α → M → V₈ →L[ℝ] TripleSpace}
    {P : α → ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hP : ∀ n J, P n J =ᵐ[frameVolume e]
      fun x => principalCLM (jetMatrix (A n x) (J.1 x)) + F n x (J.1 x).1)
    {c₀ : M → C₇} (hc₀ : MemLp (linearizationField he u c₀) ∞ (frameVolume e))
    (hA : ∀ ε > 0, ∀ᶠ n in l, ∀ᵐ x ∂frameVolume e, ∀ i k,
      |A n x i k - (1 : Matrix (Fin 3) (Fin 3) ℝ) i k| ≤ ε)
    (hF : ∀ ε > 0, ∀ᶠ n in l, ∀ᵐ x ∂frameVolume e,
      ‖F n x - linearizationField he u c₀ x‖ ≤ ε) :
    Tendsto P l (𝓝 (boundedLinearization he u c₀ hc₀)) := by
  set p := ‖(principalCLM : V₈ × (Fin 3 → V₈) →L[ℝ] TripleSpace)‖
  have hp : 0 ≤ p := ContinuousLinearMap.opNorm_nonneg _
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set δ := ε / (2 * (3 * p + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  filter_upwards [hA δ hδ0, hF δ hδ0] with n h1 h2
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (norm_sub_le_of_coeFn_field
    (F := fun x v => principalCLM (jetMatrix (A n x) v) + F n x v.1) (hP n)
    (G := fun x v => principalCLM v + linearizationField he u c₀ x v.1)
    (fun J => coeFn_boundedLinearization_eq hc₀ J) (ε := (3 * p + 1) * δ) (by positivity) ?_) ?_
  · filter_upwards [h1, h2] with x hx hx' v
    rw [add_sub_add_comm, ← map_sub, ← sub_apply]
    calc ‖principalCLM (jetMatrix (A n x) v - v) +
          (F n x - linearizationField he u c₀ x) v.1‖
        ≤ p * ‖jetMatrix (A n x) v - v‖ + δ * ‖v.1‖ :=
          (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
            (ContinuousLinearMap.le_of_opNorm_le _ hx' _))
      _ ≤ p * (3 * δ * ‖v‖) + δ * ‖v‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (norm_jetMatrix_sub_apply_le hδ0.le hx v) hp)
            (mul_le_mul_of_nonneg_left (norm_fst_le v) hδ0.le)
      _ = (3 * p + 1) * δ * ‖v‖ := by ring
  · calc (3 * p + 1) * δ = ε / 2 := by rw [hδ]; field_simp
      _ < ε := half_lt_self hε

variable [T2Space M] [SigmaCompactSpace M] {e' : Fin 3 → (x : M) → TangentSpace I x}
  {u' : (x : M) → TangentSpace I x} {c : M → C₇}

/-- **The operator of a second frame carried to the first**: it is the principal part in the
changed frame plus the same part of order zero, and it is invertible when that operator is. -/
theorem exists_pulledOperator (he' : IsLocalFrameOn I E ∞ e' univ)
    (hc : MemLp (linearizationField he' u' c) ∞ (frameVolume e')) {R : ℝ} (hR : 0 ≤ R)
    (hA : ∀ x i k, |frameMatrix he e' x i k| ≤ R) (hρ : ∀ x, frameRatio he e' x ≤ R)
    (hA' : ∀ x i k, |frameMatrix he' e x i k| ≤ R) (hρ' : ∀ x, frameRatio he' e x ≤ R) :
    ∃ (Φ : ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ he'))
      (S : Lp TripleSpace 2 (frameVolume e') →L[ℝ] Lp TripleSpace 2 (frameVolume e))
      (P : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)),
      (∀ J, ∀ᵐ x ∂frameVolume e', (Φ J).1 x = jetMatrix (frameMatrix he e' x) (J.1 x)) ∧
      (∀ f, S f =ᵐ[frameVolume e] f) ∧ Function.Bijective S ∧
      (∀ J, P J = S (boundedLinearization he' u' c hc (Φ J))) ∧
      (∀ J, P J =ᵐ[frameVolume e] fun x =>
        principalCLM (jetMatrix (frameMatrix he e' x) (J.1 x)) +
          linearizationField he' u' c x (J.1 x).1) ∧
      (Function.Bijective P ↔ Function.Bijective (boundedLinearization he' u' c hc)) := by
  obtain ⟨Φ, hΦ, -⟩ := exists_jetChangeEquiv (V := V₈) he he' hR hA hρ hA' hρ'
  obtain ⟨S, hS, -⟩ := exists_lpChange he' he hρ' TripleSpace
  obtain ⟨S', hS', -⟩ := exists_lpChange he he' hρ TripleSpace
  have hac := frameVolume_absolutelyContinuous_of_frames he' he
  have hac' := frameVolume_absolutelyContinuous_of_frames he he'
  have hSb : Function.Bijective S := Function.bijective_iff_has_inverse.2 ⟨S',
    fun f => Lp.ext ((hS' (S f)).trans (hac'.ae_eq (hS f))),
    fun f => Lp.ext ((hS (S' f)).trans (hac.ae_eq (hS' f)))⟩
  refine ⟨Φ, S, S.comp ((boundedLinearization he' u' c hc).comp
    (Φ : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he'))), hΦ, hS, hSb,
    fun J => rfl, fun J => ?_, ?_⟩
  · refine (hS _).trans (hac.ae_eq ?_)
    filter_upwards [coeFn_boundedLinearization_eq hc (Φ J), hΦ J] with x h1 h2
    show boundedLinearization he' u' c hc (Φ J) x = _
    rw [h1, h2]
    simp [jetMatrix_apply]
  · show Function.Bijective (S ∘ boundedLinearization he' u' c hc ∘ Φ) ↔ _
    rw [hSb.of_comp_iff', Function.Bijective.of_comp_iff _ Φ.bijective]

/-- **A bilinear map carried to another frame**, with a bound depending only on that of the
change. -/
theorem exists_pulledBilin (he' : IsLocalFrameOn I E ∞ e' univ) {R : ℝ} (hR : 0 ≤ R)
    (hA : ∀ x i k, |frameMatrix he e' x i k| ≤ R) (hρ : ∀ x, frameRatio he e' x ≤ R)
    (hρ' : ∀ x, frameRatio he' e x ≤ R) {q : M → V₈ →L[ℝ] V₈ →L[ℝ] TripleSpace}
    {B : ↥(frameSobolevJets V₈ he') →L[ℝ] ↥(frameSobolevJets V₈ he') →L[ℝ]
      Lp TripleSpace 2 (frameVolume e')} {b : ℝ} (hb : ‖B‖ ≤ b)
    (hB : ∀ J K, B J K =ᵐ[frameVolume e'] fun x => q x (J.1 x).1 (K.1 x).1) :
    ∃ B₀ : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he) →L[ℝ]
        Lp TripleSpace 2 (frameVolume e),
      ‖B₀‖ ≤ √R * b * (√R * (1 + 3 * R)) * (√R * (1 + 3 * R)) ∧
        ∀ J K, B₀ J K =ᵐ[frameVolume e] fun x => q x (J.1 x).1 (K.1 x).1 := by
  obtain ⟨Φ, hΦ, hΦn⟩ := exists_jetChange (V := V₈) he he' hR hA hρ
  obtain ⟨S, hS, hSn⟩ := exists_lpChange he' he hρ' TripleSpace
  have hac := frameVolume_absolutelyContinuous_of_frames he' he
  set C := √R * (1 + 3 * R)
  have hb0 : 0 ≤ b := (norm_nonneg B).trans hb
  let B₀ := (ContinuousLinearMap.compL ℝ ↥(frameSobolevJets V₈ he)
    (Lp TripleSpace 2 (frameVolume e')) (Lp TripleSpace 2 (frameVolume e)) S).comp
      (B.bilinearComp Φ Φ)
  have happ : ∀ J K, B₀ J K = S (B (Φ J) (Φ K)) := fun J K => rfl
  refine ⟨B₀, ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun J K => ?_, fun J K => ?_⟩
  · rw [happ]
    refine (hSn _).trans ?_
    calc √R * ‖B (Φ J) (Φ K)‖ ≤ √R * (b * (C * ‖J‖) * (C * ‖K‖)) :=
          mul_le_mul_of_nonneg_left ((B.le_opNorm₂ _ _).trans
            (mul_le_mul (mul_le_mul hb (hΦn J) (norm_nonneg _) hb0) (hΦn K) (norm_nonneg _)
              (by positivity))) (Real.sqrt_nonneg _)
      _ = √R * b * C * C * ‖J‖ * ‖K‖ := by ring
  rw [happ]
  refine (hS _).trans (hac.ae_eq ?_)
  filter_upwards [hB (Φ J) (Φ K), hΦ J, hΦ K] with x h1 h2 h3
  rw [h1, h2, h3]
  simp [jetMatrix_apply]

end SeibergWitten.Cylinder
