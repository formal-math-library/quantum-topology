/-
The parity of a piece is constant under small changes of all its data.
-/
import Canon.Lemmas.Analysis.LongNeck.NearIsometry
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.FrameTransport
import Canon.Lemmas.SeibergWitten.Cylinder.PieceTurn.Shift
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Persistence of the parity of a piece

Let frames, fields and configurations on a piece vary so that, by equivalences of the square
integrable triples and jets which are isometries up to errors tending to zero, the operators at
both ends of the segment tend to those of fixed data.  If the operator at the configuration of
these is injective, the parity of the piece is eventually that of the fixed data: the starts are
shifted off their kernels by one small multiple of the fourfold scaling, which keeps every parity
and commutes with the equivalences.

## Main results

* `SeibergWitten.Cylinder.exists_frameEquivs`: the equivalences of two nearby frames.
* `SeibergWitten.Cylinder.eventually_pieceParity_eq_of_equiv`: the persistence.
-/

open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace Matrix
open Set Quaternion Manifold MeasureTheory Filter AffineMap

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- Segments of operators are as near as their ends. -/
private theorem norm_lineMap_near {X X' Z Z' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] (V : X ≃L[ℝ] X') (U : Z ≃L[ℝ] Z')
    {T₀ T₁ : X →L[ℝ] Z} {T₀' T₁' : X' →L[ℝ] Z'} {b : ℝ} {a : X}
    (h₀ : ‖T₀' (V a) - U (T₀ a)‖ ≤ b) (h₁ : ‖T₁' (V a) - U (T₁ a)‖ ≤ b) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖lineMap T₀' T₁' s (V a) - U (lineMap T₀ T₁ s a)‖ ≤ b := by
  have e : lineMap T₀' T₁' s (V a) - U (lineMap T₀ T₁ s a) =
      (1 - s) • (T₀' (V a) - U (T₀ a)) + s • (T₁' (V a) - U (T₁ a)) := by
    simp [lineMap_apply_module, smul_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.1,
    abs_of_nonneg (sub_nonneg.2 hs.2)]
  nlinarith [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.2 hs.2),
    mul_le_mul_of_nonneg_left h₁ hs.1]

/-- A bound of an inverse gives one from below. -/
private theorem mul_one_sub_le {x y θ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ≤ (1 + θ) * y) : (1 - θ) * x ≤ y := by
  rcases le_total 1 θ with hθ1 | hθ1
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx).trans hy
  · nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 hθ1), mul_nonneg (sq_nonneg θ) hy]

/-- The scaling of square integrable triples is bounded by that of triples. -/
theorem norm_lpScale_le {X : Type*} [MeasurableSpace X] (μ : Measure X) (c : ℝ) :
    ‖lpScale μ c‖ ≤ ‖tripleScale c‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun v =>
    Lp.norm_le_mul_norm_of_ae_le_mul <| by
      filter_upwards [coeFn_lpScale c v] with x hx
      rw [hx]
      exact ContinuousLinearMap.le_opNorm _ _

/-- A small multiple of the scaling is small. -/
private theorem norm_smul_lpScale_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {c ε b : ℝ}
    (hε : 0 ≤ ε) (h : ε * (‖tripleScale c‖ + 1) ≤ b) : ‖ε • lpScale μ c‖ ≤ b := by
  have hb : 0 ≤ b := le_trans (mul_nonneg hε (by
    linarith [ContinuousLinearMap.opNorm_nonneg (tripleScale c)])) h
  refine ContinuousLinearMap.opNorm_le_bound _ hb fun v => ?_
  rw [_root_.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
  refine le_trans (mul_le_mul_of_nonneg_left ((lpScale μ c).le_of_opNorm_le
    ((norm_lpScale_le μ c).trans (le_add_of_nonneg_right zero_le_one)) v) hε) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

/-- **The equivalences of two frames**: the change of functions, which is nearly an isometry when
the ratios of the volumes are near one, and that of jets over it. -/
theorem exists_frameEquivs {e' : Fin 3 → (x : M) → TangentSpace I x}
    (he' : IsLocalFrameOn I E ∞ e' univ) {R : ℝ} (hR : 0 ≤ R)
    (hA : ∀ x i k, |frameMatrix he e' x i k| ≤ R) (hρ : ∀ x, frameRatio he e' x ≤ R)
    (hA' : ∀ x i k, |frameMatrix he' e x i k| ≤ R) (hρ' : ∀ x, frameRatio he' e x ≤ R) :
    ∃ (U : Lp TripleSpace 2 (frameVolume e) ≃L[ℝ] Lp TripleSpace 2 (frameVolume e'))
      (V : ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ he')),
      (∀ F, U F =ᵐ[frameVolume e'] F) ∧
      (∀ J, ∀ᵐ x ∂frameVolume e', (V J).1 x = jetMatrix (frameMatrix he e' x) (J.1 x)) ∧
      (∀ J, tripleIncl he' (V J) = U (tripleIncl he J)) ∧
      ∀ θ, 0 ≤ θ → (∀ x, frameRatio he e' x ≤ 1 + θ) → (∀ x, frameRatio he' e x ≤ 1 + θ) →
        ∀ F, (1 - θ) * ‖F‖ ≤ ‖U F‖ ∧ ‖U F‖ ≤ (1 + θ) * ‖F‖ := by
  have hac := frameVolume_absolutelyContinuous_of_frames he he'
  have hac' := frameVolume_absolutelyContinuous_of_frames he' he
  obtain ⟨U, hU, -⟩ := exists_lpChange he he' hρ TripleSpace
  obtain ⟨S, hS, -⟩ := exists_lpChange he' he hρ' TripleSpace
  obtain ⟨V, hV, -⟩ := exists_jetChangeEquiv (V := V₈) he he' hR hA hρ hA' hρ'
  have hSU : ∀ F, S (U F) = F := fun F => Lp.ext ((hS (U F)).trans (hac'.ae_eq (hU F)))
  have hUS : ∀ F, U (S F) = F := fun F => Lp.ext ((hU (S F)).trans (hac.ae_eq (hS F)))
  refine ⟨ContinuousLinearEquiv.equivOfInverse U S hSU hUS, V, hU, hV, fun J => Lp.ext ?_,
    fun θ hθ h1 h2 F => ?_⟩
  · show tripleIncl he' (V J) =ᵐ[frameVolume e'] U (tripleIncl he J)
    filter_upwards [coeFn_tripleIncl he' (V J), hV J, hU (tripleIncl he J),
      hac.ae_le (coeFn_tripleIncl he J)] with x h3 h4 h5 h6
    rw [h3, h4, h5, h6]
    simp [jetMatrix_apply]
  show (1 - θ) * ‖F‖ ≤ ‖U F‖ ∧ ‖U F‖ ≤ (1 + θ) * ‖F‖
  obtain ⟨U₁, hU₁, hU₁n⟩ := exists_lpChange he he' h1 TripleSpace
  obtain ⟨S₁, hS₁, hS₁n⟩ := exists_lpChange he' he h2 TripleSpace
  have hsq : √(1 + θ) ≤ 1 + θ := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hUF : U₁ F = U F := Lp.ext ((hU₁ F).trans (hU F).symm)
  have hSF : S₁ (U F) = F := Lp.ext ((hS₁ (U F)).trans (hac'.ae_eq (hU F)))
  have h3 := (hU₁n F).trans (mul_le_mul_of_nonneg_right hsq (norm_nonneg _))
  have h4 := (hS₁n (U F)).trans (mul_le_mul_of_nonneg_right hsq (norm_nonneg _))
  rw [hUF] at h3
  rw [hSF] at h4
  exact ⟨mul_one_sub_le (norm_nonneg _) (norm_nonneg _) h4, h3⟩

variable {u : (x : M) → TangentSpace I x} {τ : M → ℝ} {q : M → Fin 3 → ℝ} {ρ f : M → C₇}
  {α : Type*} {l : Filter α} {e' : α → Fin 3 → (x : M) → TangentSpace I x}
  {he' : ∀ n, IsLocalFrameOn I E ∞ (e' n) univ} {u' : α → (x : M) → TangentSpace I x}
  {q' : α → M → Fin 3 → ℝ} {ρ' f' : α → M → C₇}

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- A change of functions which does not change values commutes with the scaling. -/
private theorem lpScale_comm {e' : Fin 3 → (x : M) → TangentSpace I x}
    (hac : frameVolume e' ≪ frameVolume e)
    {U : Lp TripleSpace 2 (frameVolume e) ≃L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    (hU : ∀ F, U F =ᵐ[frameVolume e'] F) (c : ℝ) (F : Lp TripleSpace 2 (frameVolume e)) :
    U (lpScale (frameVolume e) c F) = lpScale (frameVolume e') c (U F) := Lp.ext <| by
  filter_upwards [hU (lpScale (frameVolume e) c F), coeFn_lpScale c (U F), hU F,
    hac.ae_le (coeFn_lpScale c F)] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]

omit [T2Space M] [SigmaCompactSpace M] in
/-- The segments are continuous. -/
private theorem continuousOn_perturbedSegment {A : M → TripleSpace →L[ℝ] TripleSpace}
    (hρ : MemLp (linearizationField he u ρ) ∞ (frameVolume e))
    (hf : MemLp (linearizationField he u f) ∞ (frameVolume e))
    (hA : MemLp A ∞ (frameVolume e)) (s : Set ℝ) :
    ContinuousOn (perturbedSegment hρ hf hA) s := by
  unfold perturbedSegment
  exact lineMap_continuous.continuousOn

omit [T2Space M] [SigmaCompactSpace M] in
/-- The segments are as near as their ends. -/
private theorem norm_perturbedSegment_near {e' : Fin 3 → (x : M) → TangentSpace I x}
    {he' : IsLocalFrameOn I E ∞ e' univ} {v : (x : M) → TangentSpace I x}
    {A A' : M → TripleSpace →L[ℝ] TripleSpace} {c g : M → C₇}
    {hρ : MemLp (linearizationField he u ρ) ∞ (frameVolume e)}
    {hf : MemLp (linearizationField he u f) ∞ (frameVolume e)}
    {hA : MemLp A ∞ (frameVolume e)}
    {hc : MemLp (linearizationField he' v c) ∞ (frameVolume e')}
    {hg : MemLp (linearizationField he' v g) ∞ (frameVolume e')}
    {hA' : MemLp A' ∞ (frameVolume e')}
    (V : ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ he'))
    (U : Lp TripleSpace 2 (frameVolume e) ≃L[ℝ] Lp TripleSpace 2 (frameVolume e'))
    {b : ℝ} {a : ↥(frameSobolevJets V₈ he)}
    (h₀ : ‖(boundedLinearization he' v c hc + fieldMulL (frameVolume e') A' hA' ∘L tripleIncl he')
        (V a) - U ((boundedLinearization he u ρ hρ +
          fieldMulL (frameVolume e) A hA ∘L tripleIncl he) a)‖ ≤ b)
    (h₁ : ‖boundedLinearization he' v g hg (V a) - U (boundedLinearization he u f hf a)‖ ≤ b)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖perturbedSegment hc hg hA' s (V a) - U (perturbedSegment hρ hf hA s a)‖ ≤ b := by
  unfold perturbedSegment
  exact norm_lineMap_near V U h₀ h₁ hs

omit [T2Space M] [SigmaCompactSpace M] in
/-- A shift of both starts keeps them as near. -/
private theorem norm_shifted_near {e' : Fin 3 → (x : M) → TangentSpace I x}
    {he' : IsLocalFrameOn I E ∞ e' univ}
    {V : ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ he')}
    {U : Lp TripleSpace 2 (frameVolume e) ≃L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    (hac : frameVolume e' ≪ frameVolume e) (hU : ∀ F, U F =ᵐ[frameVolume e'] F)
    (hUV : ∀ J, tripleIncl he' (V J) = U (tripleIncl he J))
    {A A' : M → TripleSpace →L[ℝ] TripleSpace} {hA : MemLp A ∞ (frameVolume e)}
    {hA' : MemLp A' ∞ (frameVolume e')} {ε : ℝ}
    (h : MemLp (fun x => A x + ε • tripleScale 4) ∞ (frameVolume e))
    (h' : MemLp (fun x => A' x + ε • tripleScale 4) ∞ (frameVolume e'))
    (T : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e))
    (T' : ↥(frameSobolevJets V₈ he') →L[ℝ] Lp TripleSpace 2 (frameVolume e'))
    (a : ↥(frameSobolevJets V₈ he)) :
    (T' + fieldMulL (frameVolume e') (fun x => A' x + ε • tripleScale 4) h' ∘L tripleIncl he')
        (V a) -
      U ((T + fieldMulL (frameVolume e) (fun x => A x + ε • tripleScale 4) h ∘L tripleIncl he) a) =
    (T' + fieldMulL (frameVolume e') A' hA' ∘L tripleIncl he') (V a) -
      U ((T + fieldMulL (frameVolume e) A hA ∘L tripleIncl he) a) := by
  simp only [fieldMulL_add_smul_tripleScale hA ε h, fieldMulL_add_smul_tripleScale hA' ε h',
    _root_.add_apply, ContinuousLinearMap.comp_apply, _root_.smul_apply, map_add, map_smul, hUV,
    lpScale_comm hac hU]
  abel

/-- **The parity of a piece persists**: when the operators at the turned start with the defect and
at the configuration, read by equivalences which are nearly isometries, tend to those of fixed
data whose configuration has an injective operator, the parity is eventually theirs. -/
theorem eventually_pieceParity_eq_of_equiv (h : IsCylindricalEnd he u τ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq1 : ∀ x, q x ⬝ᵥ q x = 1) {B : ℝ}
    (hdn : ∀ i x, ‖frameDeriv e i (direction he u) x‖ ≤ B)
    (hdq : ∀ i x, ‖frameDeriv e i q x‖ ≤ B) (hD : MemLp (defectTerm he q) ∞ (frameVolume e))
    {R : ℝ} (hR : ∀ x, R < τ x → defectTerm he q x = 0) {σ : ℝ} (hσ : σ ≠ 0)
    (hρ : MemLp (linearizationField he u ρ) ∞ (frameVolume e))
    (hf : MemLp (linearizationField he u f) ∞ (frameVolume e))
    (hρl : Tendsto ρ (comap τ atTop) (𝓝 ((σ : ℍ[ℝ]), 0)))
    (hfl : Tendsto f (comap τ atTop) (𝓝 ((σ : ℍ[ℝ]), 0)))
    (ht : IsTurnedPiece he u q ρ) (hinj : Function.Injective (boundedLinearization he u f hf))
    (h' : ∀ n, IsCylindricalEnd (he' n) (u' n) τ)
    (hu' : ∀ n, ContMDiff I I.tangent ∞ (fun x => (⟨x, u' n x⟩ : TangentBundle I M)) ∧
      ∀ x, u' n x ≠ 0)
    (hq' : ∀ n, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (q' n)) (hq1' : ∀ n x, q' n x ⬝ᵥ q' n x = 1)
    {B' : α → ℝ} (hdn' : ∀ n i x, ‖frameDeriv (e' n) i (direction (he' n) (u' n)) x‖ ≤ B' n)
    (hdq' : ∀ n i x, ‖frameDeriv (e' n) i (q' n) x‖ ≤ B' n)
    (hD' : ∀ n, MemLp (defectTerm (he' n) (q' n)) ∞ (frameVolume (e' n)))
    {R' : α → ℝ} (hR' : ∀ n x, R' n < τ x → defectTerm (he' n) (q' n) x = 0)
    (hρ' : ∀ n, MemLp (linearizationField (he' n) (u' n) (ρ' n)) ∞ (frameVolume (e' n)))
    (hf' : ∀ n, MemLp (linearizationField (he' n) (u' n) (f' n)) ∞ (frameVolume (e' n)))
    (hρl' : ∀ n, Tendsto (ρ' n) (comap τ atTop) (𝓝 ((σ : ℍ[ℝ]), 0)))
    (hfl' : ∀ n, Tendsto (f' n) (comap τ atTop) (𝓝 ((σ : ℍ[ℝ]), 0)))
    (ht' : ∀ n, IsTurnedPiece (he' n) (u' n) (q' n) (ρ' n))
    (U : ∀ n, Lp TripleSpace 2 (frameVolume e) ≃L[ℝ] Lp TripleSpace 2 (frameVolume (e' n)))
    (V : ∀ n, ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ (he' n)))
    (hU : ∀ n F, U n F =ᵐ[frameVolume (e' n)] F)
    (hUV : ∀ n J, tripleIncl (he' n) (V n J) = U n (tripleIncl he J))
    (hlim : ∀ θ > 0, ∀ᶠ n in l, (∀ F, (1 - θ) * ‖F‖ ≤ ‖U n F‖ ∧ ‖U n F‖ ≤ (1 + θ) * ‖F‖) ∧
      ∀ a, ‖(boundedLinearization (he' n) (u' n) (ρ' n) (hρ' n) +
              fieldMulL (frameVolume (e' n)) (defectTerm (he' n) (q' n)) (hD' n) ∘L
                tripleIncl (he' n)) (V n a) -
            U n ((boundedLinearization he u ρ hρ +
              fieldMulL (frameVolume e) (defectTerm he q) hD ∘L tripleIncl he) a)‖ ≤ θ * ‖a‖ ∧
        ‖boundedLinearization (he' n) (u' n) (f' n) (hf' n) (V n a) -
            U n (boundedLinearization he u f hf a)‖ ≤ θ * ‖a‖) :
    ∀ᶠ n in l, pieceParity (he' n) (u' n) (defectTerm (he' n) (q' n)) (ρ' n) (f' n) =
      pieceParity he u (defectTerm he q) ρ f := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  have hc : ∀ n, CompleteSpace ↥(frameSobolevJets V₈ (he' n)) :=
    fun n => completeSpace_frameSobolevJets (he' n)
  obtain ⟨g, hg, hgap⟩ := exists_gap_perturbedSegment h hu hq hq1 hD hR hσ hρ hf hρl hfl
  have hgap' := LongNeck.eventually_gapResolvent_of_equiv (l := l)
    (X' := fun n => ↥(frameSobolevJets V₈ (he' n)))
    (𝓗' := fun n => Lp TripleSpace 2 (frameVolume (e' n)))
    (j' := fun n => tripleIncl (he' n))
    (T' := fun n => perturbedSegment (hρ' n) (hf' n) (hD' n)) (V := V) (U := U) hg
    (continuousOn_perturbedSegment hρ hf hD _) hgap
    (Eventually.of_forall fun n => exists_gap_perturbedSegment (h' n) (hu' n) (hq' n) (hq1' n)
      (hD' n) (hR' n) hσ (hρ' n) (hf' n) (hρl' n) (hfl' n)) hUV
    (fun θ hθ => (hlim θ hθ).mono fun n hn => ⟨hn.1, fun s hs a =>
      norm_perturbedSegment_near (V n) (U n) (hn.2 a).1 (hn.2 a).2 hs⟩)
  -- one shift for all
  set K := ‖tripleScale 4‖ + 1
  have hK : 0 < K := by positivity
  have hne : (Ioo (0 : ℝ) (g / 8 / K)).Nonempty := nonempty_Ioo.2 (by positivity)
  have hbad : Set.Countable {ε : ℝ | ¬ Function.Injective
      (perturbedSegment hρ hf (memLp_add_smul_tripleScale hD ε) 0)} :=
    countable_setOf_not_injective_shift hρ hf hD (hgap 0 (left_mem_Icc.2 zero_le_one)).symm
  obtain ⟨ε, hεbad, hε⟩ := (hbad.dense_compl ℝ).exists_mem_open isOpen_Ioo hne
  have hεK : ε * (‖tripleScale 4‖ + 1) ≤ g / 8 := ((le_div_iff₀ hK).1 hε.2.le)
  have hsmall : ∀ μ : Measure M, ‖ε • lpScale μ 4‖ ≤ g / 8 := fun μ =>
    norm_smul_lpScale_le hε.1.le hεK
  have hA := memLp_add_smul_tripleScale hD ε
  have hA' := fun n => memLp_add_smul_tripleScale (hD' n) ε
  obtain ⟨hgapA, hpar⟩ := pieceParity_shift_eq hu hq hq1 hdn hdq hD hρ hf ht hg hgap
    ((hsmall _).trans (by linarith)) hA
  have hparn : ∀ᶠ n in l, (∀ s ∈ Icc (0 : ℝ) 1, SpectralFlow.GapResolvent (tripleIncl (he' n))
      (perturbedSegment (hρ' n) (hf' n) (hA' n) s) (g / 4 / 2)) ∧
      pieceParity (he' n) (u' n) (fun x => defectTerm (he' n) (q' n) x + ε • tripleScale 4)
          (ρ' n) (f' n) =
        pieceParity (he' n) (u' n) (defectTerm (he' n) (q' n)) (ρ' n) (f' n) :=
    hgap'.mono fun n hn => pieceParity_shift_eq (hu' n) (hq' n) (hq1' n) (hdn' n) (hdq' n) (hD' n)
      (hρ' n) (hf' n) (ht' n) (by linarith) hn ((hsmall _).trans (by linarith)) (hA' n)
  have hflow := LongNeck.eventually_segmentFlow_eq_of_equiv (l := l)
    (X' := fun n => ↥(frameSobolevJets V₈ (he' n)))
    (𝓗' := fun n => Lp TripleSpace 2 (frameVolume (e' n)))
    (j' := fun n => tripleIncl (he' n))
    (T' := fun n => perturbedSegment (hρ' n) (hf' n) (hA' n)) (V := V) (U := U) (half_pos hg)
    (continuousOn_perturbedSegment hρ hf hA _) hgapA
    (hparn.mono fun n hn => ⟨g / 4 / 2, by linarith, hn.1⟩) hUV
    (fun θ hθ => (hlim θ hθ).mono fun n hn => ⟨hn.1, fun s hs a => ?_⟩)
    (fun n => continuousOn_perturbedSegment (hρ' n) (hf' n) (hA' n) _)
    (not_not.1 (by simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq] using hεbad))
    (by rwa [perturbedSegment, lineMap_apply_one])
  · filter_upwards [hflow, hparn] with n hn hn'
    rw [← hn'.2, ← hpar, pieceParity_eq (hρ' n) (hf' n) (hA' n), pieceParity_eq hρ hf hA, hn]
  · refine norm_perturbedSegment_near (V n) (U n) ?_ (hn.2 a).2 hs
    rw [norm_shifted_near (frameVolume_absolutelyContinuous_of_frames he (he' n)) (hU n) (hUV n)]
    exact (hn.2 a).1

end SeibergWitten.Cylinder

end
