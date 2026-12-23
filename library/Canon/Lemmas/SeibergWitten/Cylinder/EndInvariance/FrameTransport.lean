/-
Square integrable jets in a second frame which differs boundedly from the first.
-/
import Canon.Lemmas.Manifold.FrameComparison.Sobolev
import Canon.Lemmas.Manifold.FrameSobolevJetsClosed
import Canon.Lemmas.MeasureTheory.FieldMulL
import Canon.Lemmas.SeibergWitten.CubeLinearization

/-!
# Bounded changes of frame on a manifold which need not be compact

Two frames of which each has bounded coefficients and bounded volume density in the other have
the same functions of class `L²_1`, with equivalent norms.  This is used for data on a manifold
with cylindrical ends whose flat metrics on the ends vary with the class of the perturbation.

## Main definitions

* `SeibergWitten.Cylinder.jetMatrix`: the change of a jet by the matrix of the frames.

## Main results

* `SeibergWitten.Cylinder.exists_lpChange`: square integrable functions for the two volumes.
* `SeibergWitten.Cylinder.exists_jetChange`: the bounded map of jets, with its norm.
* `SeibergWitten.Cylinder.exists_jetChangeEquiv`: it is bijective.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace SeibergWitten.Cylinder

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The jet in the frame whose fields have the coefficients `A`. -/
def jetMatrix (A : Matrix (Fin 3) (Fin 3) ℝ) : V × (Fin 3 → V) →L[ℝ] V × (Fin 3 → V) :=
  (ContinuousLinearMap.fst ℝ V (Fin 3 → V)).prod (ContinuousLinearMap.pi fun i =>
    ∑ k, A i k • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => V) k).comp
      (ContinuousLinearMap.snd ℝ V (Fin 3 → V)))

theorem jetMatrix_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (J : V × (Fin 3 → V)) :
    jetMatrix A J = (J.1, fun i => ∑ k, A i k • J.2 k) := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp [jetMatrix]

theorem jetMatrix_one (J : V × (Fin 3 → V)) : jetMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ) J = J := by
  rw [jetMatrix_apply]
  refine Prod.ext rfl (funext fun i => ?_)
  simp [Matrix.one_apply]

/-- A change by coefficients at most `R` stretches jets at most `1 + 3 R` times. -/
theorem norm_jetMatrix_apply_le {A : Matrix (Fin 3) (Fin 3) ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hA : ∀ i k, |A i k| ≤ R) (J : V × (Fin 3 → V)) :
    ‖jetMatrix A J‖ ≤ (1 + 3 * R) * ‖J‖ := by
  rw [jetMatrix_apply]
  refine max_le ((norm_fst_le J).trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith))) ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  show ‖∑ k, A i k • J.2 k‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ k ∈ Finset.univ, ‖A i k • J.2 k‖ ≤ R * ‖J‖ := fun k _ => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hA i k) ((norm_le_pi_norm _ k).trans (norm_snd_le J)) (norm_nonneg _) hR
  refine (Finset.sum_le_card_nsmul _ _ _ h).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  nlinarith [norm_nonneg J]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I E ∞ e' univ}

/-- A bound of the density bounds the volume. -/
theorem frameVolume_le_smul_of_frameRatio_le (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {R : ℝ} (hR : ∀ x, frameRatio he e' x ≤ R) :
    frameVolume e' ≤ ENNReal.ofReal R • frameVolume e := by
  rw [frameVolume_eq_withDensity_frameRatio he he', ← withDensity_const]
  exact withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (hR x))

/-- Square integrable functions are so for a volume of bounded density. -/
theorem exists_lpChange (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {R : ℝ} (hR : ∀ x, frameRatio he e' x ≤ R)
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ∃ T : Lp W 2 (frameVolume e) →L[ℝ] Lp W 2 (frameVolume e'),
      (∀ f, ⇑(T f) =ᵐ[frameVolume e'] f) ∧ ∀ f, ‖T f‖ ≤ √R * ‖f‖ := by
  set ν := frameVolume e
  set ν' := frameVolume e'
  have hν : ν' ≤ ENNReal.ofReal R • ν := frameVolume_le_smul_of_frameRatio_le he he' hR
  have hac : ν' ≪ ν := (Measure.absolutelyContinuous_of_le hν).trans
    (Measure.absolutelyContinuous_of_le_smul le_rfl)
  have hm : ∀ g : Lp W 2 ν, MemLp g 2 ν' := fun g =>
    (Lp.memLp g).of_measure_le_smul ENNReal.ofReal_ne_top hν
  let T₀ : Lp W 2 ν →ₗ[ℝ] Lp W 2 ν' :=
    { toFun := fun g => (hm g).toLp
      map_add' := fun g h => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (hac.ae_eq (Lp.coeFn_add g h))
      map_smul' := fun c g => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (hac.ae_eq (Lp.coeFn_smul c g)) }
  have hb : ∀ g, ‖T₀ g‖ ≤ √R * ‖g‖ := fun g => by
    show ‖(hm g).toLp _‖ ≤ _
    rw [Lp.norm_toLp, Lp.norm_def]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
      ENNReal.toReal_nonneg ENNReal.ofReal_ne_top) (Lp.eLpNorm_ne_top g))
      ((eLpNorm_mono_measure _ hν).trans
        (le_of_eq (by rw [eLpNorm_smul_measure_of_ne_top (by norm_num), smul_eq_mul])))).trans ?_
    rw [ENNReal.toReal_mul]
    refine mul_le_mul_of_nonneg_right (le_of_eq ?_) ENNReal.toReal_nonneg
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal', Real.sqrt_eq_rpow]
    rcases le_total 0 R with h | h
    · rw [max_eq_left h]
      norm_num
    · rw [max_eq_right h, Real.zero_rpow (by norm_num), ← Real.sqrt_eq_rpow,
        Real.sqrt_eq_zero'.2 h]
  exact ⟨T₀.mkContinuous _ hb, fun g => (hm g).coeFn_toLp, hb⟩

variable [T2Space M] [CompleteSpace V]

omit [T2Space M] [CompleteSpace V] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [FiniteDimensional ℝ E] in
private theorem continuous_jetMatrix (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (J : V × (Fin 3 → V)) :
    Continuous fun x => jetMatrix (frameMatrix he e' x) J := by
  simp only [jetMatrix_apply]
  exact continuous_const.prodMk (continuous_pi fun i => continuous_finsetSum _ fun k _ =>
    (contMDiff_frameMatrix he he' i k).continuous.smul continuous_const)

/-- **Jets in a second frame**: with coefficients and density at most `R`. -/
theorem exists_jetChange [FiniteDimensional ℝ V] (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {R : ℝ} (hR : 0 ≤ R)
    (hA : ∀ x i k, |frameMatrix he e' x i k| ≤ R) (hρ : ∀ x, frameRatio he e' x ≤ R) :
    ∃ T : ↥(frameSobolevJets V he) →L[ℝ] ↥(frameSobolevJets V he'),
      (∀ J, ∀ᵐ x ∂frameVolume e', (T J).1 x = jetMatrix (frameMatrix he e' x) (J.1 x)) ∧
        ∀ J, ‖T J‖ ≤ √R * (1 + 3 * R) * ‖J‖ := by
  have hac := frameVolume_absolutelyContinuous_of_frames he he'
  have hfield : MemLp (fun x => (jetMatrix (frameMatrix he e' x) :
      V × (Fin 3 → V) →L[ℝ] V × (Fin 3 → V))) ∞ (frameVolume e) :=
    memLp_top_of_bound
      (continuous_clm_apply.2 (continuous_jetMatrix he he')).aestronglyMeasurable
      (1 + 3 * R) (ae_of_all _ fun x => ContinuousLinearMap.opNorm_le_bound _ (by linarith)
        (norm_jetMatrix_apply_le hR (hA x)))
  obtain ⟨S, hS, hSn⟩ := exists_lpChange he he' hρ (V × (Fin 3 → V))
  let T₀ := S ∘L fieldMulL (frameVolume e) _ hfield
  have hT₀ : ∀ f, ⇑(T₀ f) =ᵐ[frameVolume e'] fun x => jetMatrix (frameMatrix he e' x) (f x) :=
    fun f => (hS _).trans (hac.ae_eq (coeFn_fieldMulL hfield f))
  have hmem : ∀ J : ↥(frameSobolevJets V he), T₀ J.1 ∈ frameSobolevJets V he' := fun J i => by
    refine (IsWeakFrameDeriv.of_frames he he' (g := fun k x => (J.1 x).2 k) J.2 i).congr ?_ ?_
    all_goals filter_upwards [hT₀ J.1] with x hx
    all_goals simp [hx, jetMatrix_apply]
  refine ⟨(T₀.comp (frameSobolevJets V he).subtypeL).codRestrict _ hmem, fun J => hT₀ J.1,
    fun J => ?_⟩
  show ‖S (fieldMulL (frameVolume e) _ hfield J.1)‖ ≤ _
  refine (hSn _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_fieldMulL_apply_le hfield J.1 (ae_of_all _ fun x _ =>
    ContinuousLinearMap.opNorm_le_bound _ (by linarith) (norm_jetMatrix_apply_le hR (hA x))))
    (Real.sqrt_nonneg _)

/-- **Two frames each bounded in the other have the same jets.** -/
theorem exists_jetChangeEquiv [FiniteDimensional ℝ V] (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {R : ℝ} (hR : 0 ≤ R)
    (hA : ∀ x i k, |frameMatrix he e' x i k| ≤ R) (hρ : ∀ x, frameRatio he e' x ≤ R)
    (hA' : ∀ x i k, |frameMatrix he' e x i k| ≤ R) (hρ' : ∀ x, frameRatio he' e x ≤ R) :
    ∃ T : ↥(frameSobolevJets V he) ≃L[ℝ] ↥(frameSobolevJets V he'),
      (∀ J, ∀ᵐ x ∂frameVolume e', (T J).1 x = jetMatrix (frameMatrix he e' x) (J.1 x)) ∧
        ∀ J, ‖T J‖ ≤ √R * (1 + 3 * R) * ‖J‖ := by
  obtain ⟨T, hT, hTn⟩ := exists_jetChange (V := V) he he' hR hA hρ
  obtain ⟨S, hS, -⟩ := exists_jetChange (V := V) he' he hR hA' hρ'
  have hac := frameVolume_absolutelyContinuous_of_frames he he'
  have hac' := frameVolume_absolutelyContinuous_of_frames he' he
  have hST : ∀ J, S (T J) = J := fun J => sub_eq_zero.1 <|
    frameSobolevJets_eq_zero_of_fst_ae_eq_zero he _ (by
      filter_upwards [Lp.coeFn_sub (S (T J)).1 J.1, hS (T J), hac' (hT J)] with x h1 h2 h3
      rw [show (S (T J) - J).1 x = _ from h1, Pi.sub_apply, h2,
        show (T J).1 x = _ from h3, Prod.fst_sub]
      simp [jetMatrix_apply])
  have hTS : ∀ J, T (S J) = J := fun J => sub_eq_zero.1 <|
    frameSobolevJets_eq_zero_of_fst_ae_eq_zero he' _ (by
      filter_upwards [Lp.coeFn_sub (T (S J)).1 J.1, hT (S J), hac (hS J)] with x h1 h2 h3
      rw [show (T (S J) - J).1 x = _ from h1, Pi.sub_apply, h2,
        show (S J).1 x = _ from h3, Prod.fst_sub]
      simp [jetMatrix_apply])
  exact ⟨ContinuousLinearEquiv.equivOfInverse T S hST hTS, hT, hTn⟩

end SeibergWitten.Cylinder
