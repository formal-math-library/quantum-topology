/-
Operators of two near frames against each other.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.Coefficients
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.PulledFamily
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.ShiftTransfer

/-!
# Operators of near frames

Operators given by the principal part and fields of order zero in two frames, of which the second
is uniformly near the first, differ through the changes of functions and jets by little when the
fields differ by little up to a function which is small in `L⁴`, for `L²_1` embeds in `L⁴`.

## Main results

* `SeibergWitten.Cylinder.norm_sub_le_of_near_frame`: the bound.
* `SeibergWitten.Cylinder.eventually_norm_sub_le_of_near_frame`: the operators of frames tending
  to a frame tend to its operator.
* `SeibergWitten.Cylinder.coeFn_boundedLinearization_add_eq`: an operator with a further field of
  order zero is given by the sum of the two fields.
* `SeibergWitten.Cylinder.eventually_norm_perturbed_sub_le_of_near_frame`: these operators tend
  to those of the limit when the sums do.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Quaternion Manifold MeasureTheory Filter Manifold.SobolevEmbedding

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

/-- A product of two functions in square mean, by their means of the fourth power. -/
private theorem eLpNorm_mul_norm_le {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {μ : Measure X} {r : X → ℝ} {f : X → V} (hr : AEStronglyMeasurable r μ)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x => r x * ‖f x‖) 2 μ ≤ eLpNorm r 4 μ * eLpNorm f 4 μ := by
  refine (eLpNorm_bilin_coeff_le (C := 1) (B := fun _ : X => ContinuousLinearMap.mul ℝ ℝ)
    (fun _ => ContinuousLinearMap.opNorm_mul_le _ _) hr hf.norm).trans (le_of_eq ?_)
  rw [eLpNorm_norm, Real.toNNReal_one, ENNReal.coe_one, one_mul]

/-- A volume at most twice another gives at most twice the means of the fourth power. -/
private theorem eLpNorm_four_le_two_mul {X W : Type*} [MeasurableSpace X] [NormedAddCommGroup W]
    {ν ν' : Measure X} (hν : ν ≤ ENNReal.ofReal 2 • ν') (q : X → W) :
    eLpNorm q 4 ν ≤ 2 * eLpNorm q 4 ν' := by
  refine (eLpNorm_mono_measure q hν).trans ?_
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num), smul_eq_mul, ENNReal.ofReal_ofNat]
  exact mul_le_mul' ((ENNReal.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq
    (ENNReal.rpow_one 2)) le_rfl

/-- The operators at one jet. -/
private theorem norm_field_sub_le {A : Matrix (Fin 3) (Fin 3) ℝ} {F F' : V₈ →L[ℝ] TripleSpace}
    {θ r : ℝ} (hθ : 0 ≤ θ) (hA : ∀ i k, |A i k - (1 : Matrix (Fin 3) (Fin 3) ℝ) i k| ≤ θ)
    (hF : ‖F' - F‖ ≤ θ + r) (J : V₈ × (Fin 3 → V₈)) :
    ‖principalCLM (jetMatrix A J) + F' (jetMatrix A J).1 - (principalCLM J + F J.1)‖ ≤
      (3 * ‖(principalCLM : V₈ × (Fin 3 → V₈) →L[ℝ] TripleSpace)‖ + 1) * θ * ‖J‖ +
        r * ‖J.1‖ := by
  have hp : 0 ≤ ‖(principalCLM : V₈ × (Fin 3 → V₈) →L[ℝ] TripleSpace)‖ :=
    ContinuousLinearMap.opNorm_nonneg _
  rw [add_sub_add_comm, ← map_sub, show (jetMatrix A J).1 = J.1 by simp [jetMatrix_apply],
    ← sub_apply]
  refine (norm_add_le _ _).trans ((add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_jetMatrix_sub_apply_le hθ hA J) hp))
    (ContinuousLinearMap.le_of_opNorm_le _ hF _)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left (norm_fst_le J) hθ]

/-- A square mean bounded by a function and a product. -/
private theorem norm_le_of_ae_le_add {X W Y Z : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup W] [NormedAddCommGroup Y] [NormedAddCommGroup Z] (w : Lp W 2 μ)
    {J : X → Y} {f : X → Z} {r : X → ℝ} (hJ : AEStronglyMeasurable J μ)
    (hf : AEStronglyMeasurable f μ) (hr : AEStronglyMeasurable r μ) {c N θ : ℝ} {S : ℝ≥0}
    (hc : 0 ≤ c) (hN : 0 ≤ N) (hθ : 0 ≤ θ) (h : ∀ᵐ x ∂μ, ‖w x‖ ≤ c * ‖J x‖ + r x * ‖f x‖)
    (h2 : eLpNorm J 2 μ ≤ 2 * ENNReal.ofReal N)
    (h4 : eLpNorm f 4 μ ≤ 2 * (S * ENNReal.ofReal N)) (hr4 : eLpNorm r 4 μ ≤ ENNReal.ofReal θ) :
    ‖w‖ ≤ 2 * (c + θ * S) * N := by
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (eLpNorm_mono_ae_real h).trans ((eLpNorm_add_le
    (hJ.norm.const_mul c) (hr.mul hf.norm) one_le_two).trans ?_)
  refine (add_le_add ((eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := c) (g := J)
      (ae_of_all _ fun x => le_of_eq (by
        rw [norm_mul, norm_norm, Real.norm_eq_abs, abs_of_nonneg hc])) 2).trans
      (mul_le_mul' le_rfl h2))
    ((eLpNorm_mul_norm_le hr hf).trans (mul_le_mul' hr4 h4))).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_coe_nnreal (p := S), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_mul S.coe_nonneg, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_mul hθ, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The square mean of a jet of another volume. -/
private theorem eLpNorm_coe_le {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    {ν ν' : Measure X} (hν : ν' ≤ ENNReal.ofReal 2 • ν) (a : Lp Y 2 ν) :
    eLpNorm a 2 ν' ≤ 2 * ENNReal.ofReal ‖a‖ := by
  refine (eLpNorm_le_two_mul hν a).trans (le_of_eq ?_)
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I E ∞ e' univ}

/-- **Operators of near frames** differ by little, if their fields of order zero do up to a
function small in `L⁴`. -/
theorem norm_sub_le_of_near_frame (hν : frameVolume e' ≤ ENNReal.ofReal 2 • frameVolume e)
    {S : ℝ≥0} (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖)
    {U : Lp TripleSpace 2 (frameVolume e) ≃L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    {V : ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ he')}
    (hU : ∀ F, U F =ᵐ[frameVolume e'] F)
    (hV : ∀ J, ∀ᵐ x ∂frameVolume e', (V J).1 x = jetMatrix (frameMatrix he e' x) (J.1 x))
    {T : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {T' : ↥(frameSobolevJets V₈ he') →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    {F F' : M → V₈ →L[ℝ] TripleSpace}
    (hT : ∀ J, T J =ᵐ[frameVolume e] fun x => principalCLM (J.1 x) + F x (J.1 x).1)
    (hT' : ∀ J, T' J =ᵐ[frameVolume e'] fun x => principalCLM (J.1 x) + F' x (J.1 x).1)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hA : ∀ x i k, |frameMatrix he e' x i k - (1 : Matrix (Fin 3) (Fin 3) ℝ) i k| ≤ θ)
    {r : M → ℝ} (hr : AEStronglyMeasurable r (frameVolume e'))
    (hr4 : eLpNorm r 4 (frameVolume e') ≤ ENNReal.ofReal θ)
    (hF : ∀ x, ‖F' x - F x‖ ≤ θ + r x) (a : ↥(frameSobolevJets V₈ he)) :
    ‖T' (V a) - U (T a)‖ ≤
      2 * (3 * ‖(principalCLM : V₈ × (Fin 3 → V₈) →L[ℝ] TripleSpace)‖ + 1 + S) * θ * ‖a‖ := by
  have hac := frameVolume_absolutelyContinuous_of_frames he he'
  have hp := ContinuousLinearMap.opNorm_nonneg
    (principalCLM : V₈ × (Fin 3 → V₈) →L[ℝ] TripleSpace)
  have hJm : AEStronglyMeasurable (⇑a.1) (frameVolume e') :=
    (Lp.aestronglyMeasurable a.1).mono_ac hac
  refine (norm_le_of_ae_le_add (T' (V a) - U (T a)) (J := ⇑a.1) (f := fun x => (a.1 x).1)
    (c := (3 * ‖(principalCLM : V₈ × (Fin 3 → V₈) →L[ℝ] TripleSpace)‖ + 1) * θ) (N := ‖a‖)
    hJm (continuous_fst.comp_aestronglyMeasurable hJm) hr (by positivity) (norm_nonneg _) hθ ?_
    (eLpNorm_coe_le hν a.1)
    ((eLpNorm_four_le_two_mul hν _).trans (mul_le_mul' le_rfl (hsob a))) hr4).trans
    (le_of_eq (by ring))
  filter_upwards [Lp.coeFn_sub (T' (V a)) (U (T a)), hT' (V a), hU (T a), hac.ae_le (hT a),
    hV a] with x h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, h3, h4, h5]
  exact norm_field_sub_le hθ (hA x) (hF x) _

/-- **Operators of frames tending to a frame tend to its operator**, through the changes of
functions and jets. -/
theorem eventually_norm_sub_le_of_near_frame {α : Type*} {l : Filter α}
    {e' : α → Fin 3 → (x : M) → TangentSpace I x} {he' : ∀ n, IsLocalFrameOn I E ∞ (e' n) univ}
    {S : ℝ≥0} (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖)
    {U : ∀ n, Lp TripleSpace 2 (frameVolume e) ≃L[ℝ] Lp TripleSpace 2 (frameVolume (e' n))}
    {V : ∀ n, ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ (he' n))}
    (hU : ∀ n F, U n F =ᵐ[frameVolume (e' n)] F)
    (hV : ∀ n J, ∀ᵐ x ∂frameVolume (e' n),
      (V n J).1 x = jetMatrix (frameMatrix he (e' n) x) (J.1 x))
    {T : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {T' : ∀ n, ↥(frameSobolevJets V₈ (he' n)) →L[ℝ] Lp TripleSpace 2 (frameVolume (e' n))}
    {F : M → V₈ →L[ℝ] TripleSpace} {F' : α → M → V₈ →L[ℝ] TripleSpace}
    (hT : ∀ J, T J =ᵐ[frameVolume e] fun x => principalCLM (J.1 x) + F x (J.1 x).1)
    (hT' : ∀ n J, T' n J =ᵐ[frameVolume (e' n)]
      fun x => principalCLM (J.1 x) + F' n x (J.1 x).1)
    (hnear : ∀ η > 0, ∀ᶠ n in l, frameVolume (e' n) ≤ ENNReal.ofReal 2 • frameVolume e ∧
      (∀ x i k, |frameMatrix he (e' n) x i k - (1 : Matrix (Fin 3) (Fin 3) ℝ) i k| ≤ η) ∧
      ∃ r : M → ℝ, AEStronglyMeasurable r (frameVolume (e' n)) ∧
        eLpNorm r 4 (frameVolume (e' n)) ≤ ENNReal.ofReal η ∧
        ∀ x, ‖F' n x - F x‖ ≤ η + r x) :
    ∀ θ > 0, ∀ᶠ n in l, ∀ a, ‖T' n (V n a) - U n (T a)‖ ≤ θ * ‖a‖ := by
  intro θ hθ
  have hp := ContinuousLinearMap.opNorm_nonneg
    (principalCLM : V₈ × (Fin 3 → V₈) →L[ℝ] TripleSpace)
  set κ := 2 * (3 * ‖(principalCLM : V₈ × (Fin 3 → V₈) →L[ℝ] TripleSpace)‖ + 1 + S)
  have hκ : 0 < κ := by positivity
  refine (hnear (θ / κ) (div_pos hθ hκ)).mono fun n ⟨hν, hA, r, hr, hr4, hF⟩ a => ?_
  refine (norm_sub_le_of_near_frame hν hsob (hU n) (hV n) hT (hT' n) (div_pos hθ hκ).le hA hr hr4
    hF a).trans (le_of_eq ?_)
  rw [mul_div_cancel₀ θ hκ.ne']

variable {u : (x : M) → TangentSpace I x} {c : M → ℍ[ℝ] × (Fin 3 → ℝ)}
  {D : M → TripleSpace →L[ℝ] TripleSpace}

omit [SigmaCompactSpace M] in
/-- **An operator with a further field of order zero**, in values. -/
theorem coeFn_boundedLinearization_add_eq (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
    (hD : MemLp D ∞ (frameVolume e)) (J : ↥(frameSobolevJets V₈ he)) :
    (boundedLinearization he u c hc + fieldMulL (frameVolume e) D hD ∘L tripleIncl he) J
      =ᵐ[frameVolume e] fun x => principalCLM (J.1 x) +
        (linearizationField he u c x + D x ∘L (tripleEquiv : V₈ →L[ℝ] TripleSpace)) (J.1 x).1 := by
  rw [_root_.add_apply, ContinuousLinearMap.comp_apply]
  filter_upwards [Lp.coeFn_add (boundedLinearization he u c hc J)
      (fieldMulL (frameVolume e) D hD (tripleIncl he J)), coeFn_boundedLinearization_eq hc J,
    coeFn_fieldMulL hD (tripleIncl he J), coeFn_tripleIncl he J] with x h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, h3, h4, _root_.add_apply, ContinuousLinearMap.comp_apply]
  exact add_assoc _ _ _

/-- **Operators with further fields of order zero tend to theirs**, when the sums of the fields
do. -/
theorem eventually_norm_perturbed_sub_le_of_near_frame {α : Type*} {l : Filter α}
    {e' : α → Fin 3 → (x : M) → TangentSpace I x} {he' : ∀ n, IsLocalFrameOn I E ∞ (e' n) univ}
    {u' : α → (x : M) → TangentSpace I x} {c' : α → M → ℍ[ℝ] × (Fin 3 → ℝ)}
    {D' : α → M → TripleSpace →L[ℝ] TripleSpace}
    {S : ℝ≥0} (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖)
    {U : ∀ n, Lp TripleSpace 2 (frameVolume e) ≃L[ℝ] Lp TripleSpace 2 (frameVolume (e' n))}
    {V : ∀ n, ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ (he' n))}
    (hU : ∀ n F, U n F =ᵐ[frameVolume (e' n)] F)
    (hV : ∀ n J, ∀ᵐ x ∂frameVolume (e' n),
      (V n J).1 x = jetMatrix (frameMatrix he (e' n) x) (J.1 x))
    (hc : MemLp (linearizationField he u c) ∞ (frameVolume e)) (hD : MemLp D ∞ (frameVolume e))
    (hc' : ∀ n, MemLp (linearizationField (he' n) (u' n) (c' n)) ∞ (frameVolume (e' n)))
    (hD' : ∀ n, MemLp (D' n) ∞ (frameVolume (e' n)))
    (hnear : ∀ η > 0, ∀ᶠ n in l, frameVolume (e' n) ≤ ENNReal.ofReal 2 • frameVolume e ∧
      (∀ x i k, |frameMatrix he (e' n) x i k - (1 : Matrix (Fin 3) (Fin 3) ℝ) i k| ≤ η) ∧
      ∀ x, ‖(linearizationField (he' n) (u' n) (c' n) x +
          D' n x ∘L (tripleEquiv : V₈ →L[ℝ] TripleSpace)) -
        (linearizationField he u c x + D x ∘L (tripleEquiv : V₈ →L[ℝ] TripleSpace))‖ ≤ η) :
    ∀ θ > 0, ∀ᶠ n in l, ∀ a,
      ‖(boundedLinearization (he' n) (u' n) (c' n) (hc' n) +
          fieldMulL (frameVolume (e' n)) (D' n) (hD' n) ∘L tripleIncl (he' n)) (V n a) -
        U n ((boundedLinearization he u c hc + fieldMulL (frameVolume e) D hD ∘L tripleIncl he)
          a)‖ ≤ θ * ‖a‖ :=
  eventually_norm_sub_le_of_near_frame hsob hU hV (coeFn_boundedLinearization_add_eq hc hD)
    (fun n => coeFn_boundedLinearization_add_eq (hc' n) (hD' n))
    fun η hη => (hnear η hη).mono fun n hn => ⟨hn.1, hn.2.1, fun _ => (0 : ℝ),
      aestronglyMeasurable_const, by simp,
      fun x => (hn.2.2 x).trans (le_add_of_nonneg_right le_rfl)⟩

end SeibergWitten.Cylinder

end
