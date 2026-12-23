/-
Pairs of a one-form and a spinor for a metric which is near the given one.
-/
import Canon.Lemmas.MonopoleFloer.Levels.MovingEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.NearBundles
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Equation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Change

/-!
# Pairs for near metrics

If two Riemannian metrics on a four-manifold and their Levi-Civita connections are near each other
everywhere, then the bundles of pairs are near each other.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.exists_isNear_stretch`: these bundles.
-/

open scoped ContDiff Quaternion NNReal Topology
open Filter WithLp

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The action of a skew matrix on pairs. -/
private def skewMap (B : Matrix (Fin 4) (Fin 4) ℝ) : PairSpace →L[ℝ] PairSpace :=
  (prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘L
    (Matrix.toEuclideanCLM (𝕜 := ℝ) B).prodMap (ContinuousLinearMap.mul ℝ ℍ[ℝ] (leftPart B)) ∘L
      (prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap

private theorem continuous_skewMap : Continuous skewMap :=
  continuous_clm_apply.2 fun p => (prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp
    (((PiLp.continuous_toLp 2 _).comp
      (continuous_id.matrix_mulVec (continuous_const (y := ofLp p.fst)))).prodMk
        (leftPart.continuous_of_finiteDimensional.mul continuous_const))

private theorem skewMap_apply (B : Matrix (Fin 4) (Fin 4) ℝ) (p : PairSpace) :
    skewMap B p = toLp 2 (toLp 2 (B.mulVec p.fst), leftPart B * p.snd) := rfl

private theorem skewMap_zero : skewMap 0 = 0 := by
  ext p
  simp [skewMap_apply]

/-- The change of the covariant derivatives by a matrix. -/
private def gradientChange (m : Matrix (Fin 4) (Fin 4) ℝ) :
    (PiLp 2 fun _ : Fin 4 => PairSpace) →L[ℝ] PiLp 2 fun _ : Fin 4 => PairSpace :=
  MetricBundle.gradientMap m (.id ℝ PairSpace) - .id ℝ _

private theorem continuous_gradientChange : Continuous gradientChange :=
  (MetricBundle.continuous_gradientMap continuous_const).sub continuous_const

private theorem gradientChange_one : gradientChange 1 = 0 :=
  sub_eq_zero.2 <| ContinuousLinearMap.ext fun a => PiLp.ext fun i => by
    rw [MetricBundle.gradientMap_apply]
    simp [Matrix.one_apply]

/-- Matrices near one, and small skew matrices. -/
private theorem eventually_norm_lt {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    (∀ᶠ m in 𝓝 1, ‖gradientChange m‖ < ε ∧ m.det < 1 + δ ∧ m.det⁻¹ < 1 + δ) ∧
      ∀ᶠ B : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ in 𝓝 0, ∀ i, ‖skewMap (B i)‖ < ε := by
  have h1 : ContinuousAt (fun m : Matrix (Fin 4) (Fin 4) ℝ => m.det) 1 :=
    (continuous_id.matrix_det).continuousAt
  refine ⟨((continuous_gradientChange.norm.tendsto 1).eventually_lt_const ?_).and
    ((h1.eventually_lt_const ?_).and ((h1.inv₀ ?_).eventually_lt_const ?_)),
      eventually_all.2 fun i => ((continuous_skewMap.comp (continuous_apply i)).norm.tendsto
        0).eventually_lt_const ?_⟩
  · rwa [gradientChange_one, norm_zero]
  · simpa using hδ
  · simp
  · rw [Pi.inv_apply, Matrix.det_one, inv_one]
    linarith
  · rwa [Function.comp_apply, Pi.zero_apply, skewMap_zero, norm_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

namespace SpincBundle

/-- The covariant derivatives of pairs for another metric. -/
private theorem deriv_pairs_stretch (S : SpincBundle T) (G : T.Stretch) {u : M → PairSpace} {x : M}
    (hu : S.pairs.IsSmooth u) (i : Fin 4) : (S.stretch G).pairs.deriv i u x =
      ∑ j, G.toFun x i j • S.pairs.deriv j u x - skewMap (stretchForm G i x) (u x) := by
  have h1 (j : Fin 4) := MetricBundle.deriv_prod (hu.isDiffAt x) j
  refine (MetricBundle.deriv_prod ((isSmooth_pairs_stretch.2 hu).isDiffAt x) i).trans ?_
  rw [deriv_forms_stretch, S.deriv_stretch_plus]
  refine Eq.trans ?_ (congrArg (· - _)
    (Finset.sum_congr rfl fun j _ => congrArg (G.toFun x i j • ·) (h1 j).symm))
  simp only [← toLp_smul, ← toLp_sum, Prod.smul_mk, ← prod_mk_sum]
  rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- **Pairs for near metrics** are near each other. -/
theorem exists_isNear_stretch (S : SpincBundle T) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ U ∈ 𝓝 (1, 0), ∀ {G : T.Stretch}, (∀ x, (G.toFun x, fun i => stretchForm G i x) ∈ U) →
      S.pairs.IsNear (S.stretch G).pairs δ := by
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ 4 * ε ≤ δ ∧ 4 * ε ≤ 1 := by
    refine ⟨min δ 1 / 4, by positivity, ?_, ?_⟩ <;> rw [mul_div_cancel₀ _ four_ne_zero]
    exacts [min_le_left _ _, min_le_right _ _]
  obtain ⟨h1, h2⟩ := eventually_norm_lt (NNReal.coe_pos.2 hδ) hε
  refine ⟨_, h1.prod_nhds h2, fun {G} hG => ?_⟩
  obtain ⟨h4, h5⟩ := MetricFrame.Stretch.volume_le_smul (G := G) (C := 1 + δ) fun x =>
    ⟨(hG x).1.2.1.le, (hG x).1.2.2.le⟩
  have h6 {u : M → PairSpace} (x : M) (hu : S.pairs.IsSmooth u) :
      ‖(S.stretch G).pairs.gradient u x - S.pairs.gradient u x‖ ≤
        2 * ε * (‖S.pairs.gradient u x‖ + ‖u x‖) := by
    have e : (S.stretch G).pairs.gradient u x - S.pairs.gradient u x =
        gradientChange (G.toFun x) (S.pairs.gradient u x) -
          toLp 2 fun i => skewMap (stretchForm G i x) (u x) := PiLp.ext fun i => by
      have h7 : gradientChange (G.toFun x) (S.pairs.gradient u x) i =
          ∑ j, G.toFun x i j • S.pairs.deriv j u x - S.pairs.deriv i u x :=
        congrArg (· - S.pairs.deriv i u x) (MetricBundle.gradientMap_apply (G.toFun x)
          (.id ℝ PairSpace) (S.pairs.gradient u x) i)
      refine (congrArg (· - S.pairs.deriv i u x) (S.deriv_pairs_stretch G hu i)).trans ?_
      rw [PiLp.sub_apply, h7, sub_right_comm]
    have h7 : ‖(toLp 2 fun i => skewMap (stretchForm G i x) (u x) :
        PiLp 2 fun _ : Fin 4 => PairSpace)‖ ≤ √(4 : ℕ) * (ε * ‖u x‖) :=
      MetricBundle.norm_le_of_forall (by positivity) fun i =>
        (skewMap _).le_of_opNorm_le ((hG x).2 i).le _
    have h8 : √(4 : ℕ) = 2 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
      norm_num
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add ((gradientChange _).le_of_opNorm_le
      (hG x).1.1.le _) h7).trans ?_)
    rw [h8]
    nlinarith [mul_nonneg hε.le (norm_nonneg (S.pairs.gradient u x))]
  refine ⟨h4, h5, isSmooth_pairs_stretch, fun {u} x hu => ?_, fun {u} x hu => ?_⟩
  · refine (h6 x hu).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have h7 := h6 x hu
    have h8 := norm_le_norm_add_norm_sub' (S.pairs.gradient u x) ((S.stretch G).pairs.gradient u x)
    rw [norm_sub_rev] at h8
    have h9 := norm_nonneg (u x)
    have h10 := norm_nonneg ((S.stretch G).pairs.gradient u x)
    have h11 := norm_nonneg (S.pairs.gradient u x)
    have h12 : ‖S.pairs.gradient u x‖ ≤ 2 * ‖(S.stretch G).pairs.gradient u x‖ + ‖u x‖ := by
      nlinarith
    refine h7.trans ?_
    nlinarith

end SpincBundle

end FurtherProofs.MonopoleKnot
