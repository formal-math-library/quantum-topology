/-
The nearest point of an orbit of exponentials to a given configuration, in square mean.
-/
import Canon.Lemmas.Manifold.FrameHodge.ExactPart
import Canon.Lemmas.SeibergWitten.Compactness.Poincare
import Canon.Lemmas.SeibergWitten.Compactness.UniformBound
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.SliceFixing.Minimiser
import Canon.Lemmas.SeibergWitten.Invariance.Sign.Blocks
import Canon.Lemmas.SeibergWitten.FrameForm
import Canon.Lemmas.SeibergWitten.Invariance.Sign.Blocks.Core

/-!
# The orbit of `exp (i f)` in square mean

On a closed connected framed three-manifold the square mean distance of `(exp (-i f) ψ, b + 2 df)`
from `(ψ₀, 0)` attains its minimum at some `f` of class `L²_1`, by the inequality of
Poincaré and periodicity in `f`, and there the first order condition holds.  A weak solution of
the equation of Laplace is of class `L²_2`.

## Main results

* `SeibergWitten.Cylinder.exists_periodic_normalisation`: functions normalised modulo `2 π`.
* `SeibergWitten.Cylinder.exists_orbit_minimiser`: the minimiser.
* `SeibergWitten.Cylinder.memFrameL2Sobolev_two_of_weakLaplace`: regularity.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion RealInnerProductSpace
open Set Filter Manifold Quaternion MeasureTheory Module Manifold.SobolevEmbedding
open Manifold.FrameHodge (reCoord imCoord imCoords smoothJet)

noncomputable section

namespace SeibergWitten.Cylinder

/-- A one-form is bounded by the imaginary quaternion with its components. -/
theorem norm_le_norm_imQCLM (v : Fin 3 → ℝ) : ‖v‖ ≤ ‖imQCLM v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    have hu : ‖imQ (Pi.single i 1)‖ = 1 := by
      have h : ‖imQ (Pi.single i 1)‖ * ‖imQ (Pi.single i 1)‖ = 1 := by
        rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
        fin_cases i <;> simp [imQ]
      nlinarith [norm_nonneg (imQ (Pi.single i 1))]
    have h := abs_real_inner_le_norm (Manifold.FrameHodge.unit i) (imQCLM v)
    rw [show ⟪Manifold.FrameHodge.unit i, imQCLM v⟫ = imCoord i (imQCLM v) from rfl,
      FrameHodge.imCoord_imQCLM, show ‖Manifold.FrameHodge.unit i‖ = 1 from hu, one_mul] at h
    rwa [Real.norm_eq_abs]

/-- The first order condition at a minimum of a sum of two squares. -/
theorem inner_add_inner_eq_zero_of_min {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {v : ℝ → W} {D a a' : W} {C : ℝ}
    (hv : ∀ t, ‖v t - v 0 - t • D‖ ≤ C * t ^ 2)
    (hmin : ∀ t, ‖v 0‖ ^ 2 + ‖a‖ ^ 2 ≤ ‖v t‖ ^ 2 + ‖a + t • a'‖ ^ 2) :
    ⟪v 0, D⟫ + ⟪a, a'⟫ = 0 := by
  have hd : HasDerivAt v D 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have h : (fun t : ℝ => t ^ 2) =o[𝓝 0] fun t : ℝ => t := by
      simpa using Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (show 1 < 2 by norm_num)
    refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound C ?_) h
    refine Eventually.of_forall fun t => ?_
    simpa [abs_of_nonneg (sq_nonneg t)] using hv t
  have ha : HasDerivAt (fun t : ℝ => a + t • a') a' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a').const_add a
  have h := IsLocalMin.hasDerivAt_eq_zero
    (Eventually.of_forall fun t => by simpa using hmin t) (hd.norm_sq.add ha.norm_sq)
  simp only [zero_smul, add_zero] at h
  linarith

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

omit [T2Space M] in
/-- Against the differential of a smooth function a one-form is minus its divergence. -/
theorem integral_sum_mul_frameDeriv (he : IsLocalFrameOn I E ∞ e univ)
    (B : ↥(frameSobolevJets (Fin 3 → ℝ) he)) {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w) :
    ∫ x, ∑ i, (B.1 x).1 i * frameDeriv e i w x ∂frameVolume e =
      -∫ x, w x * ∑ i, ((B.1 x).2 i i + frameDivergence he i x * (B.1 x).1 i) ∂frameVolume e := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨hm, hmi⟩ := memLp_oneFormJet B
  have hI : ∀ {p : M → ℝ} {g : M → ℝ}, Continuous p → MemLp g 2 (frameVolume e) →
      Integrable (fun x => p x * g x) (frameVolume e) := fun {p g} hp hg => by
    obtain ⟨C, hC⟩ := (isCompact_range hp.norm).bddAbove
    exact (hg.integrable one_le_two).bdd_mul hp.aestronglyMeasurable
      (ae_of_all _ fun x => hC ⟨x, rfl⟩)
  have hd : ∀ i, Continuous (frameDeriv e i w) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hw (by simp)
  have hcomp : ∀ i, IsWeakFrameDeriv he i (fun x => (B.1 x).1 i) fun x => (B.1 x).2 i i :=
    fun i => (B.2 i).clm_comp (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)
  have hkey : ∀ i, ∫ x, (B.1 x).1 i * frameDeriv e i w x ∂frameVolume e =
      -∫ x, w x * ((B.1 x).2 i i + frameDivergence he i x * (B.1 x).1 i) ∂frameVolume e := by
    intro i
    have hB := memLp_component hm i
    have hB2 := memLp_component (hmi i) i
    have h1 : Integrable (fun x => w x * frameDivergence he i x * (B.1 x).1 i) (frameVolume e) :=
      hI (hw.continuous.mul (continuous_frameDivergence he i)) hB
    have h2 := hI (hd i) hB
    obtain ⟨-, -, h⟩ := hcomp i w hw (HasCompactSupport.of_compactSpace w)
    simp only [smul_eq_mul] at h
    rw [integral_congr_ae (f := fun x =>
        w x * ((B.1 x).2 i i + frameDivergence he i x * (B.1 x).1 i))
        (g := fun x => w x * (B.1 x).2 i i
        + (w x * frameDivergence he i x) * (B.1 x).1 i) (ae_of_all _ fun x => by ring),
      integral_add (hI hw.continuous hB2) h1, h]
    rw [integral_congr_ae (g := fun x => frameDeriv e i w x * (B.1 x).1 i
        + (w x * frameDivergence he i x) * (B.1 x).1 i) (f := fun x =>
        (frameDeriv e i w x + frameDivergence he i x * w x) * (B.1 x).1 i)
      (ae_of_all _ fun x => by ring), integral_add h2 h1]
    rw [integral_congr_ae (f := fun x => (B.1 x).1 i * frameDeriv e i w x)
      (g := fun x => frameDeriv e i w x * (B.1 x).1 i) (ae_of_all _ fun x => mul_comm _ _)]
    ring
  rw [integral_finsetSum _ fun i _ => (hI (hd i) (memLp_component hm i)).congr
      (ae_of_all _ fun x => mul_comm _ _)]
  simp only [hkey, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => ((hI hw.continuous (memLp_component (hmi i) i)).add
      (hI (hw.continuous.mul (continuous_frameDivergence he i)) (memLp_component hm i))).congr
      (ae_of_all _ fun x => by simp; ring),
    Finset.sum_neg_distrib]

/-- **A weak solution of the equation of Laplace is of class `L²_2`.** -/
theorem memFrameL2Sobolev_two_of_weakLaplace (he : IsLocalFrameOn I E ∞ e univ)
    (J : ↥(frameSobolevJets ℝ he)) {k : M → ℝ} (hk : MemLp k 2 (frameVolume e))
    (h : ∀ w : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ w →
      ∫ x, ∑ i, (J.1 x).2 i * frameDeriv e i w x ∂frameVolume e =
        ∫ x, k x * w x ∂frameVolume e) :
    MemFrameL2Sobolev he 2 fun x => (J.1 x).1 := by
  obtain ⟨L, hL⟩ := exists_jetComp he ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℍ[ℝ]))
  have hg : MemLp (fun x => (J.1 x).2) 2 (frameVolume e) :=
    (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ)).comp_memLp' (Lp.memLp J.1)
  set q : M → ℍ[ℝ] := fun x => imQCLM (J.1 x).2
  have hq : MemLp q 2 (frameVolume e) := imQCLM.comp_memLp' hg
  have hk' : MemLp (fun x => FrameHodge.mk (k x) 0) 2 (frameVolume e) :=
    (((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℍ[ℝ])).comp_memLp' hk).ae_eq
      (ae_of_all _ fun x => by simp [FrameHodge.mk, Algebra.smul_def, show imQ (0 : Fin 3 → ℝ) = 0 from
        map_zero imQCLM])
  obtain ⟨D, hD, -⟩ := FrameHodge.exists_jet_of_weak he hq hk' fun φ hφ => by
    set g : M → ℝ := fun x => reCoord (φ x)
    set c : M → Fin 3 → ℝ := fun x => imCoords (φ x)
    have hgs : ContMDiff I 𝓘(ℝ) ∞ g := reCoord.contMDiff.comp hφ
    have hc : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ c := imCoords.contMDiff.comp hφ
    have hdgc :=
      (FrameHodge.contMDiff_imQCLM (FrameHodge.contMDiff_frameDeriv_pi he hgs)).continuous
    have hzc := (FrameHodge.contMDiff_imQCLM (FrameHodge.contMDiff_frameCurl_pi he hc)).continuous
    have hsig : ∀ x, ⟪q x, FrameHodge.signature he φ x⟫ =
        ⟪q x, imQCLM fun l => frameCurl he (fun i y => c y i) l x⟫ +
          ⟪q x, imQCLM fun l => frameDeriv e l g x⟫ := fun x => by
      rw [FrameHodge.signature_eq_mk he (hφ.mdifferentiableAt (by simp)),
        FrameHodge.inner_eq_coord, FrameHodge.inner_eq_coord, FrameHodge.inner_eq_coord]
      simp only [q, FrameHodge.reCoord_mk, FrameHodge.imCoord_mk, FrameHodge.reCoord_imQCLM,
        FrameHodge.imCoord_imQCLM, zero_mul, zero_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by
        simp only [g, c, FrameHodge.imCoords_apply]
        ring
    have hcurl : ∫ x, ⟪q x, imQCLM fun l => frameCurl he (fun i y => c y i) l x⟫
        ∂frameVolume e = 0 := by
      refine Eq.trans (integral_congr_ae ((hL J).mono fun x hx => ?_))
        (FrameHodge.integral_inner_realDeriv_frameCurl he (L J) hc)
      simp [q, hx, FrameHodge.reCoord_apply]
    rw [integral_congr_ae (ae_of_all _ hsig),
      integral_add (FrameHodge.integrable_inner_continuous he hq hzc)
        (FrameHodge.integrable_inner_continuous he hq hdgc), hcurl, zero_add]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
      ((h g hgs).trans (integral_congr_ae (ae_of_all _ fun x => ?_)))
    · simp [q, FrameHodge.inner_eq_coord]
    · simp [g, FrameHodge.inner_eq_coord]
  obtain ⟨P, hP⟩ := exists_jetComp he imCoords
  set G := P D
  have hG : ∀ᵐ x ∂frameVolume e, (G.1 x).1 = (J.1 x).2 := by
    filter_upwards [hP D, hD] with x h1 h2
    rw [h1, h2]
    exact funext fun i => by simp [q]
  refine ⟨(ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).comp_memLp' (Lp.memLp J.1),
    fun i x => (J.1 x).2 i, fun i => ⟨J.2 i, memLp_component hg i, fun j x => (G.1 x).2 j i,
      fun j => ⟨?_, memLp_component ((memLp_oneFormJet G).2 j) i⟩⟩⟩
  exact ((G.2 j).clm_comp (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)).congr
    (hG.mono fun x hx => by simp [hx]) (ae_eq_refl _)

omit [T2Space M] [CompactSpace M] in
/-- The doubled differential of a function, as a quaternion, controls the jet. -/
theorem exists_doubledDifferential (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ A : ↥(frameSobolevJets ℝ he) →L[ℝ] Lp ℍ[ℝ] 2 (frameVolume e),
      (∀ J, A J =ᵐ[frameVolume e] fun x => imQCLM ((2 : ℝ) • (J.1 x).2)) ∧
      ∀ J, ‖J‖ ≤ 1 * (‖A J‖ + ‖jetValue he ℝ J‖) := by
  set A₀ : ℝ × (Fin 3 → ℝ) →L[ℝ] ℍ[ℝ] :=
    imQCLM.comp ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))
  set A := (A₀.compLpL 2 (frameVolume e)).comp (frameSobolevJets ℝ he).subtypeL
  have hA : ∀ J, A J =ᵐ[frameVolume e] fun x => imQCLM ((2 : ℝ) • (J.1 x).2) := fun J =>
    A₀.coeFn_compLp J.1
  refine ⟨A, hA, fun J => ?_⟩
  rw [one_mul]
  show ‖J.1‖ ≤ _
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def,
    ← ENNReal.toReal_add (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨Lp.eLpNorm_ne_top _,
    Lp.eLpNorm_ne_top _⟩) (le_trans
      (eLpNorm_mono_ae_real (g := fun x => ‖A J x‖ + ‖jetValue he ℝ J x‖) ?_)
      ((eLpNorm_add_le (Lp.aestronglyMeasurable _).norm (Lp.aestronglyMeasurable _).norm
        one_le_two).trans (le_of_eq (by rw [eLpNorm_norm, eLpNorm_norm]))))
  filter_upwards [hA J, coeFn_jetValue he J] with x h1 h2
  rw [h1, h2, map_smul, norm_smul, Prod.norm_def]
  refine max_le (le_add_of_nonneg_left (by positivity)) ?_
  exact ((norm_le_norm_imQCLM _).trans (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))).trans
    (le_add_of_nonneg_right (norm_nonneg _))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M] [ChartedSpace H M]
  [TopologicalSpace M] [MeasurableSpace M] in
/-- An integer multiple of a period brings a number within one period of zero. -/
theorem exists_int_abs_add_mul_le {p : ℝ} (hp : 0 < p) (a : ℝ) : ∃ k : ℤ, |a + k * p| ≤ p := by
  refine ⟨-⌊a / p⌋, ?_⟩
  have e : a + ((-⌊a / p⌋ : ℤ) : ℝ) * p = Int.fract (a / p) * p := by
    simp only [Int.fract, Int.cast_neg]
    field_simp
    ring
  rw [e, abs_of_nonneg (mul_nonneg (Int.fract_nonneg _) hp.le)]
  exact mul_le_of_le_one_left hp.le (Int.fract_lt_one _).le

/-- **Normalisation modulo `2 π`**: adding a multiple of `2 π` bounds a function of class `L²_1`
by its differential. -/
theorem exists_periodic_normalisation [ConnectedSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    {A : ↥(frameSobolevJets ℝ he) →L[ℝ] Lp ℍ[ℝ] 2 (frameVolume e)}
    (hA : ∀ J, A J =ᵐ[frameVolume e] fun x => imQCLM ((2 : ℝ) • (J.1 x).2))
    (hest : ∀ J, ‖J‖ ≤ 1 * (‖A J‖ + ‖jetValue he ℝ J‖)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ J, ∃ J', A J' = A J ∧
      (∃ k : ℤ, jetValue he ℝ J' =ᵐ[frameVolume e] fun x =>
        jetValue he ℝ J x + 2 * Real.pi * k) ∧ ‖J'‖ ≤ C * (1 + ‖A J‖) := by
  have := isFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  have := completeSpace_frameSobolevJets (V := ℝ) he
  set K := jetValue he ℝ
  set one : Lp ℝ 2 (frameVolume e) := (memLp_const (1 : ℝ)).toLp _
  have hone : one =ᵐ[frameVolume e] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
  have hone0 : one ≠ 0 := fun h => by
    rw [Lp.eq_zero_iff_ae_eq_zero] at h
    obtain ⟨x, hx⟩ := (hone.symm.trans h).exists
    exact one_ne_zero hx
  obtain ⟨CP, hCP0, hCP⟩ := exists_norm_le_of_forall_eq_zero
    (D := (⊤ : Submodule ℝ ↥(frameSobolevJets ℝ he))) isClosed_univ (T := A)
    (isCompactOperator_jetValue he) zero_le_one (fun J _ => hest J)
    (π := (innerSL ℝ one).comp K) fun J _ h0 hπ => by
      have hd : ∀ᵐ x ∂frameVolume e, (J.1 x).2 = 0 := by
        filter_upwards [hA J, Lp.eq_zero_iff_ae_eq_zero.1 h0] with x h1 h2
        refine norm_le_zero_iff.1 ?_
        have h3 : imQCLM ((2 : ℝ) • (J.1 x).2) = 0 := h1.symm.trans h2
        have h4 := norm_le_norm_imQCLM ((2 : ℝ) • (J.1 x).2)
        rw [h3, norm_zero, norm_smul, Real.norm_two] at h4
        linarith [norm_nonneg (J.1 x).2]
      obtain ⟨r, hr⟩ := ae_eq_const_of_frameSobolevJets he J hd
      have hKJ : K J = r • one := Lp.ext (by
        filter_upwards [coeFn_jetValue he J, hr, Lp.coeFn_smul r one, hone] with x h1 h2 h3 h4
        rw [show K J x = _ from h1, h2, h3, Pi.smul_apply, h4, smul_eq_mul, mul_one])
      have hr0 : r = 0 := by
        rw [ContinuousLinearMap.comp_apply, hKJ, innerSL_apply_apply, real_inner_smul_right,
          real_inner_self_eq_norm_sq] at hπ
        exact (mul_eq_zero.1 hπ).resolve_right (pow_ne_zero _ (norm_ne_zero_iff.2 hone0))
      exact injective_jetValue he (by rw [show jetValue he ℝ J = r • one from hKJ, hr0, zero_smul,
        map_zero])
  set O := smoothJet he (contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := (1 : ℝ)) (n := ∞))
  have hO := FrameHodge.coeFn_smoothJet he
    (contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := (1 : ℝ)) (n := ∞))
  have hKO : K O = one := Lp.ext (by
    filter_upwards [coeFn_jetValue he O, hO, hone] with x h1 h2 h3
    rw [show K O x = _ from h1, h2, h3])
  have hAO : A O = 0 := Lp.ext (by
    filter_upwards [hA O, hO, Lp.coeFn_zero ℍ[ℝ] 2 (frameVolume e)] with x h1 h2 h3
    rw [h1, h2, h3]
    simp [frameDeriv_fun_const, Pi.zero_def.symm])
  set p := 2 * Real.pi * ‖one‖ ^ 2
  have hp : 0 < p := by
    have := norm_pos_iff.2 hone0
    positivity
  refine ⟨CP * (1 + p), by positivity, fun J => ?_⟩
  obtain ⟨k, hk⟩ := exists_int_abs_add_mul_le hp ⟪one, K J⟫
  refine ⟨J + (2 * Real.pi * k) • O, by rw [map_add, map_smul, hAO, smul_zero, add_zero],
    ⟨k, ?_⟩, ?_⟩
  · rw [map_add, map_smul, hKO]
    filter_upwards [Lp.coeFn_add (K J) ((2 * Real.pi * k) • one),
      Lp.coeFn_smul (2 * Real.pi * (k : ℝ)) one, hone] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, smul_eq_mul, mul_one]
  · have hAJ : A (J + (2 * Real.pi * k) • O) = A J := by
      rw [map_add, map_smul, hAO, smul_zero, add_zero]
    have hπ : ((innerSL ℝ one).comp K) (J + (2 * Real.pi * k) • O) =
        inner ℝ one (K J) + k * p := by
      show inner ℝ one (K (J + (2 * Real.pi * k) • O)) = _
      rw [map_add, map_smul, hKO, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      simp only [p]
      ring
    have h := hCP (J + (2 * Real.pi * k) • O) trivial
    rw [hAJ, hπ, Real.norm_eq_abs] at h
    refine h.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hCP0
    nlinarith [norm_nonneg (A J)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [T2Space M] [CompactSpace M] [IsManifold I ∞ M] [ChartedSpace H M] in
/-- **The phase as a map of square integrable functions**, Lipschitz for a bounded spinor. -/
theorem exists_phaseLp {μ : Measure M} {n : M → Fin 3 → ℝ} (hn : Continuous n)
    (hn1 : ∀ x, n x 0 ^ 2 + n x 1 ^ 2 + n x 2 ^ 2 = 1) {ψ ψ₀ : M → ℍ[ℝ]} (hψ : MemLp ψ 2 μ)
    (hψ₀ : MemLp ψ₀ 2 μ) {B : ℝ} (hB : 0 ≤ B) (hψB : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ B) :
    ∃ G : Lp ℝ 2 μ → Lp ℍ[ℝ] 2 μ, LipschitzWith (Real.toNNReal B) G ∧
      ∀ f, G f =ᵐ[μ] fun x =>
        spinorSMul (n x) (Complex.exp (-(f x * Complex.I))) (ψ x) - ψ₀ x := by
  have hRm : ∀ f : Lp ℝ 2 μ,
      MemLp (fun x => spinorSMul (n x) (Complex.exp (-(f x * Complex.I))) (ψ x) - ψ₀ x) 2 μ :=
    fun f => MemLp.sub (hψ.of_le (continuous_phase.comp_aestronglyMeasurable
      (hn.aestronglyMeasurable.prodMk ((Lp.aestronglyMeasurable f).prodMk hψ.1)))
      (ae_of_all _ fun x => by simp [norm_spinorSMul_eq (hn1 x), Complex.norm_exp])) hψ₀
  refine ⟨fun f => (hRm f).toLp _, LipschitzWith.of_dist_le_mul fun f g => ?_,
    fun f => MemLp.coeFn_toLp _⟩
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hB]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub ((hRm f).toLp _) ((hRm g).toLp _), (hRm f).coeFn_toLp,
    (hRm g).coeFn_toLp, Lp.coeFn_sub f g, hψB] with x h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply, sub_sub_sub_cancel_right, Real.norm_eq_abs]
  exact (norm_phase_sub_le (hn1 x) _ _ _).trans ((mul_comm _ _).trans_le
    (mul_le_mul_of_nonneg_right h5 (abs_nonneg _)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [T2Space M] [IsManifold I ∞ M] [ChartedSpace H M] in
/-- **The phase along a line**, to second order. -/
theorem exists_phase_derivative {μ : Measure M} [IsFiniteMeasure μ] {n : M → Fin 3 → ℝ}
    (hn : Continuous n) (hn1 : ∀ x, n x 0 ^ 2 + n x 1 ^ 2 + n x 2 ^ 2 = 1) {ψ ψ₀ : M → ℍ[ℝ]}
    (hψ : MemLp ψ 2 μ) {B : ℝ} (hB : 0 ≤ B) (hψB : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ B)
    {G : Lp ℝ 2 μ → Lp ℍ[ℝ] 2 μ}
    (hG : ∀ f, G f =ᵐ[μ] fun x =>
      spinorSMul (n x) (Complex.exp (-(f x * Complex.I))) (ψ x) - ψ₀ x)
    (f g : Lp ℝ 2 μ) {w : M → ℝ} (hw : Continuous w) (hgw : g =ᵐ[μ] w) :
    ∃ (D : Lp ℍ[ℝ] 2 μ) (C : ℝ),
      (D =ᵐ[μ] fun x =>
        w x • (spinorSMul (n x) (Complex.exp (-(f x * Complex.I))) (ψ x) * imQ (n x))) ∧
      ∀ t : ℝ, ‖G (f + t • g) - G f - t • D‖ ≤ C * t ^ 2 := by
  obtain ⟨W, hW⟩ := (isCompact_range hw.norm).bddAbove
  replace hW : ∀ x, |w x| ≤ max W 0 := fun x => (hW ⟨x, rfl⟩).trans (le_max_left _ _)
  set W' := max W 0
  have hW0 : 0 ≤ W' := le_max_right _ _
  have hDm : MemLp (fun x =>
      w x • (spinorSMul (n x) (Complex.exp (-(f x * Complex.I))) (ψ x) * imQ (n x))) 2 μ := by
    refine (hψ.const_smul W').of_le (hw.aestronglyMeasurable.smul
      ((continuous_phase.comp_aestronglyMeasurable (hn.aestronglyMeasurable.prodMk
        ((Lp.aestronglyMeasurable f).prodMk hψ.1))).mul
          (continuous_imQ.comp hn).aestronglyMeasurable)) (ae_of_all _ fun x => ?_)
    have hq : ‖imQ (n x)‖ = 1 := by simpa [spinorSMul] using norm_spinorSMul_eq (hn1 x) Complex.I 1
    rw [norm_smul, norm_mul, hq, mul_one, norm_spinorSMul_eq (hn1 x), Pi.smul_apply, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hW0]
    exact mul_le_mul (hW x) (by simp [Complex.norm_exp]) (by positivity) hW0
  refine ⟨hDm.toLp _, (measureUnivNNReal μ : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ * (3 * W' ^ 2 * B),
    hDm.coeFn_toLp, fun t => ?_⟩
  rw [mul_assoc]
  refine Lp.norm_le_of_ae_bound (by positivity) ?_
  filter_upwards [Lp.coeFn_sub (G (f + t • g) - G f) (t • hDm.toLp _),
    Lp.coeFn_sub (G (f + t • g)) (G f), hG (f + t • g), hG f, Lp.coeFn_smul t (hDm.toLp _),
    hDm.coeFn_toLp, Lp.coeFn_add f (t • g), Lp.coeFn_smul t g, hgw, hψB]
    with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4, h5, Pi.smul_apply, h6, h7, Pi.add_apply, h8,
    Pi.smul_apply, h9, smul_eq_mul, sub_sub_sub_cancel_right, smul_smul]
  refine (norm_phase_sub_linear_le (hn1 x) (t * w x) _ _).trans ?_
  rw [mul_pow]
  have hw2 : w x ^ 2 ≤ W' ^ 2 := by nlinarith [hW x, sq_abs (w x), abs_nonneg (w x)]
  calc 3 * (t ^ 2 * w x ^ 2) * ‖ψ x‖ ≤ 3 * (t ^ 2 * W' ^ 2) * B := by gcongr
    _ = _ := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M] [ChartedSpace H M]
  [TopologicalSpace M] [MeasurableSpace M] in
/-- The integrand of the first order condition at a point. -/
theorem inner_add_inner_eq (n : Fin 3 → ℝ) (φ ψ₀ : ℍ[ℝ]) (w : ℝ) (v d : Fin 3 → ℝ) :
    ⟪φ, w • ((φ + ψ₀) * imQ n)⟫ + ⟪imQCLM v, imQCLM ((2 : ℝ) • d)⟫ =
      w * ⟪φ, ψ₀ * imQ n⟫ + 2 * ∑ i, v i * d i := by
  have hskew : ⟪φ, φ * imQ n⟫ = 0 := by
    simp [Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  rw [real_inner_smul_right, add_mul, inner_add_right, hskew, zero_add]
  congr 1
  rw [FrameHodge.inner_eq_coord, Finset.mul_sum]
  simp only [FrameHodge.reCoord_imQCLM, FrameHodge.imCoord_imQCLM, Pi.smul_apply, smul_eq_mul,
    mul_zero, zero_add]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M] [ChartedSpace H M]
  [TopologicalSpace M] in
/-- Two squares of norms in `L²` as one integral. -/
theorem norm_sq_add_norm_sq {μ : Measure M} (u v : Lp ℍ[ℝ] 2 μ) :
    ‖u‖ ^ 2 + ‖v‖ ^ 2 = ∫ x, (‖u x‖ ^ 2 + ‖v x‖ ^ 2) ∂μ := by
  rw [norm_sq_lp, norm_sq_lp, integral_add (Lp.memLp u).norm.integrable_sq
    (Lp.memLp v).norm.integrable_sq]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M] [ChartedSpace H M]
  [TopologicalSpace M] in
/-- The phase is periodic. -/
theorem phaseLp_eq_of_period {μ : Measure M} {n : M → Fin 3 → ℝ} {ψ ψ₀ : M → ℍ[ℝ]}
    {G : Lp ℝ 2 μ → Lp ℍ[ℝ] 2 μ}
    (hG : ∀ f, G f =ᵐ[μ] fun x =>
      spinorSMul (n x) (Complex.exp (-(f x * Complex.I))) (ψ x) - ψ₀ x)
    {f g : Lp ℝ 2 μ} {k : ℤ} (hk : g =ᵐ[μ] fun x => f x + 2 * Real.pi * k) : G g = G f :=
  Lp.ext (by
    filter_upwards [hG g, hG f, hk] with x e1 e2 e3
    rw [e1, e2, e3]
    congr 2
    rw [← Complex.exp_periodic.sub_int_mul_eq k (x := -((f x : ℝ) * Complex.I))]
    congr 1
    push_cast
    ring)

/-- **The first order condition** at a minimum along the orbit. -/
theorem integral_firstVariation_eq_zero (he : IsLocalFrameOn I E ∞ e univ)
    {n : M → Fin 3 → ℝ} (hn : Continuous n) (hn1 : ∀ x, n x 0 ^ 2 + n x 1 ^ 2 + n x 2 ^ 2 = 1)
    {ψ ψ₀ : M → ℍ[ℝ]} {b : M → Fin 3 → ℝ} (hψ : MemLp ψ 2 (frameVolume e)) {B : ℝ}
    (hB : 0 ≤ B) (hψB : ∀ᵐ x ∂frameVolume e, ‖ψ x‖ ≤ B)
    {A : ↥(frameSobolevJets ℝ he) →L[ℝ] Lp ℍ[ℝ] 2 (frameVolume e)}
    (hA : ∀ J, A J =ᵐ[frameVolume e] fun x => imQCLM ((2 : ℝ) • (J.1 x).2))
    {G : Lp ℝ 2 (frameVolume e) → Lp ℍ[ℝ] 2 (frameVolume e)}
    (hG : ∀ f, G f =ᵐ[frameVolume e] fun x =>
      spinorSMul (n x) (Complex.exp (-(f x * Complex.I))) (ψ x) - ψ₀ x)
    {b' : Lp ℍ[ℝ] 2 (frameVolume e)} (hb' : b' =ᵐ[frameVolume e] fun x => imQCLM (b x))
    {J : ↥(frameSobolevJets ℝ he)}
    (hJ : ∀ J', ‖G (jetValue he ℝ J)‖ ^ 2 + ‖A J + b'‖ ^ 2 ≤
      ‖G (jetValue he ℝ J')‖ ^ 2 + ‖A J' + b'‖ ^ 2)
    {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w) :
    ∫ x, (w x * inner ℝ (spinorSMul (n x) (Complex.exp (-((J.1 x).1 * Complex.I))) (ψ x) - ψ₀ x)
          (ψ₀ x * imQ (n x))
        + 2 * ∑ i, (b x i + 2 * (J.1 x).2 i) * frameDeriv e i w x) ∂frameVolume e = 0 := by
  have := isFiniteMeasure_frameVolume he
  set Jw := smoothJet he hw
  have hKw : jetValue he ℝ Jw =ᵐ[frameVolume e] w := by
    filter_upwards [coeFn_jetValue he Jw, FrameHodge.coeFn_smoothJet he hw] with x h1 h2
    rw [h1, h2]
  obtain ⟨D, C', hD, hv⟩ := exists_phase_derivative hn hn1 hψ hB hψB hG (jetValue he ℝ J)
    (jetValue he ℝ Jw) hw.continuous hKw
  have h := inner_add_inner_eq_zero_of_min
    (v := fun t : ℝ => G (jetValue he ℝ J + t • jetValue he ℝ Jw)) (D := D) (a := A J + b')
    (a' := A Jw) (C := C') (fun t => by simpa only [zero_smul, add_zero] using hv t) fun t => by
      have h := hJ (J + t • Jw)
      rw [map_add, map_smul, map_add, map_smul, add_right_comm] at h
      simpa only [zero_smul, add_zero] using h
  simp only [zero_smul, add_zero] at h
  rw [L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner _ _)
    (L2.integrable_inner _ _)] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [hG (jetValue he ℝ J), coeFn_jetValue he J, Lp.coeFn_add (A J) b', hA J, hb', hD,
    hA Jw, FrameHodge.coeFn_smoothJet he hw] with x h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1, h3, Pi.add_apply, h4, h5, h6, h7, h2, h8, ← map_add]
  have e := inner_add_inner_eq (n x)
    (spinorSMul (n x) (Complex.exp (-((J.1 x).1 * Complex.I))) (ψ x) - ψ₀ x) (ψ₀ x) (w x)
    (b x + (2 : ℝ) • (J.1 x).2) fun i => frameDeriv e i w x
  simp only [sub_add_cancel, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
  rw [add_comm _ (b x)]
  exact e.symm

/-- **The minimum along the orbit.**  For bounded spinors `ψ`, `ψ₀` and a one-form `b` some
`f` of class `L²_1` minimises the square mean distance of `(exp (-i f) ψ, b + 2 df)` from
`(ψ₀, 0)`, and there the first order condition holds. -/
theorem exists_orbit_minimiser [ConnectedSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    {n : M → Fin 3 → ℝ} (hn : Continuous n) (hn1 : ∀ x, n x 0 ^ 2 + n x 1 ^ 2 + n x 2 ^ 2 = 1)
    {ψ ψ₀ : M → ℍ[ℝ]} {b : M → Fin 3 → ℝ} (hψ : MemLp ψ 2 (frameVolume e))
    (hψ₀ : MemLp ψ₀ 2 (frameVolume e)) (hb : MemLp b 2 (frameVolume e)) {B : ℝ}
    (hψB : ∀ᵐ x ∂frameVolume e, ‖ψ x‖ ≤ B) :
    ∃ J : ↥(frameSobolevJets ℝ he),
      (∫ x, (‖spinorSMul (n x) (Complex.exp (-((J.1 x).1 * Complex.I))) (ψ x) - ψ₀ x‖ ^ 2
          + ‖imQCLM (b x + (2 : ℝ) • (J.1 x).2)‖ ^ 2) ∂frameVolume e ≤
        ∫ x, (‖ψ x - ψ₀ x‖ ^ 2 + ‖imQCLM (b x)‖ ^ 2) ∂frameVolume e) ∧
      ∀ w : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ w →
        ∫ x, (w x * ⟪spinorSMul (n x) (Complex.exp (-((J.1 x).1 * Complex.I))) (ψ x) - ψ₀ x,
            ψ₀ x * imQ (n x)⟫
          + 2 * ∑ i, (b x i + 2 * (J.1 x).2 i) * frameDeriv e i w x) ∂frameVolume e = 0 := by
  replace hψB : ∀ᵐ x ∂frameVolume e, ‖ψ x‖ ≤ max B 0 := hψB.mono fun x hx =>
    hx.trans (le_max_left _ _)
  have := completeSpace_frameSobolevJets (V := ℝ) he
  obtain ⟨G, hGl, hG⟩ := exists_phaseLp hn hn1 hψ hψ₀ (le_max_right B 0) hψB
  obtain ⟨A, hA, hest⟩ := exists_doubledDifferential he
  obtain ⟨C, hC, hnorm⟩ := exists_periodic_normalisation he hA hest
  obtain ⟨b', hb'⟩ : ∃ b' : Lp ℍ[ℝ] 2 (frameVolume e),
      b' =ᵐ[frameVolume e] fun x => imQCLM (b x) := ⟨_, (imQCLM.comp_memLp' hb).coeFn_toLp⟩
  have hper : ∀ J, ∃ J', A J' = A J ∧
      (fun f => ‖G f‖ ^ 2) (jetValue he ℝ J') ≤ (fun f => ‖G f‖ ^ 2) (jetValue he ℝ J) ∧
      ‖J'‖ ≤ C * (1 + ‖A J‖) := fun J => by
    obtain ⟨J', h1, ⟨k, hk⟩, h3⟩ := hnorm J
    exact ⟨J', h1, le_of_eq (by simp only [phaseLp_eq_of_period hG hk]), h3⟩
  have hcont : Continuous fun f => ‖G f‖ ^ 2 := hGl.continuous.norm.pow 2
  obtain ⟨J, hJ⟩ := exists_forall_add_norm_sq_le (X := ↥(frameSobolevJets ℝ he))
    (Y := Lp ℝ 2 (frameVolume e)) (W := Lp ℍ[ℝ] 2 (frameVolume e)) (K := jetValue he ℝ)
    (isCompactOperator_jetValue he) (A := A) (b := b') (S := fun f => ‖G f‖ ^ 2) (C := 1) (C' := C)
    hcont (fun _ => sq_nonneg _) hC hest hper
  refine ⟨J, ?_, fun w hw =>
    integral_firstVariation_eq_zero he hn hn1 hψ (le_max_right B 0) hψB hA hG hb' hJ hw⟩
  have h := hJ 0
  rw [map_zero, map_zero, zero_add, norm_sq_add_norm_sq, norm_sq_add_norm_sq] at h
  refine le_of_eq_of_le (integral_congr_ae ?_) (h.trans_eq (integral_congr_ae ?_))
  · filter_upwards [hG (jetValue he ℝ J), coeFn_jetValue he J, Lp.coeFn_add (A J) b', hA J, hb']
      with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, Pi.add_apply, h4, h5, map_add, add_comm (imQCLM (b x))]
  · filter_upwards [hG (0 : Lp ℝ 2 (frameVolume e)), hb',
      Lp.coeFn_zero ℝ 2 (frameVolume e)] with x h1 h2 h3
    rw [h1, h2, h3]
    simp [spinorSMul]

end SeibergWitten.Cylinder
