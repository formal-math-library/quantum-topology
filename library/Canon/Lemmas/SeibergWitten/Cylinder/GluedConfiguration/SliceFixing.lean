/-
Fixing the gauge of a configuration which is close in square mean to an approximate monopole.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.Monopoles
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.Pointwise
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.SliceFixing.Orbit
import Canon.Lemmas.SeibergWitten.GaugeGroup.Exponential
import Canon.Lemmas.SeibergWitten.GaugeGroup.Monopole

/-!
# Gauge fixing in the slice at an approximate monopole

On a closed connected framed three-manifold a configuration with bounded spinor has, among its
images under `exp (i f)`, one nearest in square mean to a given configuration `c`; it is in the
slice at `c`.  If it is a monopole, the inverse of the linearised operator at `c` bounds its
distance in `L²_1` by the residual of `c` and the distance in square mean, as the quadratic term
is bounded by the spinor times the increment.  No constant depends on the manifold, so on a long
neck closeness in square mean modulo gauge gives closeness in the slice.

## Main results

* `SeibergWitten.Cylinder.exists_gaugeEquivalent_isInSlice`: the nearest configuration of the orbit.
* `SeibergWitten.Cylinder.exists_isInSlice_near`: the bound for a monopole.
* `SeibergWitten.Cylinder.eventually_exists_isInSlice_near`: along a family of long necks.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion RealInnerProductSpace
open Set Filter Manifold Quaternion MeasureTheory Module Manifold.SobolevEmbedding

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- The part of degree two is bounded by the spinor times the increment. -/
theorem norm_monopoleQuadratic_self_le {n : Fin 3 → ℝ} (hn : ‖n‖ ≤ 1) (p : C₇) :
    ‖monopoleQuadratic n p p‖ ≤ 2 * residualConstant * (‖p.1‖ * ‖p‖) := by
  obtain ⟨hK0, hK⟩ := exists_norm_monopoleQuadratic_le.choose_spec
  set K := exists_norm_monopoleQuadratic_le.choose
  have hKle : K ≤ residualConstant := le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ => ContinuousLinearMap.opNorm_nonneg _)
  set a : C₇ := (p.1, 0)
  set b : C₇ := (0, p.2)
  have hz : monopoleQuadratic n b b = 0 := by
    simp [b, monopoleQuadratic_apply, linearizationCross_apply, linearizationCrossFun, clifford,
      spinorSMul, spinorInner, quadraticPolar_im, Prod.ext_iff, funext_iff]
  have hp : p = a + b := by simp [a, b]
  have hsplit : monopoleQuadratic n p p = monopoleQuadratic n a p + monopoleQuadratic n b a := by
    calc monopoleQuadratic n p p = monopoleQuadratic n (a + b) p := by rw [← hp]
      _ = monopoleQuadratic n a p + monopoleQuadratic n b (a + b) := by
        rw [map_add, _root_.add_apply, ← hp]
      _ = _ := by rw [map_add, hz, add_zero]
  rw [hsplit]
  have e1 : ‖a‖ = ‖p.1‖ := by simp [a, Prod.norm_def]
  have e2 : ‖b‖ ≤ ‖p‖ := by simp [b, Prod.norm_def]
  refine (norm_add_le _ _).trans ((add_le_add (hK n hn _ _) (hK n hn _ _)).trans ?_)
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left e2 (mul_nonneg hK0 (norm_nonneg p.1)),
    mul_le_mul_of_nonneg_right hKle (mul_nonneg (norm_nonneg p.1) (norm_nonneg p))]

/-- The imaginary quaternion of a unit vector is a unit. -/
theorem norm_imQ_of_unit {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    ‖imQ n‖ = 1 := by
  simpa [spinorSMul] using norm_spinorSMul_eq hn Complex.I 1

/-- The square of a pair is at most the sum of the squares of its parts, as quaternions. -/
theorem norm_sq_pair_le (p : C₇) : ‖p‖ ^ 2 ≤ ‖p.1‖ ^ 2 + ‖imQCLM p.2‖ ^ 2 := by
  rw [Prod.norm_def]
  rcases max_choice ‖p.1‖ ‖p.2‖ with h | h <;> rw [h]
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact (pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_imQCLM _) 2).trans
      (le_add_of_nonneg_left (sq_nonneg _))

/-- The squares of the parts, as quaternions, are at most four times that of the pair. -/
theorem add_sq_le_norm_sq_pair (p : C₇) : ‖p.1‖ ^ 2 + ‖imQCLM p.2‖ ^ 2 ≤ 4 * ‖p‖ ^ 2 := by
  have h : ∀ i, p.2 i ^ 2 ≤ ‖p‖ ^ 2 := fun i => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm p.2 i).trans (norm_snd_le p)) 2
  have h2 : ‖imQCLM p.2‖ ^ 2 = p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, FrameHodge.inner_eq_coord]
    simp [Fin.sum_univ_three, ← sq]
  linarith [h 0, h 1, h 2, pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [T2Space M] [IsManifold I ∞ M] [ChartedSpace H M] in
/-- A continuous function times a square integrable one is integrable. -/
theorem integrable_continuous_mul {μ : Measure M} [IsFiniteMeasure μ] {p g : M → ℝ}
    (hp : Continuous p) (hg : MemLp g 2 μ) : Integrable (fun x => p x * g x) μ := by
  obtain ⟨C, hC⟩ := (isCompact_range hp.norm).bddAbove
  exact (hg.integrable one_le_two).bdd_mul hp.aestronglyMeasurable
    (ae_of_all _ fun x => hC ⟨x, rfl⟩)

omit [T2Space M] in
/-- The divergence of a one-form of class `L²_1` is square integrable. -/
theorem memLp_divergence (B : ↥(frameSobolevJets (Fin 3 → ℝ) he)) :
    MemLp (fun x => ∑ i, ((B.1 x).2 i i + frameDivergence he i x * (B.1 x).1 i)) 2
      (frameVolume e) := memLp_finsetSum _ fun i _ => by
  obtain ⟨h1, h2⟩ := memLp_oneFormJet B
  obtain ⟨K, hK⟩ := (isCompact_range (continuous_frameDivergence he i).norm).bddAbove
  exact (memLp_component (h2 i) i).add (((memLp_component h1 i).const_mul K).of_le
    ((continuous_frameDivergence he i).aestronglyMeasurable.mul (memLp_component h1 i).1)
    (ae_of_all _ fun x => by
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right ((hK ⟨x, rfl⟩).trans (le_abs_self K)) (norm_nonneg _)))

omit [T2Space M] [BoundarylessManifold I M] in
/-- The pairing of a one-form with the differential of a function is integrable. -/
theorem integrable_sum_mul_frameDeriv {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w)
    {a : M → Fin 3 → ℝ} (ha : MemLp a 2 (frameVolume e)) (he : IsLocalFrameOn I E ∞ e univ) :
    Integrable (fun x => ∑ i, a x i * frameDeriv e i w x) (frameVolume e) := by
  have := isFiniteMeasure_frameVolume he
  exact integrable_finsetSum _ fun i _ => (integrable_continuous_mul
    (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hw (by simp))
    (memLp_component ha i)).congr (ae_of_all _ fun x => mul_comm _ _)

/-- The minimiser is of class `L²_2`. -/
theorem memFrameL2Sobolev_two_of_firstVariation (he : IsLocalFrameOn I E ∞ e univ)
    (J : ↥(frameSobolevJets ℝ he)) (B : ↥(frameSobolevJets (Fin 3 → ℝ) he)) {s : M → ℝ}
    (hs : MemLp s 2 (frameVolume e)) {b : M → Fin 3 → ℝ}
    (hb : ∀ᵐ x ∂frameVolume e, (B.1 x).1 = b x)
    (hEL : ∀ w : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ w → ∫ x, (w x * s x
      + 2 * ∑ i, (b x i + 2 * (J.1 x).2 i) * frameDeriv e i w x) ∂frameVolume e = 0) :
    MemFrameL2Sobolev he 2 fun x => (J.1 x).1 := by
  have := isFiniteMeasure_frameVolume he
  have hd := memLp_divergence (he := he) B
  set d : M → ℝ := fun x => ∑ i, ((B.1 x).2 i i + frameDivergence he i x * (B.1 x).1 i)
  have hk : MemLp (fun x => (2 * d x - s x) / 4) 2 (frameVolume e) :=
    (((hd.const_mul 2).sub hs).const_mul (1 / 4 : ℝ)).ae_eq (ae_of_all _ fun x => by
      simp only [Pi.sub_apply]
      ring)
  refine memFrameL2Sobolev_two_of_weakLaplace he J hk fun w hw => ?_
  have hg : MemLp (fun x => (J.1 x).2) 2 (frameVolume e) :=
    (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ)).comp_memLp' (Lp.memLp J.1)
  have hbm : MemLp b 2 (frameVolume e) := (memLp_oneFormJet B).1.ae_eq hb
  have h0 := hEL w hw
  have h1 : ∫ x, ∑ i, b x i * frameDeriv e i w x ∂frameVolume e =
      -∫ x, w x * d x ∂frameVolume e :=
    (integral_congr_ae (hb.mono fun x hx => by simp only [hx])).trans
      (integral_sum_mul_frameDeriv he B hw)
  have ig : Integrable (fun x => 4 * ∑ i, (J.1 x).2 i * frameDeriv e i w x) (frameVolume e) :=
    (integrable_sum_mul_frameDeriv hw hg he).const_mul 4
  have ib : Integrable (fun x => 2 * ∑ i, b x i * frameDeriv e i w x) (frameVolume e) :=
    (integrable_sum_mul_frameDeriv hw hbm he).const_mul 2
  rw [integral_congr_ae (g := fun x => w x * s x + (2 * ∑ i, b x i * frameDeriv e i w x
      + 4 * ∑ i, (J.1 x).2 i * frameDeriv e i w x)) (ae_of_all _ fun x => by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring),
    integral_add (integrable_continuous_mul hw.continuous hs) (f := fun x => w x * s x)
      (g := fun x => 2 * ∑ i, b x i * frameDeriv e i w x
        + 4 * ∑ i, (J.1 x).2 i * frameDeriv e i w x) (ib.fun_add ig),
    integral_add ib ig, integral_const_mul, integral_const_mul, h1] at h0
  rw [integral_congr_ae (f := fun x => (2 * d x - s x) / 4 * w x)
      (g := fun x => (1 / 2) * (w x * d x) - (1 / 4) * (w x * s x))
      (ae_of_all _ fun x => by ring),
    integral_sub ((integrable_continuous_mul hw.continuous hd).const_mul _)
      ((integrable_continuous_mul hw.continuous hs).const_mul _), integral_const_mul,
    integral_const_mul]
  linarith

/-- The first order condition is the equation of the slice. -/
theorem ae_eq_zero_of_firstVariation (he : IsLocalFrameOn I E ∞ e univ)
    (A : ↥(frameSobolevJets (Fin 3 → ℝ) he)) {s : M → ℝ} (hs : MemLp s 2 (frameVolume e))
    (hEL : ∀ w : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ w → ∫ x, (w x * s x
      + 2 * ∑ i, (A.1 x).1 i * frameDeriv e i w x) ∂frameVolume e = 0) :
    ∀ᵐ x ∂frameVolume e,
      s x - 2 * ∑ i, ((A.1 x).2 i i + frameDivergence he i x * (A.1 x).1 i) = 0 := by
  have := isFiniteMeasure_frameVolume he
  have := isLocallyFiniteMeasure_frameVolume he
  have hd := memLp_divergence (he := he) A
  refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero I
    (((hs.sub (hd.const_mul 2)).integrable one_le_two).locallyIntegrable) fun w hw _ => ?_
  have h0 := hEL w hw
  rw [integral_add (integrable_continuous_mul hw.continuous hs)
    ((integrable_sum_mul_frameDeriv hw (memLp_oneFormJet A).1 he).const_mul 2),
    integral_const_mul, integral_sum_mul_frameDeriv he A hw] at h0
  rw [integral_congr_ae (g := fun x => w x * s x
      - 2 * (w x * ∑ i, ((A.1 x).2 i i + frameDivergence he i x * (A.1 x).1 i)))
      (ae_of_all _ fun x => by simp only [smul_eq_mul]; ring),
    integral_sub (integrable_continuous_mul hw.continuous hs)
      ((integrable_continuous_mul hw.continuous hd).const_mul 2), integral_const_mul]
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [T2Space M] [CompactSpace M] [IsManifold I ∞ M] [ChartedSpace H M] in
/-- The pairing of the spinor difference with the orbit direction is square integrable. -/
theorem memLp_orbitPairing {μ : Measure M} [IsFiniteMeasure μ] {n : M → Fin 3 → ℝ}
    (hn : Continuous n) (hn1 : ∀ x, n x 0 ^ 2 + n x 1 ^ 2 + n x 2 ^ 2 = 1) {ψ ψ₀ : M → ℍ[ℝ]}
    (hψ : AEStronglyMeasurable ψ μ) (hψ₀ : AEStronglyMeasurable ψ₀ μ) {f : M → ℝ}
    (hf : AEStronglyMeasurable f μ) {B : ℝ} (hψB : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ B)
    (hψ₀B : ∀ᵐ x ∂μ, ‖ψ₀ x‖ ≤ B) :
    MemLp (fun x => inner ℝ (spinorSMul (n x) (Complex.exp (-(f x * Complex.I))) (ψ x) - ψ₀ x)
      (ψ₀ x * imQ (n x))) 2 μ := by
  refine MemLp.of_bound (((continuous_phase.comp_aestronglyMeasurable
    (hn.aestronglyMeasurable.prodMk (hf.prodMk hψ))).sub hψ₀).inner
      (hψ₀.mul (continuous_imQ.comp hn).aestronglyMeasurable)) (2 * B * B) ?_
  filter_upwards [hψB, hψ₀B] with x h1 h2
  refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_
  rw [norm_mul, norm_imQ_of_unit (hn1 x), mul_one]
  refine mul_le_mul ((norm_sub_le _ _).trans ?_) h2 (norm_nonneg _)
    (by linarith [norm_nonneg (ψ x)])
  rw [norm_spinorSMul_eq (hn1 x), show ‖Complex.exp (-(f x * Complex.I))‖ = 1 by
    simp [Complex.norm_exp], one_mul]
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The function part of the slice equation at a point. -/
theorem linearizationSymbol_function_eq_zero (x : M) (c : C₇) (J : C₇ × (Fin 3 → C₇))
    (h : inner ℝ J.1.1 (c.1 * imQ (direction he u x))
      - 2 * ∑ i, ((J.2 i).2 i + frameDivergence he i x * J.1.2 i) = 0) :
    (linearizationSymbol he u x c.1 c.2 (pairJetToTriple J)).2.2 = 0 := by
  have e : (spinorInner (direction he u x) J.1.1 c.1).im =
      -inner ℝ J.1.1 (c.1 * imQ (direction he u x)) := by
    simp only [spinorInner, spinorSMul_I, Quaternion.inner_def, star_neg, mul_neg, re_neg]
  simp only [linearizationSymbol, linearizationFunction, pairJetToTriple_apply, e]
  linarith

omit [T2Space M] [CompactSpace M] in
/-- The square mean distance of the two pairs. -/
theorem norm_jetValue_sub_le {c m m' : Configuration he} {φ : M → ℍ[ℝ]} {a : M → Fin 3 → ℝ}
    (hval : ∀ᵐ x ∂frameVolume e, ((m' - c : Configuration he).1 x).1 = (φ x, a x))
    (hle : ∫ x, (‖φ x‖ ^ 2 + ‖imQCLM (a x)‖ ^ 2) ∂frameVolume e ≤
      ∫ x, (‖(m.1 x).1.1 - (c.1 x).1.1‖ ^ 2 + ‖imQCLM ((m.1 x).1.2 - (c.1 x).1.2)‖ ^ 2)
        ∂frameVolume e) :
    ‖jetValue he C₇ (m' - c)‖ ≤ 2 * ‖jetValue he C₇ (m - c)‖ := by
  set v := jetValue he C₇ (m' - c)
  set w := jetValue he C₇ (m - c)
  have h1 : ∀ z : Lp C₇ 2 (frameVolume e), MemLp (fun x => (z x).1) 2 (frameVolume e) ∧
      MemLp (fun x => imQCLM (z x).2) 2 (frameVolume e) := fun z =>
    ⟨(ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).comp_memLp' (Lp.memLp z),
      (imQCLM.comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))).comp_memLp' (Lp.memLp z)⟩
  have hv : ∫ x, (‖(v x).1‖ ^ 2 + ‖imQCLM (v x).2‖ ^ 2) ∂frameVolume e =
      ∫ x, (‖φ x‖ ^ 2 + ‖imQCLM (a x)‖ ^ 2) ∂frameVolume e := integral_congr_ae (by
    filter_upwards [coeFn_jetValue he (m' - c), hval] with x h1 h2
    rw [h1, h2])
  have hw : ∫ x, (‖(w x).1‖ ^ 2 + ‖imQCLM (w x).2‖ ^ 2) ∂frameVolume e =
      ∫ x, (‖(m.1 x).1.1 - (c.1 x).1.1‖ ^ 2 + ‖imQCLM ((m.1 x).1.2 - (c.1 x).1.2)‖ ^ 2)
        ∂frameVolume e := integral_congr_ae (by
    filter_upwards [coeFn_jetValue he (m - c), Lp.coeFn_sub m.1 c.1] with x h1 h2
    rw [h1, Submodule.coe_sub, h2]
    simp)
  have iS : ∀ z : Lp C₇ 2 (frameVolume e),
      Integrable (fun x => ‖(z x).1‖ ^ 2 + ‖imQCLM (z x).2‖ ^ 2) (frameVolume e) := fun z =>
    (h1 z).1.norm.integrable_sq.fun_add (h1 z).2.norm.integrable_sq
  have h4 : ‖v‖ ^ 2 ≤ 4 * ‖w‖ ^ 2 := by
    rw [norm_sq_lp, norm_sq_lp, ← integral_const_mul]
    calc ∫ x, ‖v x‖ ^ 2 ∂frameVolume e
        ≤ ∫ x, (‖(v x).1‖ ^ 2 + ‖imQCLM (v x).2‖ ^ 2) ∂frameVolume e :=
          integral_mono (Lp.memLp v).norm.integrable_sq (iS v) fun x => norm_sq_pair_le (v x)
      _ ≤ ∫ x, (‖(w x).1‖ ^ 2 + ‖imQCLM (w x).2‖ ^ 2) ∂frameVolume e := by
          rw [hv, hw]
          exact hle
      _ ≤ _ := integral_mono (iS w) ((Lp.memLp w).norm.integrable_sq.const_mul 4) fun x =>
          add_sq_le_norm_sq_pair (w x)
  nlinarith [norm_nonneg v, norm_nonneg w]

/-- **The nearest point of an orbit is in the slice.**  A configuration with bounded spinor is
gauge equivalent to one in the slice at `c` whose square mean distance from `c` is at most twice
that of the given one. -/
theorem exists_gaugeEquivalent_isInSlice [ConnectedSpace M] (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {c m : Configuration he} {B : ℝ} (hm : ∀ᵐ x ∂frameVolume e, ‖(m.1 x).1.1‖ ≤ B)
    (hc : ∀ᵐ x ∂frameVolume e, ‖(c.1 x).1.1‖ ≤ B) :
    ∃ m' : Configuration he, GaugeEquivalent he u m m' ∧ IsInSlice he u c (m' - c) ∧
      ‖jetValue he C₇ (m' - c)‖ ≤ 2 * ‖jetValue he C₇ (m - c)‖ := by
  have := isFiniteMeasure_frameVolume he
  have hnc : Continuous (direction he u) := (contMDiff_direction he u hu.1 hu.2).continuous
  have hn1 : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1 :=
    fun x => direction_sq_add_sq_add_sq he u (hu.2 x)
  have hsp : ∀ p : Configuration he, MemLp (fun x => (p.1 x).1.1) 2 (frameVolume e) := fun p =>
    ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).comp
      (ContinuousLinearMap.fst ℝ C₇ (Fin 3 → C₇))).comp_memLp' (Lp.memLp p.1)
  have hoa : ∀ p : Configuration he, MemLp (fun x => (p.1 x).1.2) 2 (frameVolume e) := fun p =>
    ((ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).comp
      (ContinuousLinearMap.fst ℝ C₇ (Fin 3 → C₇))).comp_memLp' (Lp.memLp p.1)
  obtain ⟨P, hP⟩ := exists_jetComp he (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
  have hPv : ∀ p : Configuration he, ∀ᵐ x ∂frameVolume e,
      ((P (p - c)).1 x).1 = (p.1 x).1.2 - (c.1 x).1.2 := fun p => by
    filter_upwards [hP (p - c), Lp.coeFn_sub p.1 c.1] with x h1 h2
    rw [h1, Submodule.coe_sub, h2]
    rfl
  obtain ⟨J, hle, hEL⟩ := exists_orbit_minimiser he hnc hn1 (hsp m) (hsp c)
    (b := fun x => (m.1 x).1.2 - (c.1 x).1.2) ((hoa m).sub (hoa c)) hm
  have hs := memLp_orbitPairing (μ := frameVolume e) (f := fun x => (J.1 x).1) hnc hn1 (hsp m).1
    (hsp c).1 (continuous_fst.comp_aestronglyMeasurable (Lp.aestronglyMeasurable J.1)) hm hc
  have hlap := memFrameL2Sobolev_two_of_firstVariation he J (P (m - c)) hs (hPv m) hEL
  have hg : MemLp (fun x => (J.1 x).2) 2 (frameVolume e) :=
    (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ)).comp_memLp' (Lp.memLp J.1)
  obtain ⟨m', hmm', hform⟩ := exists_gaugeEquivalent_exp_mul_I hE hu hlap
    (g := fun i x => (J.1 x).2 i) (fun i => ⟨J.2 i, memLp_component hg i⟩) m
  have hval : ∀ᵐ x ∂frameVolume e, ((m' - c : Configuration he).1 x).1 =
      (spinorSMul (direction he u x) (Complex.exp (-((J.1 x).1 * Complex.I))) (m.1 x).1.1
          - (c.1 x).1.1,
        (m.1 x).1.2 - (c.1 x).1.2 + (2 : ℝ) • (J.1 x).2) := by
    filter_upwards [Lp.coeFn_sub m'.1 c.1, hform] with x h1 h2
    rw [Submodule.coe_sub, h1]
    refine Prod.ext (by simp only [Pi.sub_apply, Prod.fst_sub, h2.1]) ?_
    simp only [Pi.sub_apply, Prod.fst_sub, Prod.snd_sub, h2.2]
    module
  refine ⟨m', hmm', ?_, norm_jetValue_sub_le hval hle⟩
  have hz := ae_eq_zero_of_firstVariation he (P (m' - c)) hs fun w hw => by
    refine Eq.trans (integral_congr_ae ?_) (hEL w hw)
    filter_upwards [hval, hP (m' - c)] with x h1 h2
    rw [h2, h1]
    simp
  filter_upwards [hz, hval, hP (m' - c)] with x h1 h2 h3
  refine linearizationSymbol_function_eq_zero x ((c.1 x).1.1, (c.1 x).1.2) _ ?_
  rw [h3] at h1
  rw [congrArg Prod.fst h2]
  exact h1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The operator at `c` on the difference from a monopole in the slice, at a point. -/
theorem norm_linearization_le {y : M} {J K : C₇ × (Fin 3 → C₇)} {B : ℝ}
    (hslice : (linearizationSymbol he u y J.1.1 J.1.2 (pairJetToTriple K)).2.2 = 0)
    (hsol : seibergWittenAt he u η y (J + K) = 0) (hK : ‖K.1.1‖ ≤ 2 * B) :
    ‖tripleEquiv (linearizationSymbol he u y J.1.1 J.1.2 (pairJetToTriple K))‖ ≤
      ‖pairToTripleSpace‖ * (‖seibergWittenAt he u η y J‖
        + 4 * residualConstant * B * ‖K.1‖) := by
  set Λ := linearizationSymbol he u y J.1.1 J.1.2 (pairJetToTriple K)
  have hΛ : tripleEquiv Λ = pairToTripleSpace (tripleToPair Λ) := by
    show tripleEquiv Λ = tripleEquiv (pairToTriple (tripleToPair Λ))
    congr 1
    exact Prod.ext (by simp) (Prod.ext (by simp) (by simpa using hslice))
  have h9 := seibergWittenAt_add_quadratic he u η y J K
  rw [hsol] at h9
  have heq : tripleToPair Λ = -seibergWittenAt he u η y J
      - monopoleQuadratic (direction he u y) K.1 K.1 := by
    linear_combination (norm := module) -(1 : ℝ) • h9
  rw [hΛ, heq]
  refine (pairToTripleSpace.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_
    (ContinuousLinearMap.opNorm_nonneg _))
  refine (norm_sub_le _ _).trans (add_le_add (norm_neg _).le ?_)
  refine (norm_monopoleQuadratic_self_le (norm_direction_le_one he u y) _).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right hK
    (mul_nonneg residualConstant_nonneg (norm_nonneg K.1))]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M] [ChartedSpace H M]
  [TopologicalSpace M] in
/-- A bound of a norm in square mean from one at every point. -/
theorem norm_le_of_ae_le_residual {μ : Measure M} {V W : Type*} [NormedAddCommGroup V]
    [NormedAddCommGroup W] {z : Lp V 2 μ} {v : Lp W 2 μ} {F : M → C₇}
    (hF : AEStronglyMeasurable F μ) {p K ρ ε : ℝ} (hp : 0 ≤ p) (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hpt : ∀ᵐ y ∂μ, ‖z y‖ ≤ p * (‖F y‖ + K * ‖v y‖)) (hFρ : eLpNorm F 2 μ ≤ ENNReal.ofReal ρ)
    (hv : ‖v‖ ≤ ε) : ‖z‖ ≤ p * (ρ + K * ε) := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hv
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (eLpNorm_mono_ae_real (g := fun y => p * (‖F y‖ + K * ‖v y‖)) hpt).trans ?_
  refine (eLpNorm_const_smul_le (c := p) (f := fun y => ‖F y‖ + K * ‖v y‖)).trans ?_
  rw [Real.enorm_eq_ofReal hp, ENNReal.ofReal_mul hp]
  refine mul_le_mul' le_rfl ((eLpNorm_add_le hF.norm
    ((Lp.aestronglyMeasurable v).norm.const_mul _) one_le_two).trans ?_)
  rw [eLpNorm_norm, ENNReal.ofReal_add hρ (by positivity)]
  refine add_le_add hFρ ((eLpNorm_const_smul_le (c := K) (f := fun y => ‖v y‖)).trans ?_)
  rw [Real.enorm_eq_ofReal hK, eLpNorm_norm, ← Lp.enorm_def, ← ofReal_norm,
    ← ENNReal.ofReal_mul hK]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hv hK)

omit [T2Space M] [CompactSpace M] in
/-- The norm of the spinor does not change under gauge transformations. -/
theorem ae_norm_spinor_eq_of_gaugeEquivalent {c c' : Configuration he}
    (h : GaugeEquivalent he u c c') :
    ∀ᵐ x ∂frameVolume e, ‖(c'.1 x).1.1‖ = ‖(c.1 x).1.1‖ := by
  obtain ⟨γ, hγ, hu, dγ, -, him⟩ := h
  filter_upwards [him, hγ.2] with x h1 h2
  rw [h1.1, norm_spinorSMul_eq (direction_sq_add_sq_add_sq he u (hu.2 x)), norm_inv, h2, inv_one,
    one_mul]

/-- The value of the equations at a configuration is measurable. -/
theorem aestronglyMeasurable_seibergWittenAt (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {c m : Configuration he} (hm : IsMonopole he u η m) :
    AEStronglyMeasurable (fun y => seibergWittenAt he u η y (c.1 y)) (frameVolume e) := by
  obtain ⟨L, hL⟩ := exists_monopoleLinearLp hE he hu.1 hu.2
  obtain ⟨Q, hQ⟩ := exists_monopoleQuadraticLp hE he hu.1 hu.2
  refine (((Lp.aestronglyMeasurable (L c)).add (Lp.aestronglyMeasurable (Q c c))).sub
    ((Lp.aestronglyMeasurable (L m)).add (Lp.aestronglyMeasurable (Q m m)))).congr ?_
  filter_upwards [hm, hL c, hL m, hQ c c, hQ m m] with y h0 h1 h2 h3 h4
  have ec := seibergWittenAt_zero_add he u η y (c.1 y)
  have em := seibergWittenAt_zero_add he u η y (m.1 y)
  rw [h0] at em
  simp only [Pi.sub_apply, Pi.add_apply, h1, h2, h3, h4, monopoleQuadratic_apply]
  linear_combination (norm := module) ec - em

/-- **A monopole close in square mean is close in the slice.**  If the linearised operator at `c`
has an inverse bounded by `c₀`, a monopole within `ε` of `c` in square mean, both with spinors
bounded by `B`, is gauge equivalent to `c + h` with `h` in the slice and small in `L²_1`. -/
theorem exists_isInSlice_near [ConnectedSpace M] (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {c m : Configuration he}
    {T : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hT : ∀ J, T J =ᵐ[frameVolume e] fun y =>
      tripleEquiv (linearizationSymbol he u y (c.1 y).1.1 (c.1 y).1.2 (J.1 y)))
    {c₀ B ρ ε : ℝ} (hc₀ : 0 ≤ c₀) (hinv : ∀ J, ‖J‖ ≤ c₀ * ‖T J‖) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hm : IsMonopole he u η m) (hmB : ∀ᵐ x ∂frameVolume e, ‖(m.1 x).1.1‖ ≤ B)
    (hcB : ∀ᵐ x ∂frameVolume e, ‖(c.1 x).1.1‖ ≤ B)
    (hres : eLpNorm (fun y => seibergWittenAt he u η y (c.1 y)) 2 (frameVolume e) ≤
      ENNReal.ofReal ρ)
    (hε : ‖jetValue he C₇ (m - c)‖ ≤ ε) :
    ∃ h : Configuration he,
      ‖h‖ ≤ c₀ * (‖pairToTripleSpace‖ * (ρ + 8 * residualConstant * B * ε)) ∧
      IsInSlice he u c h ∧ GaugeEquivalent he u m (c + h) := by
  obtain ⟨m', hmm', hslice, hd⟩ := exists_gaugeEquivalent_isInSlice hE hu hmB hcB
  refine ⟨m' - c, ?_, hslice, by rwa [add_sub_cancel]⟩
  set h := m' - c
  have hm' : IsMonopole he u η m' := (hmm'.isMonopole_iff hE).1 hm
  have hm'B : ∀ᵐ x ∂frameVolume e, ‖(m'.1 x).1.1‖ ≤ B := by
    filter_upwards [ae_norm_spinor_eq_of_gaugeEquivalent hmm', hmB] with x h1 h2
    rwa [h1]
  obtain ⟨L, hL⟩ := exists_jetComp he pairToTriple
  have hLh : ∀ᵐ y ∂frameVolume e, (L h).1 y = pairJetToTriple (h.1 y) := by
    filter_upwards [hL h] with y hy
    rw [hy]
    rfl
  have hle : ‖h‖ ≤ ‖L h‖ := by
    show ‖h.1‖ ≤ ‖(L h).1‖
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hLh] with y hy
    rw [hy, pairJetToTriple_apply, Prod.norm_def, Prod.norm_def]
    refine max_le_max (by simp [Prod.norm_def]) ?_
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      le_trans (by simp [Prod.norm_def]) (norm_le_pi_norm
        (fun i => (((h.1 y).2 i).1, ((h.1 y).2 i).2, (0 : ℝ))) i)
  refine hle.trans ((hinv _).trans (mul_le_mul_of_nonneg_left ?_ hc₀))
  have hK : 0 ≤ 4 * residualConstant * B := by
    have := residualConstant_nonneg
    positivity
  have hpt : ∀ᵐ y ∂frameVolume e, ‖T (L h) y‖ ≤
      ‖pairToTripleSpace‖ * (‖seibergWittenAt he u η y (c.1 y)‖
        + 4 * residualConstant * B * ‖jetValue he C₇ h y‖) := by
    filter_upwards [hT (L h), hLh, hslice, hm', Lp.coeFn_sub m'.1 c.1, coeFn_jetValue he h,
      hm'B, hcB] with y h1 h2 h3 h4 h5 h6 h7 h8
    have hy : h.1 y = m'.1 y - c.1 y := h5
    rw [h1, h2, h6]
    refine norm_linearization_le h3 (by rw [hy, add_sub_cancel]; exact h4) ?_
    rw [hy]
    exact (norm_sub_le _ _).trans (by linarith)
  refine (norm_le_of_ae_le_residual (aestronglyMeasurable_seibergWittenAt hE hu hm)
    (norm_nonneg pairToTripleSpace) hK hρ hpt hres (hd.trans
      (mul_le_mul_of_nonneg_left hε zero_le_two))).trans (le_of_eq ?_)
  ring

/-- **Closeness in square mean suffices**: along a family, for example of longer and longer necks,
whose monopoles are, after gauge, close in square mean to given approximate monopoles, every
monopole is gauge equivalent to a point near one of them in its slice. -/
theorem eventually_exists_isInSlice_near [ConnectedSpace M] (hE : finrank ℝ E = 3) {α ι : Type*}
    [Finite ι] {l : Filter α}
    {e : α → Fin 3 → (x : M) → TangentSpace I x} {he : ∀ n, IsLocalFrameOn I E ∞ (e n) univ}
    {u : α → (x : M) → TangentSpace I x}
    (hu : ∀ n, ContMDiff I I.tangent ∞ (fun x => (⟨x, u n x⟩ : TangentBundle I M)) ∧
      ∀ x, u n x ≠ 0)
    {η : α → (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {c : ∀ n, ι → Configuration (he n)}
    {T : ∀ n, ι → (↥(frameSobolevJets V₈ (he n)) →L[ℝ] Lp TripleSpace 2 (frameVolume (e n)))}
    (hT : ∀ n i J, T n i J =ᵐ[frameVolume (e n)] fun y =>
      tripleEquiv (linearizationSymbol (he n) (u n) y ((c n i).1 y).1.1 ((c n i).1 y).1.2 (J.1 y)))
    {c₀ B : ℝ} (hc₀ : 0 ≤ c₀) (hinv : ∀ n i J, ‖J‖ ≤ c₀ * ‖T n i J‖)
    (hres : ∀ i, Tendsto (fun n => eLpNorm (fun y => seibergWittenAt (he n) (u n) (η n) y
      ((c n i).1 y)) 2 (frameVolume (e n))) l (𝓝 0))
    (hcB : ∀ n i, ∀ᵐ x ∂frameVolume (e n), ‖((c n i).1 x).1.1‖ ≤ B)
    (hmB : ∀ᶠ n in l, ∀ m, IsMonopole (he n) (u n) (η n) m →
      ∀ᵐ x ∂frameVolume (e n), ‖(m.1 x).1.1‖ ≤ B)
    (hnear : ∀ ε > 0, ∀ᶠ n in l, ∀ m, IsMonopole (he n) (u n) (η n) m → ∃ i, ∃ m',
      GaugeEquivalent (he n) (u n) m m' ∧ ‖jetValue (he n) C₇ (m' - c n i)‖ ≤ ε)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in l, ∀ m, IsMonopole (he n) (u n) (η n) m → ∃ i, ∃ h, ‖h‖ ≤ r ∧
      IsInSlice (he n) (u n) (c n i) h ∧ GaugeEquivalent (he n) (u n) m (c n i + h) := by
  have hK := residualConstant_nonneg
  set C := c₀ * ‖pairToTripleSpace‖ * (1 + 8 * residualConstant * max B 0)
  have hC : 0 ≤ C := by positivity
  set δ := r / (C + 1)
  have hδ : 0 < δ := by positivity
  have hres' : ∀ᶠ n in l, ∀ i, eLpNorm (fun y => seibergWittenAt (he n) (u n) (η n) y
      ((c n i).1 y)) 2 (frameVolume (e n)) ≤ ENNReal.ofReal δ :=
    eventually_all.2 fun i => (hres i).eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hδ))
  filter_upwards [hres', hmB, hnear δ hδ] with n hρ hb hn m hm
  obtain ⟨i, m', hmm', hε⟩ := hn m hm
  have hm' := (hmm'.isMonopole_iff hE).1 hm
  obtain ⟨h, hh, hs, hg⟩ := exists_isInSlice_near hE (hu n) (hT n i) hc₀ (hinv n i)
    (le_max_right B 0) hδ.le hm' ((hb m' hm').mono fun x hx => hx.trans (le_max_left _ _))
    ((hcB n i).mono fun x hx => hx.trans (le_max_left _ _)) (hρ i) hε
  refine ⟨i, h, hh.trans ?_, hs, hmm'.trans hE hg⟩
  calc c₀ * (‖pairToTripleSpace‖ * (δ + 8 * residualConstant * max B 0 * δ)) = C * δ := by ring
    _ ≤ (C + 1) * δ := by nlinarith
    _ = r := mul_div_cancel₀ _ (by positivity)

end SeibergWitten.Cylinder
