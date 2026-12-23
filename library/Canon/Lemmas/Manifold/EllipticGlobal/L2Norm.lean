/-
The size of order zero and the `L²` norm of sections of a Hermitian bundle.
-/
import Canon.Geometry.Manifold.DifferentialOperator.FormalAdjoint
import Canon.Lemmas.Analysis.EllipticTorus.CubeNorm
import Canon.Lemmas.Manifold.DifferentialOperator.Generators
import Canon.Lemmas.Manifold.DifferentialOperator.SobolevBasic
import Canon.Lemmas.Manifold.EllipticGlobal.Estimate
import Canon.Lemmas.Manifold.EllipticPatch.Volume

/-!
# The `L²` norm and the size of order zero

Over a compact part of the domain of a trivialisation the norm of the fibre and that of the model
bound each other.  So on a closed Riemannian manifold the `L²` norm of the sections of a Hermitian
bundle is equivalent to the size of order zero of every fitting atlas.

## Main results

* `Manifold.exists_fibre_norm_bounds`: the norms of the fibre and of the model.
* `Manifold.ofReal_sqrt_sectionInner_eq_eLpNorm`: the `L²` norm as a square mean.
* `EllipticPatch.Atlas.exists_sqrt_sectionInner_le`, `EllipticPatch.Atlas.exists_size_zero_le`:
  the two bounds.
-/

open Bundle Set Function MeasureTheory EllipticTorus Manifold
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace 𝕜 (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)] [hV : IsSmoothHermitianBundle (𝓡 n) 𝕜 F V]

include hV in
/-- Over a compact part of the domain of a trivialisation the norm of the fibre and that of the
model bound each other. -/
theorem exists_fibre_norm_bounds [FiniteDimensional 𝕜 F] (e : Trivialization F (π F V))
    [MemTrivializationAtlas e] {K : Set M} (hK : IsCompact K) (hKe : K ⊆ e.baseSet) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ v : V x,
      ‖v‖ ≤ C * ‖(e ⟨x, v⟩).2‖ ∧ ‖(e ⟨x, v⟩).2‖ ≤ C * ‖v‖ := by
  classical
  obtain ⟨θ, hθ1, hθ⟩ := EllipticPatch.exists_cutoff_eq_one (n := n) hK.isClosed e.open_baseSet hKe
  let b := Module.finBasis 𝕜 F
  let one : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) :=
    ⟨fun _ => (1 : 𝕜), mem_contMDiffSections_trivial_iff.2 (contMDiff_const (c := (1 : 𝕜)))⟩
  let σ := fun j => cutoffFrame θ e hθ (b j) one
  let G := fun j k (x : M) => ⟪(σ j).1 x, (σ k).1 x⟫_𝕜
  have hG : ∀ j k, Continuous (G j k) := fun j k =>
    (IsSmoothHermitianBundle.contMDiff_inner (σ j) (σ k)).continuous
  let Φ : M × F → ℝ := fun p =>
    Real.sqrt (RCLike.re (∑ j, ∑ k, starRingEnd 𝕜 (b.equivFunL p.2 j) * b.equivFunL p.2 k *
      G j k p.1))
  have hΦc : Continuous Φ := by
    have hb : ∀ j, Continuous fun p : M × F => b.equivFunL p.2 j := fun j =>
      (continuous_apply j).comp (b.equivFunL.continuous.comp continuous_snd)
    exact (RCLike.continuous_re.comp (continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ => ((RCLike.continuous_conj.comp (hb j)).mul (hb k)).mul
        ((hG j k).comp continuous_fst))).sqrt
  have hΦ : ∀ x ∈ K, ∀ w : F, Φ (x, w) = ‖(e.symm x w : V x)‖ := by
    intro x hx w
    have hσ : ∀ j, (σ j).1 x = e.symm x (b j) := fun j => by
      show ((θ x : 𝕜) * 1) • e.symm x (b j) = _
      rw [hθ1 x hx, RCLike.ofReal_one, mul_one, one_smul]
    have hw : (e.symm x w : V x) = ∑ j, b.equivFunL w j • (σ j).1 x := by
      simp only [hσ, ← e.symmₗ_apply (R := 𝕜) (hKe hx), ← map_smul, ← map_sum]
      exact congrArg _ (b.sum_equivFun w).symm
    rw [hw, @norm_eq_sqrt_re_inner 𝕜, sum_inner]
    simp only [Φ, G, inner_sum, inner_smul_left, inner_smul_right, mul_assoc, mul_left_comm]
  have hproper : ProperSpace F := FiniteDimensional.proper 𝕜 F
  obtain ⟨c, hc, C, hC, hbd⟩ : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ p ∈ K ×ˢ Metric.sphere (0 : F) 1, c ≤ Φ p ∧ Φ p ≤ C := by
    rcases (K ×ˢ Metric.sphere (0 : F) 1).eq_empty_or_nonempty with hT | hT
    · exact ⟨1, one_pos, 0, le_rfl, fun p hp => by simp [hT] at hp⟩
    · obtain ⟨p, hp, hmin⟩ :=
        (hK.prod (isCompact_sphere _ _)).exists_isMinOn hT hΦc.continuousOn
      obtain ⟨C, hC⟩ := (hK.prod (isCompact_sphere (0 : F) 1)).exists_bound_of_continuousOn
        hΦc.continuousOn
      refine ⟨Φ p, ?_, max C 0, le_max_right _ _, fun q hq => ⟨hmin hq, ?_⟩⟩
      · rw [hΦ p.1 hp.1 p.2, norm_pos_iff]
        intro h0
        have h1 := congrArg (fun v => (e ⟨p.1, v⟩).2) h0
        simp only [e.apply_mk_symm (hKe hp.1), (e.linear 𝕜 (hKe hp.1)).map_zero] at h1
        have hnorm := mem_sphere_zero_iff_norm.1 hp.2
        rw [h1, norm_zero] at hnorm
        exact zero_ne_one hnorm
      · exact ((Real.le_norm_self _).trans (hC q hq)).trans (le_max_left _ _)
  refine ⟨max C c⁻¹, hC.trans (le_max_left _ _), fun x hx v => ?_⟩
  set w := (e ⟨x, v⟩).2 with hwdef
  have hv : e.symm x w = v := e.symm_apply_apply_mk (hKe hx) v
  rcases eq_or_ne w 0 with h0 | h0
  · have : v = 0 := by rw [← hv, h0, ← e.symmₗ_apply (R := 𝕜) (hKe hx), map_zero]
    simp [this, h0]
  · have hn : 0 < ‖w‖ := norm_pos_iff.2 h0
    have hu : ((‖w‖⁻¹ : ℝ) : 𝕜) • w ∈ Metric.sphere (0 : F) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hn),
        inv_mul_cancel₀ hn.ne']
    obtain ⟨h1, h2⟩ := hbd (x, _) ⟨hx, hu⟩
    rw [hΦ x hx, ← e.symmₗ_apply (R := 𝕜) (hKe hx), map_smul, e.symmₗ_apply (R := 𝕜) (hKe hx),
      hv, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hn)] at h1 h2
    constructor
    · calc ‖v‖ ≤ C * ‖w‖ := (inv_mul_le_iff₀ hn).1 h2 |>.trans_eq (mul_comm _ _)
        _ ≤ max C c⁻¹ * ‖w‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · calc ‖w‖ ≤ c⁻¹ * ‖v‖ := by
            rw [le_inv_mul_iff₀ hc]
            exact (le_inv_mul_iff₀ hn).1 h1 |>.trans_eq' (mul_comm _ _)
        _ ≤ max C c⁻¹ * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

omit [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M] [∀ x, Module ℝ (V x)]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)] in
/-- The norm of a smooth section is continuous. -/
theorem continuous_norm_section (s : contMDiffSections (𝓡 n) 𝕜 F V) :
    Continuous fun x => ‖s.1 x‖ := by
  simp only [@norm_eq_sqrt_re_inner 𝕜]
  exact (RCLike.continuous_re.comp
    (IsSmoothHermitianBundle.contMDiff_inner s s).continuous).sqrt

omit [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)] in
/-- The `L²` norm of a smooth section is the square mean of its pointwise norm. -/
theorem ofReal_sqrt_sectionInner_eq_eLpNorm [MeasurableSpace M] [BorelSpace M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (s : contMDiffSections (𝓡 n) 𝕜 F V) :
    ENNReal.ofReal (Real.sqrt (RCLike.re (sectionInner g s s))) =
      eLpNorm (fun x => ‖s.1 x‖) 2 (Riemannian.volumeMeasure g) := by
  have := Riemannian.volumeMeasure_isFiniteMeasure g
  have hf : MemLp (fun x => ‖s.1 x‖) 2 (Riemannian.volumeMeasure g) :=
    (continuous_norm_section s).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint : Integrable (fun x => ⟪s.1 x, s.1 x⟫_𝕜) (Riemannian.volumeMeasure g) :=
    (IsSmoothHermitianBundle.contMDiff_inner s s).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, sectionInner,
    ← integral_re hint, Real.sqrt_eq_rpow, ENNReal.toReal_ofNat, one_div]
  simp

end Manifold

namespace EllipticPatch

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace 𝕜 (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)] [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V]
  {A : Atlas n M}

/-- In a patch the `L²` norm of a piece and the norm of order zero of its coefficients bound each
other. -/
theorem Atlas.exists_piece_l2_bounds (hA : A.Fits F V) (i : Fin A.card) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ s : contMDiffSections (𝓡 n) 𝕜 F V,
      eLpNorm (fun x => ‖(A.piece i s).1 x‖) 2 (Riemannian.volumeMeasure g) ≤
          C * sobNorm 0 (A.pieceCoeffs i s) ∧
        sobNorm 0 (A.pieceCoeffs i s) ≤
          C * eLpNorm (fun x => ‖(A.piece i s).1 x‖) 2 (Riemannian.volumeMeasure g) := by
  set P := A.patch i
  set e := trivializationAt F V (A.center i)
  set K := tsupport (A.weight i)
  have hK : IsCompact K := (isClosed_tsupport _).isCompact
  have hKP : K ⊆ P.chart.source := A.tsupport_subset i
  obtain ⟨C₀, hC₀, hfib⟩ := exists_fibre_norm_bounds (n := n) (𝕜 := 𝕜) e hK (hKP.trans (hA i))
  obtain ⟨C₁, hC₁, hvol⟩ := P.exists_eLpNorm_bounds g hK hKP
  set a := ‖C₀ * ‖uncplx 𝕜 F‖‖ₑ
  set b := ‖C₀ * ‖cplx 𝕜 F‖‖ₑ
  refine ⟨C₁ * (a + b), ENNReal.mul_ne_top hC₁ (ENNReal.add_ne_top.2
    ⟨enorm_ne_top, enorm_ne_top⟩), fun s => ?_⟩
  set u := A.piece i s
  have hu0 : ∀ x, x ∉ K → u.1 x = 0 := fun x hx => by
    simp [u, Atlas.piece, image_eq_zero_of_notMem_tsupport hx]
  have hsupp : P.SupportedIn u.1 := ⟨K, hK, hKP, hu0⟩
  obtain ⟨hd, htarget, hcube⟩ := P.contDiff_cread (𝕜 := 𝕜) (hA i) u.2 hsupp
  set f : M → ℝ := fun x => ‖u.1 x‖
  obtain ⟨h1, h2⟩ := hvol f (continuous_norm_section u).aestronglyMeasurable
    (support_subset_iff'.2 fun x hx => by simp [f, hu0 x hx])
  set R : (Fin n → ℝ) → ℝ := P.chart.target.indicator (f ∘ P.chart.symm)
  have hR : ∀ y, ‖R y‖ ≤ C₀ * ‖uncplx 𝕜 F‖ * ‖P.cread 𝕜 e u.1 y‖ ∧
      ‖P.cread 𝕜 e u.1 y‖ ≤ C₀ * ‖cplx 𝕜 F‖ * ‖R y‖ := by
    intro y
    by_cases hy : y ∈ P.chart.target
    · have hRy : R y = ‖u.1 (P.chart.symm y)‖ := indicator_of_mem hy _
      have hcr : P.cread 𝕜 e u.1 y = cplx 𝕜 F (e ⟨P.chart.symm y, u.1 (P.chart.symm y)⟩).2 := by
        rw [Patch.cread, P.read_of_mem _ hy]
      rw [hRy, norm_norm, hcr]
      by_cases hk : P.chart.symm y ∈ K
      · obtain ⟨g1, g2⟩ := hfib _ hk (u.1 (P.chart.symm y))
        constructor
        · rw [mul_assoc]
          refine g1.trans (mul_le_mul_of_nonneg_left ?_ hC₀)
          have := (uncplx 𝕜 F).le_opNorm
            (cplx 𝕜 F (e ⟨P.chart.symm y, u.1 (P.chart.symm y)⟩).2)
          rwa [uncplx_cplx] at this
        · refine ((cplx 𝕜 F).le_opNorm _).trans
            ((mul_le_mul_of_nonneg_left g2 (norm_nonneg _)).trans_eq ?_)
          ring
      · rw [hu0 _ hk, (e.linear 𝕜 (hA i (P.chart.map_target hy))).map_zero]
        simp
    · have hz : P.cread 𝕜 e u.1 y = 0 := by simp [Patch.cread, Patch.read, hy]
      simp [R, hy, hz]
  have hsob : sobNorm 0 (A.pieceCoeffs i s) = eLpNorm (P.cread 𝕜 e u.1) 2 volume :=
    sobNorm_zero_coeff_of_tsupport hcube hd.continuous
  rw [hsob]
  constructor
  · refine h1.trans ((mul_le_mul' le_rfl ?_).trans_eq (mul_assoc _ _ _).symm)
    refine ((eLpNorm_mono_real (g := (C₀ * ‖uncplx 𝕜 F‖) • fun y => ‖P.cread 𝕜 e u.1 y‖)
      fun y => (hR y).1).trans (eLpNorm_const_smul_le.trans ?_))
    rw [eLpNorm_norm]
    exact mul_le_mul' le_self_add le_rfl
  · refine (eLpNorm_mono_real (g := (C₀ * ‖cplx 𝕜 F‖) • fun y => ‖R y‖)
      fun y => (hR y).2).trans (eLpNorm_const_smul_le.trans ?_)
    rw [eLpNorm_norm]
    refine (mul_le_mul' le_rfl h2).trans ?_
    rw [← mul_assoc, mul_comm _ C₁]
    exact mul_le_mul' (mul_le_mul' le_rfl le_add_self) le_rfl

/-- The `L²` norm is bounded by the size of order zero. -/
theorem Atlas.exists_sqrt_sectionInner_le (hA : A.Fits F V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ s : contMDiffSections (𝓡 n) 𝕜 F V,
      ENNReal.ofReal (Real.sqrt (RCLike.re (sectionInner g s s))) ≤ C * A.size 0 s := by
  choose C hC hb using Atlas.exists_piece_l2_bounds g (𝕜 := 𝕜) hA
  refine ⟨∑ i, C i, ENNReal.sum_ne_top.2 fun i _ => hC i, fun s => ?_⟩
  rw [ofReal_sqrt_sectionInner_eq_eLpNorm, Finset.sum_mul]
  have hpt : ∀ x, ‖‖s.1 x‖‖ ≤ (∑ i, fun x => ‖(A.piece i s).1 x‖) x := fun x => by
    rw [norm_norm, Finset.sum_apply]
    conv_lhs => rw [← A.sum_piece s]
    simp only [Submodule.coe_sum, Finset.sum_apply]
    exact norm_sum_le _ _
  refine (eLpNorm_mono_real hpt).trans ((eLpNorm_sum_le (fun i _ =>
    (continuous_norm_section (A.piece i s)).aestronglyMeasurable) one_le_two).trans
      (Finset.sum_le_sum fun i _ => ((hb i s).1).trans (mul_le_mul' le_rfl ?_)))
  exact Finset.single_le_sum (f := fun j => sobNorm 0 (A.pieceCoeffs j s))
    (fun _ _ => bot_le) (Finset.mem_univ i)

/-- The size of order zero is bounded by the `L²` norm. -/
theorem Atlas.exists_size_zero_le (hA : A.Fits F V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ s : contMDiffSections (𝓡 n) 𝕜 F V,
      A.size 0 s ≤ C * ENNReal.ofReal (Real.sqrt (RCLike.re (sectionInner g s s))) := by
  choose C hC hb using Atlas.exists_piece_l2_bounds g (𝕜 := 𝕜) hA
  choose B hB using fun i => isCompact_univ.exists_bound_of_continuousOn
    (A.weight i).contMDiff.continuous.continuousOn
  refine ⟨∑ i, C i * ‖B i‖ₑ, ENNReal.sum_ne_top.2 fun i _ =>
    ENNReal.mul_ne_top (hC i) enorm_ne_top, fun s => ?_⟩
  rw [ofReal_sqrt_sectionInner_eq_eLpNorm, Finset.sum_mul, Atlas.size]
  refine Finset.sum_le_sum fun i _ => ((hb i s).2).trans ?_
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ((eLpNorm_mono_real (g := B i • fun x => ‖s.1 x‖) fun x => ?_).trans
    eLpNorm_const_smul_le)
  rw [norm_norm, Atlas.piece, contMDiffSections.smulFun_apply, norm_smul, RCLike.norm_ofReal,
    ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hB i x (mem_univ x)) (norm_nonneg _)

end EllipticPatch
