/-
The oscillation of a function on a closed framed three-manifold.
-/
import Canon.Lemmas.FloerAnalysis.LP.Morrey
import Canon.Lemmas.Manifold.Divergence.Frame
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.Manifold.SobolevEmbedding.ChartDeriv
import Mathlib.Algebra.Order.Chebyshev

/-!
# The inequality of Morrey on a framed three-manifold

On a closed connected three-manifold with a frame the oscillation of a continuously differentiable
function is bounded by the fourth root of the integral of the fourth powers of its derivatives
along the frame: in a ball of a chart this is Morrey's inequality, and finitely many balls cover.

* `FarTopology.InstantonClosed.exists_nhds_norm_sub_le_four`: the inequality near a point.
* `FarTopology.InstantonClosed.exists_norm_sub_le_four`: the inequality.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory Module Manifold

noncomputable section

namespace FarTopology.InstantonClosed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The sum of the fourth powers of the derivatives along the frame. -/
def derivFour (e : ι → (x : M) → TangentSpace I x) (f : M → V) (x : M) : ℝ :=
  ∑ i, ‖frameDeriv e i f x‖ ^ 4

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] in
/-- The sum of the fourth powers is not negative. -/
theorem derivFour_nonneg (f : M → V) (x : M) : 0 ≤ derivFour e f x :=
  Finset.sum_nonneg fun _ _ => by positivity

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [FiniteDimensional ℝ E] in
/-- The sum of the fourth powers is continuous. -/
theorem continuous_derivFour (he : IsLocalFrameOn I E ∞ e univ) {f : M → V}
    (hf : ContMDiff I 𝓘(ℝ, V) 1 f) : Continuous (derivFour e f) :=
  continuous_finsetSum _ fun i _ => ((continuous_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hf le_rfl).norm.pow 4)

variable [CompactSpace M] [CompleteSpace V]

/-- Morrey's inequality near a point. -/
theorem exists_nhds_norm_sub_le_four (he : IsLocalFrameOn I E ∞ e univ) (hE : finrank ℝ E = 3)
    (x₀ : M) : ∃ N ∈ 𝓝 x₀, ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) 1 f →
      ∀ x ∈ N, ∀ y ∈ N,
        ‖f x - f y‖ ≤ C * (∫ z, derivFour e f z ∂frameVolume e) ^ (1 / 4 : ℝ) := by
  classical
  set μ := (finBasis ℝ E).addHaar
  set φ := extChartAt I x₀
  set T := φ.target
  have hT : IsOpen T := isOpen_extChartAt_target_of_boundaryless x₀
  obtain ⟨r, hr, hrT⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hT.mem_nhds (mem_extChartAt_target x₀))
  set D := Metric.closedBall (φ x₀) r
  have hDc : IsCompact D := isCompact_closedBall _ _
  have hDm : MeasurableSet D := hDc.measurableSet
  have hD0 : μ D ≠ 0 := (Metric.measure_closedBall_pos μ _ hr).ne'
  obtain ⟨m, hm, hmρ⟩ : ∃ m : ℝ, 0 < m ∧ ∀ y ∈ D, m ≤ (chartDensity e x₀ y).toReal :=
    hDc.exists_forall_le' ((contDiffOn_toReal_chartDensity he x₀).continuousOn.mono hrT)
      fun y hy => toReal_chartDensity_pos he x₀ (hrT hy)
  choose c hcs hcv using fun j => SobolevEmbedding.exists_coordinates he x₀ (finBasis ℝ E j)
  choose R hR using fun j i => hDc.exists_bound_of_continuousOn ((hcs j i).continuousOn.mono hrT)
  obtain ⟨Cb, hCb0, hCb⟩ := (finBasis ℝ E).exists_opNorm_le (F := V)
  set S : ℝ := Cb * ∑ j, ∑ i, |R j i| with hS
  have hS0 : 0 ≤ S := mul_nonneg hCb0.le (by positivity)
  set A : ℝ≥0∞ := 2 * ENNReal.ofReal (2 * r * ((4 : ℝ) / (4 - finrank ℝ E))) *
    μ D ^ (-(1 / (4 : ℝ)))
  have hDfin : μ D ≠ ⊤ := hDc.measure_lt_top.ne
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_ne_zero hD0 hDfin)
  set Q : ℝ := ((Fintype.card ι : ℝ) + 1) ^ 3 * S ^ 4 * m⁻¹ with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨φ.source ∩ φ ⁻¹' D, inter_mem (extChartAt_source_mem_nhds x₀)
    ((continuousAt_extChartAt x₀).preimage_mem_nhds (Metric.closedBall_mem_nhds _ hr)),
    A.toReal * Q ^ (1 / 4 : ℝ), by positivity, fun f hf x hx y hy => ?_⟩
  set u : E → V := f ∘ φ.symm
  have hu : ContDiffOn ℝ 1 u T := contMDiffOn_iff_contDiffOn.1
    (hf.comp_contMDiffOn ((contMDiffOn_extChartAt_symm (n := ∞) x₀).of_le (by simp)))
  have hud : ∀ z ∈ D, HasFDerivWithinAt u (fderiv ℝ u z) D z := fun z hz =>
    ((hu.differentiableOn (by norm_num)).differentiableAt
      (hT.mem_nhds (hrT hz))).hasFDerivAt.hasFDerivWithinAt
  have hbd : ∀ z ∈ D, ‖fderiv ℝ u z‖ ^ 4 ≤
      ((Fintype.card ι : ℝ) + 1) ^ 3 * S ^ 4 * derivFour e f (φ.symm z) := by
    intro z hz
    have hd : MDifferentiableAt I 𝓘(ℝ, V) f (φ.symm z) := hf.mdifferentiableAt (by norm_num)
    have h1 : ‖fderiv ℝ u z‖ ≤ S * ∑ i, ‖frameDeriv e i f (φ.symm z)‖ := by
      rw [hS, mul_assoc]
      refine hCb (by positivity) fun j => ?_
      rw [← hcv j z (hrT hz), map_sum, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (le_trans ?_ (Finset.single_le_sum
        (f := fun j => (∑ i, |R j i|) * ∑ i, ‖frameDeriv e i f (φ.symm z)‖)
        (fun j _ => by positivity) (Finset.mem_univ j)))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [map_smul, norm_smul,
        fderiv_comp_extChartAt_symm_chartVectorField (e i) x₀ (hrT hz) hd]
      exact mul_le_mul ((hR j i z hz).trans (le_abs_self _))
        (Finset.single_le_sum (f := fun i => ‖frameDeriv e i f (φ.symm z)‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ i)) (norm_nonneg _) (abs_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 4).trans ?_
    rw [mul_pow, mul_comm (_ ^ 3) (S ^ 4), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (pow_sum_le_card_mul_sum_pow (fun i _ => norm_nonneg _) 3).trans ?_
    simp only [Finset.card_univ, derivFour]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by linarith) 3) (Finset.sum_nonneg fun _ _ => by positivity)
  set ν := (μ.restrict T).withDensity (chartDensity e x₀)
  have hμν : ENNReal.ofReal m • μ.restrict D ≤ ν.restrict D := by
    rw [restrict_withDensity hDm, Measure.restrict_restrict hDm, inter_eq_left.2 hrT,
      ← withDensity_const]
    exact withDensity_mono ((ae_restrict_iff' hDm).2 (ae_of_all _ fun z hz =>
      (ENNReal.ofReal_le_iff_le_toReal (chartDensity_ne_top he x₀ (hrT hz))).2 (hmρ z hz)))
  have hm0 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.2 hm).ne'
  have := isLocallyFiniteMeasure_frameVolume he
  have hint : Integrable (derivFour e f) (frameVolume e) :=
    (continuous_derivFour he hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hL : ∫⁻ z in D, ‖fderiv ℝ u z‖ₑ ^ (4 : ℝ) ∂μ ≤
      ENNReal.ofReal (Q * ∫ z, derivFour e f z ∂frameVolume e) := by
    calc ∫⁻ z in D, ‖fderiv ℝ u z‖ₑ ^ (4 : ℝ) ∂μ
        ≤ ∫⁻ z in D, ENNReal.ofReal (((Fintype.card ι : ℝ) + 1) ^ 3 * S ^ 4) *
            ENNReal.ofReal (derivFour e f (φ.symm z)) ∂μ := by
          refine setLIntegral_mono' hDm fun z hz => ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
            ← ENNReal.ofReal_mul (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
          exact ENNReal.ofReal_le_ofReal (hbd z hz)
      _ = ENNReal.ofReal (((Fintype.card ι : ℝ) + 1) ^ 3 * S ^ 4) *
            ∫⁻ z in D, ENNReal.ofReal (derivFour e f (φ.symm z)) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (((Fintype.card ι : ℝ) + 1) ^ 3 * S ^ 4) *
            ((ENNReal.ofReal m)⁻¹ * ENNReal.ofReal (∫ z, derivFour e f z ∂frameVolume e)) := by
          refine mul_le_mul' le_rfl ?_
          rw [← ENNReal.mul_le_mul_iff_right hm0 ENNReal.ofReal_ne_top, ← mul_assoc,
            ENNReal.mul_inv_cancel hm0 ENNReal.ofReal_ne_top, one_mul, ← smul_eq_mul,
            ← lintegral_smul_measure]
          refine (lintegral_mono' hμν le_rfl).trans ((setLIntegral_le_lintegral _ _).trans ?_)
          rw [← lintegral_map' (continuous_derivFour he hf).measurable.ennreal_ofReal.aemeasurable
            (aemeasurable_extChartAt_symm x₀ _ _), ofReal_integral_eq_lintegral_ofReal hint
            (ae_of_all _ (derivFour_nonneg f))]
          exact lintegral_mono' (le_iSup (chartVolume e) x₀) le_rfl
      _ = _ := by
          rw [← ENNReal.ofReal_inv_of_pos hm,
            ← ENNReal.ofReal_mul (inv_nonneg.2 hm.le), ← ENNReal.ofReal_mul (by positivity),
            ← mul_assoc]
  have hdim : (finrank ℝ E : ℝ) < 4 := by rw [hE]; norm_num
  have h := FloerAnalysis.enorm_sub_le_morrey (μ := μ) (u := u) (u' := fderiv ℝ u) (p := 4)
    (R := 2 * r) (convex_closedBall _ _) hDm (fun a ha b hb => by
      have h1 := dist_triangle_right b a (φ x₀)
      rw [dist_eq_norm] at h1
      linarith [Metric.mem_closedBall.1 ha, Metric.mem_closedBall.1 hb])
    (by norm_num) hdim hD0 hud ((hu.continuousOn_fderiv_of_isOpen hT le_rfl).mono hrT) hy.2 hx.2
  have h' : ‖u (φ x) - u (φ y)‖ₑ ≤
      A * ENNReal.ofReal (Q * ∫ z, derivFour e f z ∂frameVolume e) ^ (1 / (4 : ℝ)) :=
    h.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hL (by norm_num)))
  simp only [u, Function.comp_apply, φ.left_inv hx.1, φ.left_inv hy.1] at h'
  have hI : 0 ≤ ∫ z, derivFour e f z ∂frameVolume e := integral_nonneg (derivFour_nonneg f)
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hQ0 hI) (by norm_num),
    ← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (by positivity), Real.mul_rpow hQ0 hI] at h'
  rwa [mul_assoc]

/-- **Morrey's inequality on a closed connected framed three-manifold.** -/
theorem exists_norm_sub_le_four [ConnectedSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    (hE : finrank ℝ E = 3) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) 1 f →
      ∀ x y, ‖f x - f y‖ ≤ C * (∫ z, derivFour e f z ∂frameVolume e) ^ (1 / 4 : ℝ) := by
  let N := fun f : M → V => (∫ z, derivFour e f z ∂frameVolume e) ^ (1 / 4 : ℝ)
  have hN : ∀ f, 0 ≤ N f := fun f => Real.rpow_nonneg (integral_nonneg (derivFour_nonneg f)) _
  choose U hU C hC0 hC using fun x₀ : M =>
    exists_nhds_norm_sub_le_four (V := V) he hE x₀
  obtain ⟨x₁⟩ := (inferInstance : Nonempty M)
  set S : Set M := {y | ∃ D : ℝ, ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) 1 f →
    ‖f x₁ - f y‖ ≤ D * N f}
  have hstep : ∀ y₀, ∀ y ∈ U y₀, ∀ z ∈ U y₀, y ∈ S → z ∈ S := by
    rintro y₀ y hy z hz ⟨D, hD⟩
    refine ⟨D + C y₀, fun f hf => ?_⟩
    rw [add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (f y) _).trans
      (add_le_add (hD f hf) (hC y₀ f hf y hy z hz))
  have hSo : IsOpen S := isOpen_iff_mem_nhds.2 fun y hy => mem_of_superset (hU y) fun z hz =>
    hstep y y (mem_of_mem_nhds (hU y)) z hz hy
  have hSc : IsClosed S := isOpen_compl_iff.1 <| isOpen_iff_mem_nhds.2 fun y hy =>
    mem_of_superset (hU y) fun z hz hzS => hy (hstep y z hz y (mem_of_mem_nhds (hU y)) hzS)
  have hS : S = univ := IsClopen.eq_univ ⟨hSc, hSo⟩ ⟨x₁, 0, fun f _ => by simp⟩
  have hall : ∀ y, ∃ D : ℝ, ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) 1 f →
      ‖f x₁ - f y‖ ≤ D * N f := fun y => (hS ▸ mem_univ y : y ∈ S)
  choose D hD using hall
  obtain ⟨t, -, ht⟩ := (isCompact_univ (X := M)).elim_nhds_subcover U fun x _ => hU x
  set B : ℝ := ∑ p ∈ t, (|D p| + C p) with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun p _ => add_nonneg (abs_nonneg _) (hC0 p)
  have h1 : ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) 1 f → ∀ x, ‖f x₁ - f x‖ ≤ B * N f := by
    intro f hf x
    obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f p) _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun p => |D p| + C p)
        (fun p _ => add_nonneg (abs_nonneg _) (hC0 p)) hp) (hN f)))
    rw [add_mul]
    exact add_le_add ((hD p f hf).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hN f)))
      (hC p f hf p (mem_of_mem_nhds (hU p)) x hx)
  refine ⟨2 * B, by positivity, fun f hf x y => ?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f x₁) _).trans ?_
  rw [norm_sub_rev (f x)]
  linarith [h1 f hf x, h1 f hf y, show N f = (∫ z, derivFour e f z ∂frameVolume e) ^ (1 / 4 : ℝ)
    from rfl]

end FarTopology.InstantonClosed

end
