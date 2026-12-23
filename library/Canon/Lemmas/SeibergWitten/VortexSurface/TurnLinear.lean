/-
Linear equations on punctured surfaces that are complex linear for other complex structures.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.StraightTerm
import Canon.Lemmas.EmbeddedContact.Nearby.TermBound
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareFredholm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.BoundedMap
import Canon.Lemmas.SeibergWitten.VortexSurface.BorderedApproximation

/-!
# Equations that are complex linear for other complex structures

The linear equation `dk(Y) + i dk(iY) = B (k, dk)` on a punctured surface may be complex linear for
complex structures of the values that depend on the point, as the linearised equation of a surface
near a holomorphic curve is for those of the normal planes. We consider structures that are standard
at the punctures. They act on the functions of class `L²_1`, since these are bounded by their values
and the equation.

## Main definition

* `EmbeddedContact.IsTurnLinear Y j B`: the equation is complex linear for the structures `j`.

## Main results

* `EmbeddedContact.norm_le_termOperator`: the bound by the values and the equation.
* `EmbeddedContact.IsTurnLinear.exists_turn`: the complex structures on the functions.
-/

universe u

open Complex FarFloer.Taubes Filter MeasureTheory FurtherProofs.InstantonKnot
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {Y : v.Domain → ℂ} [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
  (hY : IsSurfaceField v σ l Y) {B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ}

/-- Functions with a square integrable derivative are bounded by the operator and their values. -/
theorem norm_le_termOperator {C : ℝ} (hB : IsBoundedTerm v B) (hC0 : 0 ≤ C)
    (hC : ∀ z ∈ v.interior, ‖B z‖ ≤ C)
    (h1 : ∀ z ∈ v.interior, ∀ P, ‖B z (0, P)‖ ≤ 1 / 4 * ‖P‖) (K : SobolevField hY) :
    ‖K‖ ≤ 2 * ‖termOperator hY hB K‖ + (2 * C + 1) *
      ‖(MetricBundle.trivial (surfaceMetric hY) ℂ).jetValue K‖ := by
  set F := MetricBundle.trivial (surfaceMetric hY) ℂ
  set μ := (surfaceMetric hY).volume
  set T := termOperator hY hB K
  set D := F.diracOperator ![.id ℝ ℂ, mulI] 0 K
  have h2 : ‖D - T‖ ≤ C * ‖F.jetValue K‖ + 1 / 4 * ‖F.jetGradient K‖ := by
    have e1 {W : Type} [NormedAddCommGroup W] (f : Lp W 2 μ) : ‖(Lp.memLp f).norm.toLp‖ = ‖f‖ := by
      rw [Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]
    have e2 := Lp.norm_le_norm_of_ae_le (f := D - T)
      (g := C • (Lp.memLp (F.jetValue K)).norm.toLp +
        (1 / 4 : ℝ) • (Lp.memLp (F.jetGradient K)).norm.toLp) ?_
    · refine e2.trans ((norm_add_le _ _).trans_eq ?_)
      rw [norm_smul, norm_smul, e1, e1, Real.norm_of_nonneg hC0]
      norm_num
    · filter_upwards [ae_diracOperator_eq hY K, (termOperator_eq_iff hB).1 (rfl : _ = T),
        Lp.coeFn_sub D T, Lp.coeFn_add (C • (Lp.memLp (F.jetValue K)).norm.toLp)
          ((1 / 4 : ℝ) • (Lp.memLp (F.jetGradient K)).norm.toLp),
        Lp.coeFn_smul C (Lp.memLp (F.jetValue K)).norm.toLp,
        Lp.coeFn_smul (1 / 4 : ℝ) (Lp.memLp (F.jetGradient K)).norm.toLp,
        (Lp.memLp (F.jetValue K)).norm.coeFn_toLp, (Lp.memLp (F.jetGradient K)).norm.coeFn_toLp]
        with z k1 k2 k3 k4 k5 k6 k7 k8
      have k9 : D z - T z = B z (weakJet hY K z) := by
        rw [k1, k2]
        ring
      rw [k3, Pi.sub_apply, k9, k4, Pi.add_apply, k5, k6, Pi.smul_apply, Pi.smul_apply, k7, k8]
      have k10 : weakJet hY K z = (F.jetValue K z, 0) + (0, (weakJet hY K z).2) :=
        Prod.ext (add_zero _).symm (zero_add _).symm
      have k11 : ‖((F.jetValue K z, 0) : ℂ × ℂ × ℂ)‖ = ‖F.jetValue K z‖ := by simp
      have k12 : ‖(weakJet hY K z).2‖ ≤ ‖F.jetGradient K z‖ :=
        max_le (PiLp.norm_apply_le (F.jetGradient K z) 0) (PiLp.norm_apply_le _ 1)
      have k13 := (B z).le_of_opNorm_le (hC z z.2) (F.jetValue K z, 0)
      rw [k11] at k13
      rw [k10, map_add, smul_eq_mul, smul_eq_mul]
      refine (norm_add_le _ _).trans (le_trans ?_ (le_abs_self _))
      linarith [h1 z z.2 (weakJet hY K z).2]
  have h3 := norm_jetGradient hY K
  have h4 : ‖K‖ ≤ ‖F.jetValue K‖ + ‖F.jetGradient K‖ := by
    have h : ‖K‖ ^ 2 = ‖F.jetValue K‖ ^ 2 + ‖F.jetGradient K‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 K.1
    refine le_of_sq_le_sq (h.trans_le ?_) (by positivity)
    nlinarith [norm_nonneg (F.jetValue K), norm_nonneg (F.jetGradient K)]
  have h5 := norm_le_norm_add_norm_sub' D T
  rw [← h3] at h5
  nlinarith [norm_nonneg (F.jetValue K), norm_nonneg (F.jetGradient K)]

/-- The linear equation `B` is complex linear for the complex structures `j`, which are standard at
the punctures. -/
structure IsTurnLinear (Y : v.Domain → ℂ) (j : v.Domain → ℂ →L[ℝ] ℂ)
    (B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ j v.interior
  apply_apply {z : v.Domain} : z ∈ v.interior → ∀ w, j z (j z w) = -w
  tendsto {p : v.Domain} : p ∈ v.punctures → Tendsto j (𝓝[≠] p) (𝓝 (I • .id ℝ ℂ))
  exists_eq {z : v.Domain} : z ∈ v.interior → ∃ x y : ℝ, ∀ P : ℂ × ℂ,
    P.1 + I * P.2 - B z (0, P) = -I * (j z P.1 - (x • P.1 + y • P.2))
  operator_eq {f : v.Domain → ℂ} {z : v.Domain} : z ∈ v.interior →
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z →
      let L (f : v.Domain → ℂ) : ℂ := surfaceOperator v Y 0 f z - B z (fieldJet Y f z)
      L (fun z => j z (f z)) = -I * j z (I * L f)

variable {hY} {j : v.Domain → ℂ →L[ℝ] ℂ}

omit [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] in
/-- The complex structures are bounded. -/
theorem IsTurnLinear.norm_le (h : IsTurnLinear Y j B)
    (h1 : ∀ z ∈ v.interior, ∀ P, ‖B z (0, P)‖ ≤ 1 / 4 * ‖P‖) {z : v.Domain} (hz : z ∈ v.interior) :
    ‖j z‖ ≤ 2 := by
  obtain ⟨x, y, hxy⟩ := h.exists_eq hz
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun w => ?_
  have h2 := norm_turn_add_le (h.apply_apply hz) hxy (h1 z hz) (-I * w)
  have h3 : I * (-I * w) = w := by linear_combination -w * I_mul_I
  have h4 : ‖-I * w‖ = ‖w‖ := by simp
  rw [h3, h4] at h2
  have h5 := norm_sub_le (-I * w + j z w) (-I * w)
  rw [add_sub_cancel_left, h4] at h5
  linarith [norm_nonneg w]

/-- **The complex structures** act on the functions of class `L²_1`. -/
theorem IsTurnLinear.exists_turn [CompactSpace v.Domain] (h : IsTurnLinear Y j B)
    (hB : IsBoundedTerm v B) (h1 : ∀ z ∈ v.interior, ∀ P, ‖B z (0, P)‖ ≤ 1 / 4 * ‖P‖) :
    ∃ (J : SobolevField hY →L[ℝ] SobolevField hY) (J' : SquareField hY →L[ℝ] SquareField hY),
      (∀ K, J (J K) = -K ∧ termOperator hY hB (J K) = J' (termOperator hY hB K) ∧
        ∀ᵐ z ∂(surfaceMetric hY).volume, (weakJet hY (J K) z).1 = j z (weakJet hY K z).1) ∧
      ∀ f, J' (J' f) = -f ∧ J' f =ᵐ[(surfaceMetric hY).volume] fun z => -I * j z (I * f z) := by
  set F := MetricBundle.trivial (surfaceMetric hY) ℂ
  set μ := (surfaceMetric hY).volume
  set T := termOperator hY hB
  have hj : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ fun z : surface v => j z := fun z =>
    contMDiffAt_subtype_iff.2 (h.contMDiffOn.contMDiffAt (isOpen_punctured.mem_nhds z.2))
  let j' (z : v.Domain) : ℂ →L[ℝ] ℂ := -(mulI.comp ((j z).comp mulI))
  have hj' (z : v.Domain) (w : ℂ) : j' z w = -I * j z (I * w) := (neg_mul _ _).symm
  have hjm : MemLp (fun z : surface v => j z) ∞ μ :=
    memLp_top_of_bound hj.continuous.aestronglyMeasurable 2 (ae_of_all _ fun z => h.norm_le h1 z.2)
  have hjn' (z : v.Domain) (hz : z ∈ v.interior) : ‖j' z‖ ≤ 2 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun w => by
      rw [hj', norm_mul, norm_neg, norm_I, one_mul]
      refine ((j z).le_of_opNorm_le (h.norm_le h1 hz) _).trans_eq ?_
      rw [norm_mul, norm_I, one_mul]
  have hjm' : MemLp (fun z : surface v => j' z) ∞ μ :=
    memLp_top_of_bound (continuous_const.clm_comp (hj.continuous.clm_comp
      continuous_const)).neg.aestronglyMeasurable 2 (ae_of_all _ fun z => hjn' z z.2)
  have hs (w : surface v → ℂ) (hw : F.IsSmooth w) : F.IsSmooth fun z => j z (w z) :=
    MetricBundle.isSmooth_trivial.2 (hj.clm_apply (MetricBundle.isSmooth_trivial.1 hw))
  have e1 {J K : SobolevField hY} {w : surface v → ℂ} (hJ : F.IsJet J.1 w)
      (hK : F.IsJet K.1 fun z => j z (w z)) : F.jetValue K = fieldMulL μ _ hjm (F.jetValue J) ∧
        T K = fieldMulL μ _ hjm' (T J) := by
    constructor
    · refine Lp.ext ?_
      filter_upwards [hJ.fst_ae_eq, hK.fst_ae_eq, coeFn_fieldMulL hjm (F.jetValue J)]
        with z k1 k2 k3
      rw [k3]
      exact k2.trans (congrArg (j z) k1.symm)
    · let f (z : v.Domain) : ℂ := Function.extend Subtype.val w (0 : v.Domain → ℂ) z
      have hf (z : surface v) : f z = w z := Subtype.val_injective.extend_apply _ _ _
      have k1 : F.IsJet J.1 fun z : surface v => f z := (funext hf).symm ▸ hJ
      have k2 : F.IsJet K.1 fun z : surface v => j z (f z) := by
        simpa only [hf] using hK
      refine Lp.ext ?_
      filter_upwards [SeibergWitten.VortexSurface.termOperator_ae_eq hY hB k1,
        SeibergWitten.VortexSurface.termOperator_ae_eq hY hB (g := fun z => j z (f z)) k2,
        coeFn_fieldMulL hjm' (T J)] with z k3 k4 k5
      rw [k5, k4, k3, hj']
      exact h.operator_eq z.2 ((contMDiffAt_subtype_iff.1
        (MetricBundle.isSmooth_trivial.1 k1.isSmooth z)).mdifferentiableAt (by simp))
  obtain ⟨C, hC⟩ := hB.exists_norm_le
  have e0 {P : v.Domain → ℂ →L[ℝ] ℂ} (hP : MemLp (fun z : surface v => P z) ∞ μ)
      (h2 : ∀ z ∈ v.interior, ‖P z‖ ≤ 2) (f : SquareField hY) : ‖fieldMulL μ _ hP f‖ ≤ 2 * ‖f‖ :=
    norm_fieldMulL_apply_le hP f (ae_of_all _ fun z _ => h2 z z.2)
  obtain ⟨J, hJ⟩ := MetricBundle.exists_jetMap_of_norm_le (F := F) (Y := fun z : surface v => j z)
    (C := 2 * (2 * ‖T‖) + (2 * max C 0 + 1) * 2) (fun w _ => hs w) fun J K w _ hJ hK => by
      have k1 := norm_le_termOperator hY hB (le_max_right C 0)
        (fun z hz => (hC z hz).trans (le_max_left _ _)) h1 K
      have k2 := e0 hjm (fun z hz => h.norm_le h1 hz) (F.jetValue J)
      have k3 := e0 hjm' hjn' (T J)
      rw [← (e1 hJ hK).1] at k2
      rw [← (e1 hJ hK).2] at k3
      have k4 := T.le_opNorm J
      have k5 : ‖F.jetValue J‖ ≤ ‖J‖ := norm_jetPart_le hY 0 J
      have k6 : 0 ≤ 2 * max C 0 + 1 := by positivity
      have k7 : ‖T K‖ ≤ 2 * (‖T‖ * ‖J‖) := k3.trans (mul_le_mul_of_nonneg_left k4 zero_le_two)
      have k8 : ‖F.jetValue K‖ ≤ 2 * ‖J‖ := k2.trans (mul_le_mul_of_nonneg_left k5 zero_le_two)
      refine (k1.trans (add_le_add (mul_le_mul_of_nonneg_left k7 zero_le_two)
        (mul_le_mul_of_nonneg_left k8 k6))).trans_eq ?_
      ring
  have e2 (K : SobolevField hY) : F.jetValue (J K) = fieldMulL μ _ hjm (F.jetValue K) ∧
      T (J K) = fieldMulL μ _ hjm' (T K) :=
    MetricBundle.jets_induction (P := fun K => F.jetValue (J K) = fieldMulL μ _ hjm (F.jetValue K) ∧
      T (J K) = fieldMulL μ _ hjm' (T K))
      ((isClosed_eq (F.jetValue ∘L J).continuous (fieldMulL μ _ hjm ∘L F.jetValue).continuous).inter
        (isClosed_eq (T ∘L J).continuous (fieldMulL μ _ hjm' ∘L T).continuous))
      (fun K w hw hK => e1 hK (hJ K w hw hK)) K
  have e3 (K : SobolevField hY) : ∀ᵐ z ∂μ, (weakJet hY (J K) z).1 = j z (weakJet hY K z).1 := by
    filter_upwards [coeFn_fieldMulL hjm (F.jetValue K)] with z hz
    exact (congrArg (fun f : SquareField hY => f z) (e2 K).1).trans hz
  have e4 (f : SquareField hY) : fieldMulL μ _ hjm' f =ᵐ[μ] fun z => -I * j z (I * f z) :=
    (coeFn_fieldMulL hjm' f).trans (.of_forall fun z => hj' z _)
  refine ⟨J, fieldMulL μ _ hjm', fun K => ⟨F.injective_jetValue (Eq.trans (Lp.ext ?_)
    (map_neg _ _).symm), (e2 K).2, e3 K⟩, fun f => ⟨Lp.ext ?_, e4 f⟩⟩
  · filter_upwards [e3 (J K), e3 K, Lp.coeFn_neg (F.jetValue K)] with z k1 k2 k3
    rw [k3, Pi.neg_apply]
    exact k1.trans ((congrArg (j z) k2).trans (h.apply_apply z.2 _))
  · filter_upwards [e4 (fieldMulL μ _ hjm' f), e4 f, Lp.coeFn_neg f] with z k1 k2 k3
    have k4 : I * (-I * j z (I * f z)) = j z (I * f z) := by
      linear_combination -(j z (I * f z)) * I_mul_I
    rw [k1, k2, k3, Pi.neg_apply, k4, h.apply_apply z.2]
    linear_combination f z * I_mul_I

end EmbeddedContact
