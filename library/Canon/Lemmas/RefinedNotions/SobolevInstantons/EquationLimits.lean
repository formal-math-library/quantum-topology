/-
Limits of the perturbed equation of anti-self-duality over orbifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.QuietEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SobolevEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.PointwiseDerivative

/-!
# Limits of the equation of anti-self-duality

Over an orbifold of dimension four with cylindrical ends let connections form a Cauchy sequence of
class `L²_1`.  If the left side of the perturbed equation of anti-self-duality tends to zero at
almost every point, it does so in square mean.  At a point the left side is continuous in the norm
of class `C¹` over compact sets.

## Main results

* `RefinedNotions.tendsto_equation_sub`: the continuity at a point.
* `RefinedNotions.tendsto_eLpNorm_equation`: the limit in square mean.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Filter MeasureTheory Set
open FurtherProofs.Orbifold
open FurtherProofs.InstantonKnot (imaginaryPart symbolMap symbolMap_apply toForm
  toForm_imaginaryPart valueSymbol)
open FurtherProofs.PropertyP (FormSpace formBracket norm_formBracket_le selfDualForm)

noncomputable section

namespace RefinedNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {P : Perturbation F} {A a : M → FormSpace}

omit [T2Space M] in
/-- The components of the left side of the equation at the sum of two connections. -/
private theorem equation_add_apply (hA : F.IsConnection A) (ha : F.IsConnection a) (x : M) :
    (P.equation (A + a) x - P.equation A x) 0 = 0 ∧ ∀ i : Fin 3,
      (P.equation (A + a) x - P.equation A x) i.succ = (F.deformation A a x +
        (1 / 2 : ℝ) • formBracket (a x) (a x) + (P.toFun (A + a) x - P.toFun A x)) i.succ := by
  have h0 {B : M → FormSpace} (hB : F.IsConnection B) : P.equation B x 0 = 0 :=
    (zero_add _).trans (P.apply_zero x hB)
  refine ⟨(congrArg₂ (· - ·) (h0 (hA.add ha)) (h0 hA)).trans (sub_zero 0), fun i => ?_⟩
  have h1 := QuaternionBundle.selfDualCurvature_add (hA.1.isDiffAt x) (ha.1.isDiffAt x) i
  have h2 (B : M → FormSpace) : P.equation B x i.succ =
      F.selfDualCurvature B i x + P.toFun B x i.succ := rfl
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, h2]
  rw [show A + a = fun y => A y + a y from rfl, h1]
  abel

/-- Forms without a first component. -/
private theorem norm_le_of_succ {v w : FormSpace} (h0 : v 0 = 0)
    (h : ∀ i : Fin 3, v i.succ = w i.succ) : ‖v‖ ≤ ‖w‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, Fin.sum_univ_succ (n := 3)]
  simp only [h0, h, norm_zero]
  linarith [sq_nonneg ‖w 0‖]

/-- **The term of the equation at a point** is Lipschitz, for the bounds on a compact set. -/
private theorem exists_norm_toFun_add_sub_le (P : Perturbation F) (x : M) : ∃ L, IsCompact L ∧
    ∀ (A a : M → FormSpace) (c : ℝ≥0), F.IsConnection A → F.IsConnection a →
      (∀ y ∈ L, ‖a y‖ₑ ≤ c) → ‖P.toFun (A + a) x - P.toFun A x‖ ≤ P.majorant.bound * c := by
  obtain ⟨L, hL, h⟩ := P.exists_enorm_deriv_le x
  refine ⟨L, hL, fun A a c hA ha hc => ?_⟩
  have h1 (s : ℝ) : HasDerivAt (fun s : ℝ => P.toFun (A + s • a) x)
      (P.deriv (A + s • a) a x) s := by
    have h2 := P.hasDerivAt_line (hA.add (ha.const_smul s)) ha x
    rw [← sub_self s] at h2
    refine (h2.comp_sub_const s s).congr_of_eventuallyEq (.of_forall fun t => ?_)
    show P.toFun (A + t • a) x = P.toFun (A + s • a + (t - s) • a) x
    rw [add_assoc, ← add_smul, add_sub_cancel]
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := P.majorant.bound * c)
    (fun s _ => (h1 s).hasDerivWithinAt) fun s _ => by
      exact_mod_cast h (A + s • a) a c (hA.add (ha.const_smul s)) ha hc
  simpa using h2

/-- **The left side of the equation is continuous at a point**, in the norm of class `C¹` over
compact sets. -/
theorem tendsto_equation_sub {A a : ℕ → M → FormSpace} (hA : ∀ n, F.IsConnection (A n))
    (ha : ∀ n, F.IsConnection (a n)) {x : M} {K : ℝ} (hK : ∀ n, ‖A n x‖ ≤ K)
    (h : ∀ L : Set M, IsCompact L → ∀ c : ℝ≥0, 0 < c →
      ∀ᶠ n in atTop, ∀ y ∈ L, F.forms.orderSize 1 (a n) y ≤ c) :
    Tendsto (fun n => P.equation (A n + a n) x - P.equation (A n) x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => F.forms.orderSize 1 (a n) x) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    obtain ⟨c, hc, hcε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    exact (h {x} isCompact_singleton c (ENNReal.coe_pos.1 hc)).mono fun n hn =>
      (hn x rfl).trans hcε.le
  have h2 : Tendsto (fun n => a n x) atTop (𝓝 0) :=
    tendsto_zero_iff_enorm_tendsto_zero.2 <| tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds h1 (fun _ => zero_le) fun n => F.forms.enorm_le_orderSize 1 (a n) x
  have h3 : Tendsto (fun n => F.forms.gradient (a n) x) atTop (𝓝 0) :=
    tendsto_zero_iff_enorm_tendsto_zero.2 <| tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds h1 (fun _ => zero_le) fun n => le_add_self
  have h4 := ((symbolMap (valueSymbol ℍ[ℝ])).continuous.tendsto 0).comp h3
  rw [map_zero] at h4
  have h5 : Tendsto (fun n => formBracket (A n x) (a n x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => (norm_formBracket_le _ _).trans ?_)
      (by simpa using (h2.norm.const_mul K).const_mul 32)
    gcongr
    exact hK n
  have h6 : Tendsto (fun n => (1 / 2 : ℝ) • formBracket (a n x) (a n x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_)
      (by simpa using ((h2.norm.mul h2.norm).const_mul 32).const_mul (1 / 2))
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    gcongr
    exact norm_formBracket_le _ _
  have h7 : Tendsto (fun n => P.toFun (A n + a n) x - P.toFun (A n) x) atTop (𝓝 0) := by
    obtain ⟨L, hL, h7⟩ := exists_norm_toFun_add_sub_le P x
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨c, hc, hcε⟩ := exists_pos_mul_lt hε (P.majorant.bound : ℝ)
    filter_upwards [h L hL ⟨c, hc.le⟩ hc] with n hn
    rw [dist_zero_right]
    exact (h7 _ _ _ (hA n) (ha n) fun y hy =>
      (F.forms.enorm_le_orderSize 1 _ y).trans (hn y hy)).trans_lt hcε
  have h8 := (((h4.add h5).add h6).add h7).norm
  rw [add_zero, add_zero, add_zero, norm_zero] at h8
  refine squeeze_zero_norm (fun n => ?_) h8
  obtain ⟨h9, h10⟩ := equation_add_apply (P := P) (hA n) (ha n) x
  refine norm_le_of_succ h9 fun i => (h10 i).trans (congrArg (fun v : FormSpace => v i.succ) ?_)
  rw [QuaternionBundle.deformation_eq, Function.comp_apply, symbolMap_apply]
  rfl

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ}

/-- **The limit of the left side of the equation** in square mean is the limit at the points. -/
theorem tendsto_eLpNorm_equation (W : F.Ends N ε) (P : Perturbation F) {v : ℕ → W.decayingForms}
    (hv : CauchySeq fun n => W.formJet (v n))
    (h : ∀ᵐ x ∂T.volume, Tendsto (fun n => P.equation (v n).1 x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (P.equation (v n).1) 2 T.volume) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ : ∃ C, F.imaginaryForms.IsEmbedded C :=
    W.isEndSystem.exists_isSobolevPiece_univ.imp' _ fun _ => F.imaginaryForms.isEmbedded
  have hA : F.IsConnection 0 := QuaternionBundle.isConnection_zero
  have hb : ∃ K, ∀ x, ‖(0 : M → FormSpace) x‖ ≤ K := ⟨0, fun x => norm_zero.le⟩
  set s := fun n => P.sliceMap hA hb hC (W.formJet (v n))
  have hs : CauchySeq s := by
    obtain ⟨J, hJ⟩ := cauchySeq_tendsto_of_complete hv
    exact (((Perturbation.hasFDerivAt_sliceMap hA hb hC J).continuousAt.tendsto).comp hJ).cauchySeq
  have h1 (n : ℕ) : ∀ᵐ x ∂T.volume, (P.equation (v n).1 x - P.equation 0 x) 0 = 0 ∧
      ∀ i : Fin 3, (P.equation (v n).1 x - P.equation 0 x) i.succ = toForm (s n x) i.succ := by
    filter_upwards [Perturbation.toForm_sliceMap (P := P) hA hb hC
      (QuaternionBundle.Ends.isJet_formJet (v n))] with x hx
    simp only [toForm_imaginaryPart ((v n).2.1.2 _)] at hx
    have h2 := equation_add_apply (P := P) hA (v n).2.1 x
    rw [← hx, zero_add] at h2
    exact h2
  have h2 (p q : ℕ) : eLpNorm (P.equation (v p).1 - P.equation (v q).1) 2 T.volume ≤
      ‖s p - s q‖ₑ := by
    rw [Lp.enorm_def]
    refine eLpNorm_mono_ae ?_
    filter_upwards [h1 p, h1 q, Lp.coeFn_sub (s p) (s q)] with x hp hq hx
    rw [hx, ← toForm.norm_map, Pi.sub_apply, Pi.sub_apply, map_sub,
      ← sub_sub_sub_cancel_right _ _ (P.equation 0 x)]
    exact norm_le_of_succ ((congrArg₂ (· - ·) hp.1 hq.1).trans (sub_zero 0)) fun i =>
      congrArg₂ (· - ·) (hp.2 i) (hq.2 i)
  have hm (n : ℕ) : AEStronglyMeasurable (P.equation (v n).1) T.volume :=
    ((QuaternionBundle.isSmooth_selfDualCurvature (v n).2.1.1).stronglyMeasurable.add
      (P.isSmooth (v n).2.1).stronglyMeasurable).aestronglyMeasurable
  refine ENNReal.tendsto_nhds_zero.2 fun r hr => ?_
  obtain ⟨n₀, hn₀⟩ := EMetric.cauchySeq_iff.1 hs r hr
  filter_upwards [eventually_ge_atTop n₀] with n hn
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun m => (hm n).sub (hm m)) _
    (h.mono fun x hx => ?_)).trans (liminf_le_of_frequently_le' (Eventually.frequently ?_))
  · simpa using tendsto_const_nhds.sub hx
  · filter_upwards [eventually_ge_atTop n₀] with m hm
    refine (h2 n m).trans ?_
    rw [← edist_eq_enorm_sub]
    exact (hn₀ n hn m hm).le

end RefinedNotions
