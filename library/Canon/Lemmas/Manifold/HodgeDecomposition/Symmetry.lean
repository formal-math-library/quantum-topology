/-
The Hodge–de Rham operator is a symmetric system of Dirac type.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.Operator
import Canon.Lemmas.Analysis.DiracSystem.Inhomogeneous
import Canon.Lemmas.Analysis.DiracSystem.Symmetric
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Symmetry of `d + δ`

With the Riemannian volume as density, the pairing of the derivative of one family of
coefficients with another differs from the pairing with the codifferential by the divergence of
the top coefficients of their products. So the sum `d + δ` is symmetric, and, its symbol being
Clifford multiplication by a frame, it is of Dirac type on every closed manifold.

## Main definitions

* `Manifold.pairingFlux`: the vector field whose divergence is the difference of the pairings.

## Main results

* `Manifold.density_mul_inner_readingExtDeriv_sub`: the pointwise identity.
* `Manifold.exists_gram_operatorSymbol`: the Gram matrix of the symbol.
* `Manifold.isDirac_totalOperator`: the operator is of Dirac type.
-/

open Module Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle RealInnerProductSpace

noncomputable section

namespace Manifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  (o : Manifold.Orientation (𝓡 n) M)

/-- The flux between two families of coefficients: the orientation of the coordinates times the
top coefficient of their product with a coordinate covector. -/
def pairingFlux (c : M) (i : Fin n) (u v : EuclideanSpace ℝ (Fin n) → FormCoeff.Coeff n)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  |(positiveFrameInChart g o c z).det|⁻¹ * (positiveFrameInChart g o c z).det *
    FormCoeff.wedgeTop
      (FormCoeff.parity (FormCoeff.pull (positiveFrameInChart g o c z).inverse (u z)))
      (FormCoeff.wedge i
        (FormCoeff.pull (positiveFrameInChart g o c z).inverse (FormCoeff.star (v z))))

variable {g o}

/-- The density in a chart. -/
theorem chartDensity_formCharts (c : M) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ (extChartAt (𝓡 n) c).target) :
    (formCharts g o).chartDensity c z = |(positiveFrameInChart g o c z).det|⁻¹ := by
  refine (chartJac_mul_volumeDensity ((extChartAt (𝓡 n) c).map_target hz)).trans ?_
  rw [(extChartAt (𝓡 n) c).right_inv hz]

/-- The flux is smooth where both families are. -/
theorem contDiffAt_pairingFlux {c : M} (i : Fin n)
    {u v : EuclideanSpace ℝ (Fin n) → FormCoeff.Coeff n} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ (extChartAt (𝓡 n) c).target) {k : ℕ∞} (hu : ContDiffAt ℝ k u z)
    (hv : ContDiffAt ℝ k v z) : ContDiffAt ℝ k (pairingFlux g o c i u v) z := by
  obtain ⟨hdet, hne⟩ := contDiffOn_det_positiveFrameInChart (g := g) (o := o) c
  have hd := (hdet.contDiffAt ((isOpen_extChartAt_target c).mem_nhds hz)).of_le
    (show (k : WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top)
  have hP := ((contDiffOn_pull_inverse (g := g) (o := o) c).contDiffAt
    ((isOpen_extChartAt_target c).mem_nhds hz)).of_le
      (show (k : WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top)
  have habs : ContDiffAt ℝ k (fun y => |(positiveFrameInChart g o c y).det|⁻¹) z := by
    simp only [← Real.norm_eq_abs]
    exact (hd.norm ℝ (hne z hz)).inv (norm_ne_zero_iff.2 (hne z hz))
  unfold pairingFlux
  simp only [FormCoeff.wedgeTop_eq_inner]
  exact (habs.mul hd).mul ((FormCoeff.parity.contDiff.contDiffAt.comp z (hP.clm_apply hu)).inner ℝ
    (FormCoeff.starInv.contDiff.contDiffAt.comp z ((FormCoeff.wedge i).contDiff.contDiffAt.comp z
      (hP.clm_apply (FormCoeff.star.contDiff.contDiffAt.comp z hv)))))

/-- **The derivative and the codifferential are adjoint up to a divergence.** -/
theorem density_mul_inner_readingExtDeriv_sub {c : M}
    {u v : EuclideanSpace ℝ (Fin n) → FormCoeff.Coeff n} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ (extChartAt (𝓡 n) c).target) (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) :
    |(positiveFrameInChart g o c z).det|⁻¹ *
        (⟪readingExtDeriv g o c u z, v z⟫ - ⟪u z, frameCodiff g o c v z⟫) =
      ∑ i, fderiv ℝ (pairingFlux g o c i u v) z (FormCoeff.stdBasis n i) := by
  set L := positiveFrameInChart g o c
  set P := fun y => FormCoeff.pull (L y).inverse with hPd
  set U := fun y => P y (u y) with hUd
  set W := fun y => P y (FormCoeff.star (v y)) with hWd
  obtain ⟨hdet, hne⟩ := contDiffOn_det_positiveFrameInChart (g := g) (o := o) c
  have hP : DifferentiableAt ℝ P z :=
    ((contDiffOn_pull_inverse c).differentiableOn (by simp)).differentiableAt
      ((isOpen_extChartAt_target c).mem_nhds hz)
  have hsv : DifferentiableAt ℝ (fun y => FormCoeff.star (v y)) z :=
    FormCoeff.star.differentiableAt.comp z hv
  have hU : DifferentiableAt ℝ U z := hP.clm_apply hu
  have hW : DifferentiableAt ℝ W z := hP.clm_apply hsv
  have hback : ∀ p, FormCoeff.pull (L z) (P z p) = p := fun p => by
    rw [hPd, FormCoeff.pull_pull, show ((L z).inverse).comp (L z) = ContinuousLinearMap.id ℝ _ from
      ContinuousLinearMap.ext fun w =>
        (isInvertible_positiveFrameInChart hz).inverse_apply_eq.2 rfl, FormCoeff.pull_id]
  set dU := fun i => fderiv ℝ U z (FormCoeff.stdBasis n i)
  set dW := fun i => fderiv ℝ W z (FormCoeff.stdBasis n i)
  have hflux : ∀ i, fderiv ℝ (pairingFlux g o c i u v) z (FormCoeff.stdBasis n i) =
      |(L z).det|⁻¹ * (L z).det * (FormCoeff.wedgeTop (FormCoeff.wedge i (dU i)) (W z) +
        FormCoeff.wedgeTop (FormCoeff.parity (U z)) (FormCoeff.wedge i (dW i))) := fun i => by
    have hsign : ∀ᶠ y in 𝓝 z, |(L y).det|⁻¹ * (L y).det = |(L z).det|⁻¹ * (L z).det := by
      have hc := (hdet.continuousOn.continuousAt ((isOpen_extChartAt_target c).mem_nhds hz)).mul
        (continuousAt_const (y := (L z).det))
      filter_upwards [hc.eventually (lt_mem_nhds (mul_self_pos.2 (hne z hz)))] with y hy
      rcases lt_or_gt_of_ne (hne z hz) with h | h
      · have hy' : (L y).det < 0 := neg_of_mul_pos_left hy h.le
        rw [abs_of_neg hy', abs_of_neg h, inv_neg, inv_neg, neg_mul, neg_mul,
          inv_mul_cancel₀ hy'.ne, inv_mul_cancel₀ h.ne]
      · have hy' : 0 < (L y).det := pos_of_mul_pos_left hy h.le
        rw [abs_of_pos hy', abs_of_pos h, inv_mul_cancel₀ hy'.ne', inv_mul_cancel₀ h.ne']
    have hev : pairingFlux g o c i u v =ᶠ[𝓝 z] fun y => (|(L z).det|⁻¹ * (L z).det) *
        ⟪FormCoeff.parity (U y), FormCoeff.starInv (FormCoeff.wedge i (W y))⟫ :=
      hsign.mono fun y hy => by
        show |(L y).det|⁻¹ * (L y).det * FormCoeff.wedgeTop _ _ = _
        rw [hy, FormCoeff.wedgeTop_eq_inner]
    have h1 := FormCoeff.parity.hasFDerivAt.comp z hU.hasFDerivAt
    have h2 := (FormCoeff.starInv.comp (FormCoeff.wedge i)).hasFDerivAt.comp z hW.hasFDerivAt
    have h3 := (h1.inner ℝ h2).const_mul (|(L z).det|⁻¹ * (L z).det)
    rw [hev.fderiv_eq]
    refine (DFunLike.congr_fun h3.fderiv _).trans ?_
    simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, Function.comp_apply]
    rw [← FormCoeff.wedgeTop_eq_inner, ← FormCoeff.wedgeTop_eq_inner,
      ← FormCoeff.wedgeTop_wedge_left i (fderiv ℝ U z _) (W z)]
    ring
  simp only [hflux]
  rw [← Finset.mul_sum, mul_assoc]
  congr 1
  have hDu : readingExtDeriv g o c u z = FormCoeff.pull (L z) (∑ i, FormCoeff.wedge i (dU i)) :=
    readingExtDeriv_eq hz hu
  have hDw : readingExtDeriv g o c (fun y => FormCoeff.star (v y)) z =
      FormCoeff.pull (L z) (∑ i, FormCoeff.wedge i (dW i)) := readingExtDeriv_eq hz hsv
  have e1 : ⟪readingExtDeriv g o c u z, v z⟫ =
      (L z).det * FormCoeff.wedgeTop (∑ i, FormCoeff.wedge i (dU i)) (W z) := by
    rw [← FormCoeff.wedgeTop_star, hDu, ← hback (FormCoeff.star (v z)), FormCoeff.wedgeTop_pull]
  have e2 : ⟪u z, frameCodiff g o c v z⟫ =
      -((L z).det * FormCoeff.wedgeTop (FormCoeff.parity (U z))
        (∑ i, FormCoeff.wedge i (dW i))) := by
    rw [frameCodiff, inner_neg_right, ← FormCoeff.inner_parity_left, ← FormCoeff.wedgeTop_eq_inner,
      hDw, show FormCoeff.parity (u z) = FormCoeff.pull (L z) (FormCoeff.parity (U z)) from by
        rw [FormCoeff.pull_parity, hUd, hback], FormCoeff.wedgeTop_pull]
  rw [e1, e2, sub_neg_eq_add, Finset.sum_add_distrib, mul_add]
  simp only [FormCoeff.wedgeTop_eq_inner, sum_inner, inner_sum, map_sum]

/-- The system in a chart is symmetric against functions with compact support there. -/
theorem integral_inner_operator_symm (c : M) {f w : EuclideanSpace ℝ (Fin n) → FormCoeff.Coeff n}
    (hf : ContDiffOn ℝ ∞ f (extChartAt (𝓡 n) c).target) (hw : ContDiff ℝ ∞ w)
    (hws : HasCompactSupport w) (hwU : tsupport w ⊆ (extChartAt (𝓡 n) c).target) :
    ∫ z, (formCharts g o).chartDensity c z * ⟪(∑ i, operatorSymbol g o c i z
        (fderiv ℝ f z (FormCoeff.stdBasis n i))) + operatorZero g o c z (f z), w z⟫ =
      ∫ z, (formCharts g o).chartDensity c z * ⟪f z, (∑ i, operatorSymbol g o c i z
        (fderiv ℝ w z (FormCoeff.stdBasis n i))) + operatorZero g o c z (w z)⟫ := by
  set U := (extChartAt (𝓡 n) c).target
  set K := tsupport w with hKd
  have hUo : IsOpen U := isOpen_extChartAt_target c
  have hK : IsCompact K := hws
  set h := fun i y => pairingFlux g o c i f w y - pairingFlux g o c i w f y with hh_def
  have hw0 : ∀ y ∉ K, w y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  have hh0 : ∀ i, ∀ y ∉ K, h i y = 0 := fun i y hy => by
    simp [hh_def, pairingFlux, hw0 y hy, FormCoeff.wedgeTop_eq_inner]
  have hev : ∀ (x : EuclideanSpace ℝ (Fin n)), x ∉ K →
      ∀ (F : EuclideanSpace ℝ (Fin n) → ℝ), (∀ y ∉ K, F y = 0) → F =ᶠ[𝓝 x] fun _ => 0 :=
    fun x hx F hF => (eventually_mem_set.2 (hK.isClosed.isOpen_compl.mem_nhds hx)).mono
      fun y hy => hF y hy
  have hh : ∀ i, ContDiff ℝ 1 (h i) := fun i => contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ U
    · have hfx : ContDiffAt ℝ ((1 : ℕ∞) : WithTop ℕ∞) f x :=
        (hf.contDiffAt (hUo.mem_nhds hx)).of_le (by simp)
      have hwx : ContDiffAt ℝ ((1 : ℕ∞) : WithTop ℕ∞) w x := hw.contDiffAt.of_le (by simp)
      exact (contDiffAt_pairingFlux i hx hfx hwx).sub (contDiffAt_pairingFlux i hx hwx hfx)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (hev x (fun hxK => hx (hwU hxK)) _ (hh0 i))
  have hint : ∀ F : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn F U → (∀ x ∉ K, F x = 0) →
      Integrable F := fun F hc h0 => by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro hK h0)
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ U
    · exact hc.continuousAt (hUo.mem_nhds hx)
    · exact (continuousAt_const (y := (0 : ℝ))).congr
        (hev x (fun hxK => hx (hwU hxK)) F h0).symm
  set A := fun (u : EuclideanSpace ℝ (Fin n) → FormCoeff.Coeff n) z =>
    (∑ i, operatorSymbol g o c i z (fderiv ℝ u z (FormCoeff.stdBasis n i))) +
      operatorZero g o c z (u z)
  have hA : ∀ u, ContDiffOn ℝ ∞ u U → ContinuousOn (A u) U := fun u hu =>
    (continuousOn_finsetSum _ fun i _ => (contDiffOn_operatorSymbol c i).continuousOn.clm_apply
      ((hu.continuousOn_fderiv_of_isOpen hUo (by simp)).clm_apply continuousOn_const)).add
        ((contDiffOn_operatorZero c).continuousOn.clm_apply hu.continuousOn)
  have hdw : ∀ x ∉ K, fderiv ℝ w x = 0 := fun x hx => fderiv_of_notMem_tsupport ℝ hx
  have hρ : ContinuousOn ((formCharts g o).chartDensity c) U :=
    ((formCharts g o).contDiffOn_density c).continuousOn
  have i1 : Integrable fun z => (formCharts g o).chartDensity c z * ⟪A f z, w z⟫ :=
    hint _ (hρ.mul ((hA f hf).inner hw.continuous.continuousOn)) fun x hx => by simp [hw0 x hx]
  have i2 : Integrable fun z => (formCharts g o).chartDensity c z * ⟪f z, A w z⟫ :=
    hint _ (hρ.mul (hf.continuousOn.inner (hA w hw.contDiffOn))) fun x hx => by
      simp [A, hw0 x hx, hdw x hx]
  have hpt : ∀ z, (formCharts g o).chartDensity c z * ⟪A f z, w z⟫ -
      (formCharts g o).chartDensity c z * ⟪f z, A w z⟫ =
        ∑ i, fderiv ℝ (h i) z (FormCoeff.stdBasis n i) := by
    intro z
    by_cases hz : z ∈ K
    · have hzU := hwU hz
      have hfd : DifferentiableAt ℝ f z :=
        (hf.differentiableOn (by simp)).differentiableAt (hUo.mem_nhds hzU)
      have hwd : DifferentiableAt ℝ w z := (hw.differentiable (by simp)).differentiableAt
      have hd : ∀ (u v : EuclideanSpace ℝ (Fin n) → FormCoeff.Coeff n) i,
          ContDiffAt ℝ ((1 : ℕ∞) : WithTop ℕ∞) u z → ContDiffAt ℝ ((1 : ℕ∞) : WithTop ℕ∞) v z →
            DifferentiableAt ℝ (pairingFlux g o c i u v) z := fun u v i hu hv =>
        (contDiffAt_pairingFlux i hzU hu hv).differentiableAt (by simp)
      have hfz : ContDiffAt ℝ ((1 : ℕ∞) : WithTop ℕ∞) f z :=
        (hf.contDiffAt (hUo.mem_nhds hzU)).of_le (by simp)
      have hwz : ContDiffAt ℝ ((1 : ℕ∞) : WithTop ℕ∞) w z := hw.contDiffAt.of_le (by simp)
      have hsum : ∑ i, fderiv ℝ (h i) z (FormCoeff.stdBasis n i) =
          ∑ i, fderiv ℝ (pairingFlux g o c i f w) z (FormCoeff.stdBasis n i) -
            ∑ i, fderiv ℝ (pairingFlux g o c i w f) z (FormCoeff.stdBasis n i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show h i = pairingFlux g o c i f w - pairingFlux g o c i w f from rfl,
          fderiv_sub (hd f w i hfz hwz) (hd w f i hwz hfz)]
        rfl
      rw [hsum, ← density_mul_inner_readingExtDeriv_sub hzU hfd hwd,
        ← density_mul_inner_readingExtDeriv_sub hzU hwd hfd, chartDensity_formCharts c hzU]
      simp only [A, operator_eq c hfd, operator_eq c hwd, inner_add_left, inner_add_right,
        real_inner_comm (readingExtDeriv g o c w z), real_inner_comm (frameCodiff g o c f z)]
      ring
    · have hz0 : ∀ i, fderiv ℝ (h i) z = 0 := fun i => by
        rw [(hev z hz _ (hh0 i)).fderiv_eq, fderiv_const_apply]
      simp [A, hw0 z hz, hdw z hz, hz0]
  rw [← sub_eq_zero]
  refine (integral_sub i1 i2).symm.trans ?_
  simp only [hpt]
  rw [integral_finsetSum _ fun i _ => ?_]
  · exact Finset.sum_eq_zero fun i _ =>
      DiracSystem.integral_fderiv_apply_eq_zero (hh i) (HasCompactSupport.intro hK (hh0 i))
        (FormCoeff.stdBasis n i)
  · exact (((hh i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport
        ((HasCompactSupport.intro hK (hh0 i)).fderiv_apply ℝ (FormCoeff.stdBasis n i))

/-- **The symbol is of Dirac type**: its Gram matrix is positive. -/
theorem exists_gram_operatorSymbol (c : M) :
    ∃ G : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ i j, ContDiffOn ℝ ∞ (G i j) (extChartAt (𝓡 n) c).target) ∧
      (∀ i j, ∀ z ∈ (extChartAt (𝓡 n) c).target, ∀ p q,
        ⟪operatorSymbol g o c i z p, operatorSymbol g o c j z q⟫ +
          ⟪operatorSymbol g o c j z p, operatorSymbol g o c i z q⟫ = 2 * G i j z * ⟪p, q⟫) ∧
      ∀ z ∈ (extChartAt (𝓡 n) c).target, ∀ p : Fin n → FormCoeff.Coeff n, p ≠ 0 →
        0 < ∑ i, ∑ j, G i j z * ⟪p i, p j⟫ := by
  set q := fun k (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) =>
    positiveFrameInChart g o c z (FormCoeff.stdBasis n k) i
  refine ⟨fun i j z => ∑ k, q k z i * q k z j, fun i j => ContDiffOn.sum fun k _ => ?_, ?_, ?_⟩
  · have h := contDiffOn_euclidean.1 ((contDiffOn_positiveFrameInChart (g := g) (o := o)
      c).clm_apply (contDiffOn_const (c := FormCoeff.stdBasis n k)))
    exact (h i).mul (h j)
  · intro i j z _ p r
    simp only [operatorSymbol, sum_apply, smul_apply, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single k (fun l _ hl => ?_) (by simp)]
    · have h := FormCoeff.inner_clifford_add_inner k k p r
      rw [if_pos rfl] at h
      linear_combination (positiveFrameInChart g o c z (FormCoeff.stdBasis n k) i *
        positiveFrameInChart g o c z (FormCoeff.stdBasis n k) j) * h
    · have h := FormCoeff.inner_clifford_add_inner k l p r
      rw [if_neg (Ne.symm hl)] at h
      linear_combination (positiveFrameInChart g o c z (FormCoeff.stdBasis n l) i *
        positiveFrameInChart g o c z (FormCoeff.stdBasis n k) j) * h
  · intro z hz p hp
    have hsum : ∑ i, ∑ j, (∑ k, q k z i * q k z j) * ⟪p i, p j⟫ =
        ∑ k, ‖∑ i, q k z i • p i‖ ^ 2 := by
      simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]; arg 2; intro i; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by rw [mul_assoc, real_inner_comm]
    rw [hsum]
    refine (Finset.sum_nonneg fun k _ => sq_nonneg _).lt_of_ne fun h0 => hp ?_
    have hk : ∀ k, ∑ i, q k z i • p i = 0 := fun k => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).1 h0.symm k
        (Finset.mem_univ k)
      simpa using this
    funext i
    refine PiLp.ext fun S => ?_
    obtain ⟨e, he⟩ := isInvertible_positiveFrameInChart (g := g) (o := o) hz
    set a : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j => p j S
    have hperp : ∀ k, ⟪a, positiveFrameInChart g o c z (FormCoeff.stdBasis n k)⟫ = 0 :=
      fun k => by
        have h := congrArg (fun u : FormCoeff.Coeff n => u S) (hk k)
        simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.zero_apply] at h
        rw [PiLp.inner_apply]
        simpa [a, q, Real.inner_apply, mul_comm] using h
    have hzero : a = 0 := by
      refine inner_self_eq_zero.1 (?_ : ⟪a, a⟫ = 0)
      obtain ⟨w, hw⟩ := e.surjective a
      calc ⟪a, a⟫ = ⟪a, positiveFrameInChart g o c z w⟫ := by
            rw [← he]
            exact congrArg _ hw.symm
        _ = 0 := by
          rw [← (FormCoeff.stdBasis n).sum_repr w, map_sum, inner_sum]
          exact Finset.sum_eq_zero fun k _ => by
            rw [map_smul, real_inner_smul_right, hperp, mul_zero]
    exact congrArg (fun u : EuclideanSpace ℝ (Fin n) => u i) hzero

variable [T2Space M] [CompactSpace M]

variable (g o) in
/-- **The operator `d + δ` on a closed manifold is of Dirac type.** -/
theorem isDirac_totalOperator :
    letI := (formCharts g o).normedAddCommGroup volume
    letI := (formCharts g o).innerProductSpace volume
    ((formCharts g o).readings volume).IsDirac (FormCoeff.stdBasis n) (totalOperator g o)
      (fun c => operatorSymbol g o (c : M)) (fun c => operatorZero g o (c : M)) := by
  let _ := (formCharts g o).normedAddCommGroup volume
  let _ := (formCharts g o).innerProductSpace volume
  refine
    { isSymmetric := fun p q => (formCharts g o).sectionInner_apply_eq volume _
        (totalOperator g o) (fun c s z hz => reading_totalOperator c s hz)
        (fun c f w hf hw hs hU => integral_inner_operator_symm c hf hw hs hU) p q
      contDiffOn_symbol := fun c i => contDiffOn_operatorSymbol (c : M) i
      contDiffOn_zeroOrder := fun c => contDiffOn_operatorZero (c : M)
      read_apply := fun c s z hz => reading_totalOperator (c : M) s hz
      exists_gram := fun c => exists_gram_operatorSymbol (c : M) }

end Manifold

end
