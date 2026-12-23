/-
Averaging over the translations and dilations of the half-space.
-/
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Codifferential
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Averaging over the affine group of the half-space

The maps `(z, t) ↦ (u + s z, s t)` commute with the triangular frame, so averaging a field of
triples over them preserves closedness and commutes with the codifferential.  The codifferential
of the average is the pairing of the field with the differential of an explicit test map, so it is
small when the field nearly minimises energy.

## Main definitions

* `SpineCalculus.InfinitesimalRigidity.averagedField`: the average.
* `SpineCalculus.InfinitesimalRigidity.averageTest`: the test map at a point and a vector.
-/

noncomputable section

open MeasureTheory Set Filter Topology Function

namespace SpineCalculus.InfinitesimalRigidity

/-- The map `(z, t) ↦ (u + s z, s t)` of the pair `b = (u, s)`. -/
def affineMove (b y : ℂ × ℝ) : ℂ × ℝ :=
  (b.1 + b.2 • y.1, b.2 * y.2)

/-- A move of positive dilation keeps the half-space. -/
theorem affineMove_pos {b y : ℂ × ℝ} (hb : 0 < b.2) (hy : 0 < y.2) : 0 < (affineMove b y).2 :=
  mul_pos hb hy

/-- The moves are continuous. -/
theorem continuous_affineMove : Continuous fun u : (ℂ × ℝ) × (ℂ × ℝ) => affineMove u.1 u.2 := by
  unfold affineMove; fun_prop

/-- A move has the dilation as its differential. -/
theorem hasFDerivAt_affineMove (b y : ℂ × ℝ) :
    HasFDerivAt (affineMove b) (b.2 • ContinuousLinearMap.id ℝ (ℂ × ℝ)) y := by
  have : affineMove b = fun y => (b.1, (0 : ℝ)) + b.2 • y := by
    funext y; simp [affineMove, Prod.ext_iff]
  rw [this]
  exact ((hasFDerivAt_id y).const_smul b.2).const_add _

/-- A weight on the pairs of a translation and a dilation: non-negative, of class two, of integral
one and supported in a compact set of positive dilations. -/
structure IsWeight (ρ : ℂ × ℝ → ℝ) : Prop where
  /-- The weight is of class two. -/
  contDiff : ContDiff ℝ 2 ρ
  /-- The weight has compact support. -/
  hasCompactSupport : HasCompactSupport ρ
  /-- The dilations of the support are positive. -/
  tsupport_subset : tsupport ρ ⊆ {b | 0 < b.2}
  /-- The weight is non-negative. -/
  nonneg : ∀ b, 0 ≤ ρ b
  /-- The weight has integral one. -/
  integral_eq_one : ∫ b, ρ b = 1

variable {ρ : ℂ × ℝ → ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The image of a support and a compact set under the affine moves is compact. -/
theorem IsWeight.isCompact_moves (hρ : IsWeight ρ) {K : Set (ℂ × ℝ)} (hK : IsCompact K) :
    IsCompact ((fun u : (ℂ × ℝ) × (ℂ × ℝ) => affineMove u.1 u.2) '' (tsupport ρ ×ˢ K)) :=
  ((hρ.hasCompactSupport : IsCompact (tsupport ρ)).prod hK).image continuous_affineMove

/-- The weighted composite with the moves is continuous and compactly supported. -/
theorem IsWeight.integrable_smul_comp (hρ : IsWeight ρ) {g : ℂ × ℝ → E}
    (hg : ContinuousOn g {y | 0 < y.2}) {y : ℂ × ℝ} (hy : 0 < y.2) :
    Integrable fun b => ρ b • g (affineMove b y) := by
  have hc : ContinuousOn (fun b => ρ b • g (affineMove b y)) (tsupport ρ) :=
    hρ.contDiff.continuous.continuousOn.smul (hg.comp
      (by unfold affineMove; fun_prop) fun b hb => affineMove_pos (hρ.tsupport_subset hb) hy)
  refine ((hc.integrableOn_compact hρ.hasCompactSupport).integrable_of_forall_notMem_eq_zero ?_)
  intro b hb
  simp [image_eq_zero_of_notMem_tsupport hb]

/-- Averages differentiate under the integral sign. -/
theorem IsWeight.hasFDerivAt_average (hρ : IsWeight ρ) {g : ℂ × ℝ → E}
    (hg : ContDiffOn ℝ 1 g {y | 0 < y.2}) {y : ℂ × ℝ} (hy : 0 < y.2) :
    HasFDerivAt (fun y' => ∫ b, ρ b • g (affineMove b y'))
      (∫ b, ρ b • (b.2 • fderiv ℝ g (affineMove b y))) y := by
  have hU : IsOpen {y : ℂ × ℝ | 0 < y.2} := isOpen_lt continuous_const continuous_snd
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hy)
  set K := Metric.closedBall y r with hK
  have hS := hρ.isCompact_moves (isCompact_closedBall y r)
  have hSU : (fun u : (ℂ × ℝ) × (ℂ × ℝ) => affineMove u.1 u.2) '' (tsupport ρ ×ˢ K) ⊆
      {y | 0 < y.2} := by
    rintro _ ⟨u, hu, rfl⟩
    exact affineMove_pos (hρ.tsupport_subset hu.1) (hrU hu.2)
  have hg' := hg.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (hg'.mono hSU)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := K)
    (F' := fun y' b => ρ b • (b.2 • fderiv ℝ g (affineMove b y')))
    (bound := fun b => |ρ b| * |b.2| * C) (Metric.closedBall_mem_nhds y hr) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hU.mem_nhds hy] with y' hy'
    exact (hρ.integrable_smul_comp hg.continuousOn hy').aestronglyMeasurable
  · exact hρ.integrable_smul_comp hg.continuousOn hy
  · have hc : ContinuousOn (fun b => ρ b • (b.2 • fderiv ℝ g (affineMove b y))) (tsupport ρ) :=
      hρ.contDiff.continuous.continuousOn.smul (continuous_snd.continuousOn.smul (hg'.comp
        (by unfold affineMove; fun_prop) fun b hb => affineMove_pos (hρ.tsupport_subset hb) hy))
    exact ((hc.integrableOn_compact hρ.hasCompactSupport).integrable_of_forall_notMem_eq_zero
      fun b hb => by simp [image_eq_zero_of_notMem_tsupport hb]).aestronglyMeasurable
  · refine Eventually.of_forall fun b y' hy' => ?_
    by_cases hb : b ∈ tsupport ρ
    · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hC _ ⟨(b, y'), ⟨hb, hy'⟩, rfl⟩) (abs_nonneg _)) (abs_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hb]
  · exact ((hρ.contDiff.continuous.abs.mul continuous_snd.abs).mul continuous_const
      ).integrable_of_hasCompactSupport (HasCompactSupport.intro hρ.hasCompactSupport fun b hb => by
        simp [image_eq_zero_of_notMem_tsupport hb])
  · refine Eventually.of_forall fun b y' hy' => ?_
    by_cases hb : b ∈ tsupport ρ
    · have hd : HasFDerivAt g (fderiv ℝ g (affineMove b y')) (affineMove b y') :=
        ((hg.contDiffAt (hU.mem_nhds (affineMove_pos (hρ.tsupport_subset hb) (hrU hy')))
          ).differentiableAt one_ne_zero).hasFDerivAt
      have := (hd.comp y' (hasFDerivAt_affineMove b y')).const_smul (ρ b)
      simpa [ContinuousLinearMap.comp_smul, Function.comp_def, Pi.smul_def] using this
    · simp [image_eq_zero_of_notMem_tsupport hb, hasFDerivAt_const]

/-- The average of a field over the affine moves. -/
def averagedField (ρ : ℂ × ℝ → ℝ) (a : ℂ × ℝ → Fin 3 → Fin 3 → ℂ) (y : ℂ × ℝ) :
    Fin 3 → Fin 3 → ℂ :=
  ∫ b, ρ b • a (affineMove b y)

/-- The jet of a field: the field and its scaled derivatives. -/
def fieldJet (a : ℂ × ℝ → Fin 3 → Fin 3 → ℂ) (y : ℂ × ℝ) :
    (Fin 3 → Fin 3 → ℂ) × (Fin 3 → Fin 3 → Fin 3 → ℂ) :=
  (a y, scaledDeriv a y)

variable {a : ℂ × ℝ → Fin 3 → Fin 3 → ℂ}

/-- The scaled derivative is the derivative applied to the scaled basis. -/
theorem scaledDeriv_eq {y : ℂ × ℝ} (ha : DifferentiableAt ℝ a y) (i j : Fin 3) :
    scaledDeriv a y i j = fderiv ℝ a y (y.2 • tangentBasis i) j := by
  have := DFunLike.congr_fun (hasFDerivAt_pi'.1 ha.hasFDerivAt j).fderiv (tangentBasis i)
  rw [scaledDeriv, this, map_smul]
  rfl

/-- The jet of a field of class one is continuous. -/
theorem continuousOn_fieldJet (ha : ContDiffOn ℝ 1 a {y | 0 < y.2}) :
    ContinuousOn (fieldJet a) {y | 0 < y.2} := by
  have hU : IsOpen {y : ℂ × ℝ | 0 < y.2} := isOpen_lt continuous_const continuous_snd
  refine ha.continuousOn.prodMk (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_)
  have hd := continuousOn_pi.1 ((ha.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
    (show ContinuousOn (fun y : ℂ × ℝ => y.2 • tangentBasis i) {y | 0 < y.2} by fun_prop)) j
  exact hd.congr fun y hy => scaledDeriv_eq
    ((ha.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero) i j

/-- The average of a field of class one is differentiable. -/
theorem differentiableAt_averagedField (hρ : IsWeight ρ) (ha : ContDiffOn ℝ 1 a {y | 0 < y.2})
    {y : ℂ × ℝ} (hy : 0 < y.2) : DifferentiableAt ℝ (averagedField ρ a) y :=
  (hρ.hasFDerivAt_average ha hy).differentiableAt

/-- Averaging commutes with taking jets. -/
theorem fieldJet_averagedField (hρ : IsWeight ρ) (ha : ContDiffOn ℝ 1 a {y | 0 < y.2})
    {y : ℂ × ℝ} (hy : 0 < y.2) :
    fieldJet (averagedField ρ a) y = ∫ b, ρ b • fieldJet a (affineMove b y) := by
  have hU : IsOpen {y : ℂ × ℝ | 0 < y.2} := isOpen_lt continuous_const continuous_snd
  have hj := hρ.integrable_smul_comp (continuousOn_fieldJet ha) hy
  refine Prod.ext ?_ ?_
  · have := (ContinuousLinearMap.fst ℝ (Fin 3 → Fin 3 → ℂ)
      (Fin 3 → Fin 3 → Fin 3 → ℂ)).integral_comp_comm hj
    simpa [fieldJet, averagedField] using this
  · funext i j
    have hsnd := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → Fin 3 → ℂ) i)).comp
        (ContinuousLinearMap.snd ℝ (Fin 3 → Fin 3 → ℂ)
          (Fin 3 → Fin 3 → Fin 3 → ℂ))).integral_comp_comm hj
    have hd := hρ.hasFDerivAt_average ha hy
    have hint : Integrable fun b => ρ b • (b.2 • fderiv ℝ a (affineMove b y)) := by
      have hc := continuous_snd.continuousOn.smul ((ha.continuousOn_fderiv_of_isOpen hU
        le_rfl).comp (show Continuous fun b : ℂ × ℝ => affineMove b y by
          unfold affineMove; fun_prop).continuousOn
          (s := tsupport ρ) fun b hb => affineMove_pos (hρ.tsupport_subset hb) hy)
      exact ((hρ.contDiff.continuous.continuousOn.smul hc).integrableOn_compact
        hρ.hasCompactSupport).integrable_of_forall_notMem_eq_zero fun b hb => by
          simp [image_eq_zero_of_notMem_tsupport hb]
    have hl : scaledDeriv (averagedField ρ a) y i j =
        ∫ b, ρ b • scaledDeriv a (affineMove b y) i j := by
      rw [scaledDeriv_eq (differentiableAt_averagedField hρ ha hy)]
      show (fderiv ℝ (fun y' => ∫ b, ρ b • a (affineMove b y')) y) (y.2 • tangentBasis i) j = _
      rw [hd.fderiv]
      have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → ℂ) j).comp
        (ContinuousLinearMap.apply ℝ (Fin 3 → Fin 3 → ℂ) (y.2 • tangentBasis i))
          ).integral_comp_comm hint
      refine h1.symm.trans (integral_congr_ae (Eventually.of_forall fun b => ?_))
      by_cases hb : b ∈ tsupport ρ
      · show (ρ b • (b.2 • fderiv ℝ a (affineMove b y))) (y.2 • tangentBasis i) j =
          ρ b • scaledDeriv a (affineMove b y) i j
        rw [scaledDeriv_eq ((ha.contDiffAt (hU.mem_nhds (affineMove_pos (hρ.tsupport_subset hb)
          hy))).differentiableAt one_ne_zero)]
        simp [affineMove, map_smul, smul_smul, mul_comm, mul_left_comm]
      · simp [image_eq_zero_of_notMem_tsupport hb]
    exact hl.trans hsnd

/-- The equations of a closed jet as a linear map. -/
def closedDefectL : (Fin 3 → Fin 3 → ℂ) × (Fin 3 → Fin 3 → Fin 3 → ℂ) →L[ℝ]
    (Fin 3 → ℂ) × (Fin 3 → ℂ) × (Fin 3 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u =>
        (u.2 1 0 + bracket (frameGen 1) (u.1 0) - (u.2 0 1 + bracket (frameGen 0) (u.1 1)),
         u.2 0 2 + bracket (frameGen 0) (u.1 2) -
           (u.2 2 0 + bracket (frameGen 2) (u.1 0) - u.1 0),
         u.2 1 2 + bracket (frameGen 1) (u.1 2) -
           (u.2 2 1 + bracket (frameGen 2) (u.1 1) - u.1 1))
      map_add' := fun u v => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext l <;> fin_cases l <;>
          simp [bracket, frameGen] <;> ring
      map_smul' := fun c u => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext l <;> fin_cases l <;>
          simp [bracket, frameGen, Complex.real_smul, Matrix.vecHead, Matrix.vecTail] <;> ring }

/-- The codifferential as a linear map of jets. -/
def codiffL : (Fin 3 → Fin 3 → ℂ) × (Fin 3 → Fin 3 → Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => codiff u.1 u.2
      map_add' := fun u v => by
        ext l; fin_cases l <;>
          simp [codiff, Fin.sum_univ_three, bracket, frameGenStar, Matrix.vecHead, Matrix.vecTail,
            two_smul] <;> ring
      map_smul' := fun c u => by
        ext l; fin_cases l <;>
          simp [codiff, Fin.sum_univ_three, bracket, frameGenStar, Complex.real_smul,
            Matrix.vecHead, Matrix.vecTail, two_smul] <;> ring }

/-- The linear map of the equations vanishes exactly on the closed jets. -/
theorem closedDefectL_eq_zero {a : Fin 3 → Fin 3 → ℂ} {D : Fin 3 → Fin 3 → Fin 3 → ℂ} :
    closedDefectL (a, D) = 0 ↔ IsClosedJet a D := by
  show (_, _, _) = ((0 : Fin 3 → ℂ), (0 : Fin 3 → ℂ), (0 : Fin 3 → ℂ)) ↔ _
  simp [IsClosedJet, sub_eq_zero]

/-- The average of a closed field is closed. -/
theorem isClosedJet_averagedField (hρ : IsWeight ρ) (ha : ContDiffOn ℝ 1 a {y | 0 < y.2})
    (hcl : ∀ y : ℂ × ℝ, 0 < y.2 → IsClosedJet (a y) (scaledDeriv a y)) {y : ℂ × ℝ}
    (hy : 0 < y.2) : IsClosedJet (averagedField ρ a y) (scaledDeriv (averagedField ρ a) y) := by
  rw [← closedDefectL_eq_zero]
  show closedDefectL (fieldJet (averagedField ρ a) y) = 0
  rw [fieldJet_averagedField hρ ha hy,
    ← closedDefectL.integral_comp_comm (hρ.integrable_smul_comp (continuousOn_fieldJet ha) hy)]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun b => ?_)
  by_cases hb : b ∈ tsupport ρ
  · show closedDefectL (ρ b • fieldJet a (affineMove b y)) = 0
    rw [map_smul, fieldJet,
      closedDefectL_eq_zero.2 (hcl _ (affineMove_pos (hρ.tsupport_subset hb) hy)), smul_zero]
  · simp [image_eq_zero_of_notMem_tsupport hb]

/-- Substituting an affine move in an integral over the moves. -/
theorem integral_comp_affineMove {h : ℂ × ℝ → E} (hh : Continuous h) (hc : HasCompactSupport h)
    {y : ℂ × ℝ} (hy : 0 < y.2) :
    ∫ b : ℂ × ℝ, h (b.1 + b.2 • y.1, b.2 * y.2) = y.2⁻¹ • ∫ x, h x := by
  have hk : Continuous fun b : ℂ × ℝ => h (b.1 + b.2 • y.1, b.2 * y.2) := hh.comp (by fun_prop)
  have hkc : HasCompactSupport fun b : ℂ × ℝ => h (b.1 + b.2 • y.1, b.2 * y.2) := by
    refine HasCompactSupport.intro ((hc : IsCompact (tsupport h)).image
      (show Continuous fun x : ℂ × ℝ => (x.1 - (x.2 / y.2) • y.1, x.2 / y.2) by fun_prop))
      fun b hb => image_eq_zero_of_notMem_tsupport fun hm => hb ⟨_, hm, ?_⟩
    simp [mul_div_cancel_right₀ _ hy.ne']
  have : Measure.IsAddHaarMeasure (volume : Measure ℂ) := inferInstance
  rw [show (volume : Measure (ℂ × ℝ)) = (volume : Measure ℂ).prod (volume : Measure ℝ) from rfl,
    integral_prod_symm _ (hk.integrable_of_hasCompactSupport hkc),
    integral_prod_symm _ (hh.integrable_of_hasCompactSupport hc)]
  have hinner : ∀ s : ℝ, ∫ u : ℂ, h (u + s • y.1, s * y.2) = ∫ u : ℂ, h (u, s * y.2) :=
    fun s => integral_add_right_eq_self (fun u : ℂ => h (u, s * y.2)) (s • y.1)
  simp only [hinner]
  rw [Measure.integral_comp_mul_right (fun s : ℝ => ∫ u : ℂ, h (u, s)) y.2,
    abs_of_pos (inv_pos.2 hy)]

/-- The inverse of the move of a fixed point, as a function of the image. -/
def affineMoveInv (y x : ℂ × ℝ) : ℂ × ℝ :=
  (x.1 - (x.2 / y.2) • y.1, x.2 / y.2)

/-- The inverse undoes a move. -/
theorem affineMoveInv_affineMove {y : ℂ × ℝ} (hy : 0 < y.2) (b : ℂ × ℝ) :
    affineMoveInv y (affineMove b y) = b := by
  simp [affineMove, affineMoveInv, hy.ne']

/-- A move undoes the inverse. -/
theorem affineMove_affineMoveInv {y : ℂ × ℝ} (hy : 0 < y.2) (x : ℂ × ℝ) :
    affineMove (affineMoveInv y x) y = x := by
  simp [affineMove, affineMoveInv, hy.ne']

/-- The test map of the point `y` and the vector `w`. -/
def averageTest (ρ : ℂ × ℝ → ℝ) (y : ℂ × ℝ) (w : Fin 3 → ℂ) (x : ℂ × ℝ) : Fin 3 → ℂ :=
  (y.2⁻¹ * x.2 ^ 3 * ρ (affineMoveInv y x)) • frameAdInv x w

/-- The compact set outside which the test map vanishes. -/
def averageTestSupport (ρ : ℂ × ℝ → ℝ) (y : ℂ × ℝ) : Set (ℂ × ℝ) :=
  (fun b => affineMove b y) '' tsupport ρ

/-- The test map vanishes off its support. -/
theorem averageTest_eq_zero {y : ℂ × ℝ} (hy : 0 < y.2) {w : Fin 3 → ℂ} {x : ℂ × ℝ}
    (hx : x ∉ averageTestSupport ρ y) : averageTest ρ y w x = 0 := by
  rw [averageTest,
    image_eq_zero_of_notMem_tsupport fun hm => hx ⟨_, hm, affineMove_affineMoveInv hy x⟩]
  simp

/-- The support of the test map lies in the half-space. -/
theorem averageTestSupport_subset (hρ : IsWeight ρ) {y : ℂ × ℝ} (hy : 0 < y.2) :
    averageTestSupport ρ y ⊆ {x | 0 < x.2} := by
  rintro _ ⟨b, hb, rfl⟩
  exact affineMove_pos (hρ.tsupport_subset hb) hy

/-- The support of the test map is compact. -/
theorem isCompact_averageTestSupport (hρ : IsWeight ρ) (y : ℂ × ℝ) :
    IsCompact (averageTestSupport ρ y) :=
  (hρ.hasCompactSupport : IsCompact (tsupport ρ)).image (by unfold affineMove; fun_prop)

/-- The test map is of class two. -/
theorem contDiff_averageTest (hρ : IsWeight ρ) {y : ℂ × ℝ} (hy : 0 < y.2) (w : Fin 3 → ℂ) :
    ContDiff ℝ 2 (averageTest ρ y w) := by
  refine (contDiff_of_eq_zero (isCompact_averageTestSupport hρ y)
    (averageTestSupport_subset hρ hy) ?_ fun x hx => averageTest_eq_zero hy hx).1
  have hi : ContDiff ℝ 2 (affineMoveInv y) := by unfold affineMoveInv; fun_prop
  have ht : ContDiffOn ℝ 2 (fun x : ℂ × ℝ => (x.2 : ℂ)) {x | 0 < x.2} :=
    (Complex.ofRealCLM.contDiff.comp contDiff_snd).contDiffOn
  have hne : ∀ x ∈ {x : ℂ × ℝ | 0 < x.2}, (x.2 : ℂ) ≠ 0 := fun x hx =>
    Complex.ofReal_ne_zero.2 (ne_of_gt (show (0 : ℝ) < x.2 from hx))
  have hz : ContDiffOn ℝ 2 (fun x : ℂ × ℝ => x.1) {x | 0 < x.2} := contDiff_fst.contDiffOn
  have hinv : ContDiffOn ℝ 2 (fun x => frameAdInv x w) {x | 0 < x.2} := by
    refine contDiffOn_pi.2 fun l => ?_
    fin_cases l
    · exact ((ht.mul contDiffOn_const).sub ((contDiffOn_const.mul hz).mul contDiffOn_const)).sub
        (((hz.pow 2).mul contDiffOn_const).mul (ht.inv hne))
    · exact contDiffOn_const.add ((hz.mul contDiffOn_const).mul (ht.inv hne))
    · exact contDiffOn_const.mul (ht.inv hne)
  exact ((contDiff_const.mul (contDiff_snd.pow 3)).mul
    (hρ.contDiff.comp hi)).contDiffOn.smul hinv

/-- The codifferential of the average is the pairing of the field with the differential of the
test map. -/
theorem frobInner_codiff_averagedField (hρ : IsWeight ρ) (ha : ContDiffOn ℝ 1 a {y | 0 < y.2})
    {y : ℂ × ℝ} (hy : 0 < y.2) (w : Fin 3 → ℂ) :
    frobInner (codiff (averagedField ρ a y) (scaledDeriv (averagedField ρ a) y)) w =
      ∫ x in {x : ℂ × ℝ | 0 < x.2},
        (∑ i, frobInner (a x i) (frameField (averageTest ρ y w) x i)) / x.2 ^ 3 := by
  have hU : IsOpen {y : ℂ × ℝ | 0 < y.2} := isOpen_lt continuous_const continuous_snd
  have hj := hρ.integrable_smul_comp (continuousOn_fieldJet ha) hy
  rw [← setIntegral_codiff_eq ha ((contDiff_averageTest hρ hy w).of_le one_le_two)
    (isCompact_averageTestSupport hρ y) (averageTestSupport_subset hρ hy)
    fun x hx => averageTest_eq_zero hy hx]
  let Λ : (Fin 3 → Fin 3 → ℂ) × (Fin 3 → Fin 3 → Fin 3 → ℂ) →L[ℝ] ℝ :=
    (LinearMap.toContinuousLinearMap (frobInnerL.flip w)).comp codiffL
  set h : ℂ × ℝ → ℝ := fun x => ρ (affineMoveInv y x) * Λ (fieldJet a x) with hh
  have hlhs : frobInner (codiff (averagedField ρ a y) (scaledDeriv (averagedField ρ a) y)) w =
      ∫ b : ℂ × ℝ, h (b.1 + b.2 • y.1, b.2 * y.2) := by
    show Λ (fieldJet (averagedField ρ a) y) = _
    rw [fieldJet_averagedField hρ ha hy, ← Λ.integral_comp_comm hj]
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    show Λ (ρ b • fieldJet a (affineMove b y)) = _
    show _ = h (affineMove b y)
    simp [h, affineMoveInv_affineMove hy]
  have hsupp : ∀ x ∉ averageTestSupport ρ y, h x = 0 := fun x hx => by
    rw [hh]
    simp only
    rw [image_eq_zero_of_notMem_tsupport fun hm => hx ⟨_, hm, affineMove_affineMoveInv hy x⟩,
      zero_mul]
  have hcont : ContDiff ℝ 0 h ∧ HasCompactSupport h :=
    contDiff_of_eq_zero (isCompact_averageTestSupport hρ y) (averageTestSupport_subset hρ hy)
      (contDiffOn_zero.2 (((hρ.contDiff.continuous.comp
        (by unfold affineMoveInv; fun_prop)).continuousOn).mul
          (Λ.continuous.comp_continuousOn (continuousOn_fieldJet ha)))) hsupp
  rw [hlhs, integral_comp_affineMove (contDiff_zero.1 hcont.1) hcont.2 hy, smul_eq_mul,
    ← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {x | 0 < x.2})
      fun x hx => by rw [hsupp x fun hm => hx (averageTestSupport_subset hρ hy hm), mul_zero]]
  refine setIntegral_congr_fun hU.measurableSet fun x hx => ?_
  have hx' : (0 : ℝ) < x.2 := hx
  simp only [averageTest, frameAd_smul, frameAd_frameAdInv hx'.ne', frobInner_smul_right, hh]
  show _ * (_ * frobInner (codiff (a x) (scaledDeriv a x)) w) = _
  field_simp

end SpineCalculus.InfinitesimalRigidity

end
