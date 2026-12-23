/-
The scalar curvature on a neck.
-/
import Canon.Lemmas.Riemannian.Coordinate.JetStability
import Canon.Lemmas.Riemannian.Coordinate.Transform
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Cylinder
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Pullback
import Canon.Lemmas.Riemannian.Global.ChartFormula
import Canon.Lemmas.Riemannian.Global.Scaling
import Canon.Lemmas.Riemannian.Surgery.Metric.CurvatureStability
import Canon.Lemmas.Riemannian.Surgery.Necks.Basic

/-!
# The scalar curvature on a neck

The cylinder has scalar curvature `1`, so on a neck of scale `Q` and small quality the scalar
curvature is close to `Q`, at every point of the neck and not only on its middle sphere: a
dilation carries each sphere of the shell to the middle one and keeps the invariant norms.

* `Riemannian.Surgery.jetScal`: the scalar curvature from the jet of order two.
* `Riemannian.Surgery.exists_forall_scal_mem`: an open condition on the scalar curvature is stable
  under `C²` small changes of the metric on a compact set.
* `Riemannian.Surgery.scal_cylinder`: the cylinder has `R = 1`.
* `Riemannian.Surgery.scal_pullback_eq`: the scalar curvature of the pullback to a neck.
* `Riemannian.Surgery.exists_scal_near_neck`: `R` is within the factor `1 ± η` of `Q` on a neck.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Bundle Set Filter Metric
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian.Surgery

open Coord (Space vec gram ginv)

variable {n : ℕ}

/-- The matrix of the value of a jet. -/
def jetGram (J : MetricJet2 (Space n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => J.1 (vec i) (vec j)

/-- The lowered curvature tensor from a jet. -/
def jetLowered (J : MetricJet2 (Space n)) (u v w x : Space n) : ℝ :=
  (J.2.2 u v w x + J.2.2 u w v x - J.2.2 u x v w) / 2 - J.2.1 u (jetChristoffel J v w) x
    - ((J.2.2 v u w x + J.2.2 v w u x - J.2.2 v x u w) / 2 - J.2.1 v (jetChristoffel J u w) x)
    + jetChristoffelLower J u (jetChristoffel J v w) x
    - jetChristoffelLower J v (jetChristoffel J u w) x

/-- The scalar curvature from a jet. -/
def jetScal (J : MetricJet2 (Space n)) : ℝ :=
  ∑ i, ∑ j, ∑ a, ∑ l,
    (jetGram J)⁻¹ i j * (jetGram J)⁻¹ a l * jetLowered J (vec a) (vec i) (vec j) (vec l)

/-- A coordinate of a vector from its products with the basis. -/
theorem apply_eq_sum_ginv {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)}
    {y : Space n} (hg : IsMetricOn g U) (hy : y ∈ U) (v : Space n) (a : Fin n) :
    v a = ∑ l, ginv g a l y * g y v (vec l) := by
  have h1 : (gram g y)⁻¹ * gram g y = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (Coord.det_gram_pos hg hy).ne')
  have h2 : ∀ k, ∑ l, ginv g a l y * g y (vec k) (vec l) = if a = k then 1 else 0 := fun k => by
    rw [← Matrix.one_apply, ← h1, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ => by rw [hg.symm y]; rfl
  calc v a = ∑ k, v k * (if a = k then (1 : ℝ) else 0) := by simp
    _ = ∑ k, v k * ∑ l, ginv g a l y * g y (vec k) (vec l) := by simp only [h2]
    _ = ∑ l, ginv g a l y * ∑ k, v k * g y (vec k) (vec l) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := Finset.sum_congr rfl fun l _ => by rw [← Coord.bilin_eq_sum]

/-- The scalar curvature of a metric is that of its jet. -/
theorem scal_eq_jetScal {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)}
    {y : Space n} (hg : IsMetricOn g U) (hy : y ∈ U) :
    Coord.scal g y = jetScal (metricJet2 g y) := by
  simp only [Coord.scal, Coord.ric, Coord.riem, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => ?_
  rw [apply_eq_sum_ginv hg hy (curvature g y (vec a) (vec i) (vec j)) a, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hg.apply_curvature_eq hy, ← mul_assoc]
  rfl

/-- The scalar curvature is continuous in the jet where the value is invertible. -/
theorem continuousAt_jetScal {J : MetricJet2 (Space n)} (hJ : J.1.IsInvertible)
    (hdet : (jetGram J).det ≠ 0) : ContinuousAt jetScal J := by
  have h1 : Continuous fun J : MetricJet2 (Space n) => J.2.1 :=
    continuous_fst.comp continuous_snd
  have hA : ∀ a b, Continuous fun J : MetricJet2 (Space n) => jetGram J a b := fun a b =>
    (continuous_fst.clm_apply continuous_const).clm_apply continuous_const
  have hM : Continuous fun J : MetricJet2 (Space n) => jetGram J :=
    continuous_matrix hA
  have hI : ∀ a b, ContinuousAt (fun J : MetricJet2 (Space n) => (jetGram J)⁻¹ a b) J :=
    fun a b =>
    ContinuousAt.comp (f := fun J : MetricJet2 (Space n) => (jetGram J)⁻¹)
      (g := fun A : Matrix (Fin n) (Fin n) ℝ => A a b)
      ((continuous_apply b).comp (continuous_apply a)).continuousAt
      ((continuousAt_matrix_inv (jetGram J) (by
        rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)).comp hM.continuousAt)
  have hlow : ∀ (a : Space n) {b : MetricJet2 (Space n) → Space n}, ContinuousAt b J →
      ContinuousAt (fun J => jetChristoffelLower J a (b J)) J := fun a b hb => by
    simp only [jetChristoffelLower]
    refine (((h1.continuousAt.clm_apply continuousAt_const).clm_apply hb).add
      ((h1.continuousAt.clm_apply hb).clm_apply continuousAt_const)).sub ?_
      |>.const_smul (1 / 2 : ℝ)
    exact continuousAt_clm_apply.2 fun x => by
      simp only [ContinuousLinearMap.flip_apply]
      exact ((h1.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const).clm_apply hb
  have hΓ : ∀ a b, ContinuousAt (fun J : MetricJet2 (Space n) => jetChristoffel J a b) J :=
    fun a b => (ContinuousAt.comp (f := fun J : MetricJet2 (Space n) => J.1)
      (hJ.contDiffAt_map_inverse (n := 0)).continuousAt continuousAt_fst).clm_apply
      (hlow a continuousAt_const)
  have hdd : ∀ a b c d, ContinuousAt (fun J : MetricJet2 (Space n) => J.2.2 a b c d) J :=
    fun a b c d => ((continuous_eval_const d).comp ((continuous_eval_const c).comp
      ((continuous_eval_const b).comp ((continuous_eval_const a).comp
        (continuous_snd.comp continuous_snd))))).continuousAt
  have hd : ∀ a b c d, ContinuousAt
      (fun J : MetricJet2 (Space n) => J.2.1 a (jetChristoffel J b c) d) J := fun a b c d =>
    ((h1.continuousAt.clm_apply continuousAt_const).clm_apply (hΓ b c)).clm_apply
      continuousAt_const
  have hl : ∀ a b c d, ContinuousAt
      (fun J : MetricJet2 (Space n) => jetChristoffelLower J a (jetChristoffel J b c) d) J :=
    fun a b c d => (hlow a (hΓ b c)).clm_apply continuousAt_const
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun l _ =>
    ((hI i j).mul (hI a l)).mul
      ((((((hdd _ _ _ _).add (hdd _ _ _ _)).sub (hdd _ _ _ _)).div_const 2).sub (hd _ _ _ _)).sub
        (((((hdd _ _ _ _).add (hdd _ _ _ _)).sub (hdd _ _ _ _)).div_const 2).sub (hd _ _ _ _))
        |>.add (hl _ _ _ _) |>.sub (hl _ _ _ _))

/-- An open condition on the scalar curvature of a metric on a compact set holds for all metrics
that are close to it there with two derivatives. -/
theorem exists_forall_scal_mem {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)}
    (hg : IsMetricOn g U) {S : Set (Space n)} (hS : IsCompact S) (hSU : S ⊆ U) {W : Set ℝ}
    (hW : IsOpen W) (h : ∀ x ∈ S, Coord.scal g x ∈ W) :
    ∃ η > 0, ∀ (G : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (x : Space n) (V : Set (Space n)),
      x ∈ S → x ∈ V → IsMetricOn G V →
      (∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fun z => G z - g z) x‖ ≤ η) → Coord.scal G x ∈ W := by
  obtain ⟨η, hη, hG⟩ := exists_forall_jet_two_mem hg.isOpen hg.contDiffOn hS hSU
    (W := jetScal ⁻¹' W) fun x hx =>
    (continuousAt_jetScal (J := metricJet2 g x) (hg.isInvertible (hSU hx))
      (Coord.det_gram_pos hg (hSU hx)).ne').preimage_mem_nhds
        (hW.mem_nhds (scal_eq_jetScal hg (hSU hx) ▸ h x hx))
  refine ⟨η, hη, fun G x V hx hxV hV hd => ?_⟩
  rw [scal_eq_jetScal hV hxV]
  exact hG G x V hx hV.isOpen hxV hV.contDiffOn hd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}
  {ε Q : ℝ} {φ : Space n → M} {x : Space n}

/-- The scalar curvature of the rescaled pullback is that of the metric at the image over `Q`. -/
theorem scal_pullback_eq (h : IsNeck g ε Q φ) (hε : ε < 2) (hx : x ∈ shell n ε⁻¹) :
    Coord.scal (fun z => Q • pullback g φ z) x = Q⁻¹ * Global.scal g (φ x) := by
  have hQ := h.scale_pos
  have hm : IsMetricOn (pullback g φ) (shell n ε⁻¹) :=
    ⟨isOpen_shell n _, fun z hz => (h.contDiffAt_pullback hz).contDiffWithinAt,
      fun y u v => g.symm (φ y) _ _,
      fun y hy u hu => pos_of_mul_pos_right (show 0 < Q * pullback g φ y u u by
        simpa using (h.isMetricOn hε).pos y hy u hu) hQ.le⟩
  obtain ⟨hτ, hp⟩ := h.pullsBackNear_chart hx (chart_mem_atlas _ (φ x)) (mem_chart_source _ _)
  have hs := mem_chart_source (Space n) (φ x)
  rw [hm.scal_const_smul hx hQ, Global.scal_eq g (chart_mem_atlas _ (φ x)) hs]
  have hmem : (chartAt (Space n) (φ x) ∘ φ) x ∈ (chartAt (Space n) (φ x)).target :=
    (chartAt (Space n) (φ x)).map_source hs
  exact congrArg (Q⁻¹ * ·) (Coord.scal_pullback (τ := chartAt (Space n) (φ x) ∘ φ)
    (m' := chartMetric g.inner (chartAt (Space n) (φ x))) hm
    (isMetricOn_chartMetric g (chart_mem_atlas _ (φ x))) hx hmem
    (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp)

/-- A dilation keeps the cylinder. -/
theorem sq_smul_cylinder_smul {c : ℝ} (hc : c ≠ 0) (z : Space 3) :
    c ^ 2 • cylinder (c • z) = cylinder z := by
  ext u v
  rcases eq_or_ne z 0 with rfl | hz
  · simp [cylinder]
  · rw [smul_apply, smul_apply, ← Neck.cylinder_smul hz hc, map_smul, map_smul,
      smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring

/-- The scalar curvature is unchanged by a dilation. -/
theorem scal_dilate {m : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)}
    (hm : IsMetricOn m U) {c : ℝ} (hc : c ≠ 0) {u : Space n} (hu : c • u ∈ U) :
    IsMetricOn (fun z => c ^ 2 • m (c • z)) ((fun z => c • z) ⁻¹' U) ∧
      Coord.scal (fun z => c ^ 2 • m (c • z)) u = Coord.scal m (c • u) := by
  have hT : ContDiff ℝ ∞ fun z : Space n => c • z := contDiff_const_smul c
  have hm' : IsMetricOn (fun z => c ^ 2 • m (c • z)) ((fun z => c • z) ⁻¹' U) :=
    ⟨hm.isOpen.preimage hT.continuous,
      (hm.contDiffOn.comp hT.contDiffOn (mapsTo_preimage _ _)).const_smul (c ^ 2),
      fun y a b => by simp [hm.symm (c • y) a b],
      fun y hy a ha => by
        simp only [smul_apply, smul_eq_mul]
        exact mul_pos (by positivity) (hm.pos _ hy a ha)⟩
  refine ⟨hm', Coord.scal_pullback hm' hm hu hu
    ((hT.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt)
    (Eventually.of_forall fun z a b => ?_)⟩
  have hd : fderiv ℝ (fun z : Space n => c • z) z = c • ContinuousLinearMap.id ℝ (Space n) :=
    ((hasFDerivAt_id z).const_smul c).fderiv
  simp [hd, pow_two, mul_assoc]

/-- The cylinder `S² × ℝ` has scalar curvature `1`. -/
theorem scal_cylinder {x : Space 3} (hx : x ≠ 0) : Coord.scal cylinder x = 1 := by
  have hs : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  have hgram : gram cylinder x = (2 / ‖x‖ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    simp [gram, cylinder_apply, Matrix.one_apply, EuclideanSpace.inner_single_left]
  have hinv : ∀ i j, ginv cylinder i j x = if i = j then ‖x‖ ^ 2 / 2 else 0 := fun i j => by
    have : (gram cylinder x)⁻¹ = (‖x‖ ^ 2 / 2) • 1 := Matrix.inv_eq_right_inv (by
      rw [hgram, smul_mul_smul_comm, one_mul, show (2 / ‖x‖ ^ 2) * (‖x‖ ^ 2 / 2) = (1 : ℝ) by
        field_simp, one_smul])
    rw [ginv, this]
    simp [Matrix.one_apply]
  simp only [Coord.scal, hinv, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    ← Global.ricci_eq_ric, Neck.ricci_cylinder hx]
  have hsum : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Fin.sum_univ_three, EuclideanSpace.inner_single_right]
  rw [hsum] at hs ⊢
  field_simp
  ring

/-- The first two derivatives of `z ↦ c² F (c z)`. -/
theorem hasFDerivAt_dilate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Space n → V} {U : Set (Space n)} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (c : ℝ)
    {u : Space n} (hu : c • u ∈ U) :
    (∀ᶠ z in 𝓝 u, HasFDerivAt (fun z => c ^ 2 • F (c • z)) (c ^ 3 • fderiv ℝ F (c • z)) z) ∧
      HasFDerivAt (fderiv ℝ fun z => c ^ 2 • F (c • z))
        (c ^ 4 • fderiv ℝ (fderiv ℝ F) (c • u)) u := by
  have h1 : ∀ᶠ z in 𝓝 u,
      HasFDerivAt (fun z => c ^ 2 • F (c • z)) (c ^ 3 • fderiv ℝ F (c • z)) z := by
    filter_upwards [(hU.preimage (continuous_const_smul c)).mem_nhds hu] with z hz
    refine ((((hF.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_smul c)).const_smul (c ^ 2)).congr_fderiv ?_
    ext a
    simp [pow_succ, smul_smul, mul_comm]
  refine ⟨h1, HasFDerivAt.congr_of_eventuallyEq ?_ (h1.mono fun z hz => hz.fderiv)⟩
  have h2 : DifferentiableAt ℝ (fderiv ℝ F) (c • u) :=
    ((hF.fderiv_of_isOpen hU (m := ∞) (by simp)).contDiffAt
      (hU.mem_nhds hu)).differentiableAt (by simp)
  refine ((h2.hasFDerivAt.comp u ((hasFDerivAt_id u).const_smul c)).const_smul
    (c ^ 3)).congr_fderiv ?_
  ext a b
  simp [pow_succ, smul_smul, mul_comm]

/-- Scale invariant bounds on `F - f₀` at `x` bound the derivatives at `x / |x|` of the difference
between the dilation of `F` and the dilation invariant `f₀`. -/
theorem norm_iteratedFDeriv_dilate_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F f₀ : Space n → V} {U : Set (Space n)} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hf₀ : ContDiffOn ℝ ∞ f₀ U) {c : ℝ} (hc : 0 < c) {u x : Space n} (hcu : c • u = x)
    (hx : x ∈ U) (hinv : ∀ z, c ^ 2 • f₀ (c • z) = f₀ z) {ε : ℝ}
    (hclose : ∀ j : ℕ, j ≤ 2 → c ^ (2 + j) * ‖iteratedFDeriv ℝ j (fun z => F z - f₀ z) x‖ ≤ ε)
    {j : ℕ} (hj : j ≤ 2) :
    ‖iteratedFDeriv ℝ j (fun z => c ^ 2 • F (c • z) - f₀ z) u‖ ≤ ε := by
  have hEq : (fun z => c ^ 2 • F (c • z) - f₀ z) = fun z => c ^ 2 • (F (c • z) - f₀ (c • z)) := by
    funext z
    rw [smul_sub, hinv]
  obtain ⟨h1, h2⟩ := hasFDerivAt_dilate hU (hF.sub hf₀) c (u := u) (by rwa [hcu])
  refine le_of_eq_of_le ?_ (hclose j hj)
  rw [hEq]
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  · rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero, norm_smul, Real.norm_eq_abs,
      abs_of_pos (pow_pos hc _), add_zero, hcu]
  · rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one, h1.self_of_nhds.fderiv, norm_smul,
      Real.norm_eq_abs, abs_of_pos (pow_pos hc _), hcu]
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, h2.fderiv, norm_smul,
      Real.norm_eq_abs, abs_of_pos (pow_pos hc _), hcu, ← norm_iteratedFDeriv_fderiv (n := 1),
      norm_iteratedFDeriv_one]

/-- **Scalar curvature on a neck.** For each `η > 0`, on necks of small enough quality the scalar
curvature is within `η Q` of the scale `Q` at every point. -/
theorem exists_scal_near_neck {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      {ε Q : ℝ} {φ : Space 3 → M}, IsNeck g ε Q φ → ε ≤ ε₀ →
        ∀ x ∈ shell 3 ε⁻¹, |Global.scal g (φ x) - Q| ≤ η * Q := by
  have hne : ∀ u ∈ sphere (0 : Space 3) 1, u ≠ 0 := fun u hu =>
    ne_zero_of_mem_unit_sphere ⟨u, hu⟩
  obtain ⟨r, hr, hnear⟩ := exists_forall_scal_mem Neck.isMetricOn_cylinder
    (isCompact_sphere (0 : Space 3) 1) hne (isOpen_Ioo (a := 1 - η) (b := 1 + η)) fun u hu => by
    rw [scal_cylinder (hne u hu)]
    constructor <;> linarith
  refine ⟨min (r / 2) (1 / 3), lt_min (by linarith) (by norm_num), fun g ε Q φ hφ hε x hx => ?_⟩
  have hεr : ε < r := hε.trans_lt (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have hε3 : ε ≤ 1 / 3 := hε.trans (min_le_right _ _)
  have hj : ∀ j : ℕ, j ≤ 2 → (j : ℝ) ≤ ε⁻¹ := fun j hj2 => by
    have h2 : (j : ℝ) ≤ 2 := by exact_mod_cast hj2
    have h3 : (1 / 3 : ℝ)⁻¹ ≤ ε⁻¹ := inv_anti₀ hφ.quality_pos hε3
    norm_num at h3
    linarith
  set c := ‖x‖
  have hc : 0 < c := norm_pos_iff.2 (ne_zero_of_mem_shell hx)
  set u := c⁻¹ • x
  have hcu : c • u = x := smul_inv_smul₀ hc.ne' x
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, c, hc.ne']
  have hε2 : ε < 2 := by linarith
  have hQm := hφ.isMetricOn hε2
  obtain ⟨hd, hscal⟩ := scal_dilate hQm hc.ne' (u := u) (hcu ▸ hx)
  rw [hcu, scal_pullback_eq hφ hε2 hx] at hscal
  have hkey := hnear _ u _ (by simpa using hu) (show u ∈ _ by simpa [hcu] using hx) hd
    fun j hj2 => (norm_iteratedFDeriv_dilate_sub_le (isOpen_shell 3 ε⁻¹) hQm.contDiffOn
      (Neck.isMetricOn_cylinder.contDiffOn.mono fun z hz => ne_zero_of_mem_shell hz) hc hcu hx
      (sq_smul_cylinder_smul hc.ne') (fun k hk => hφ.close k (hj k hk) x hx) hj2).trans hεr.le
  rw [hscal, mem_Ioo] at hkey
  have hQ := hφ.scale_pos
  rw [show Global.scal g (φ x) - Q = (Q⁻¹ * Global.scal g (φ x) - 1) * Q by field_simp,
    abs_mul, abs_of_pos hQ]
  exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hQ.le

end Riemannian.Surgery
