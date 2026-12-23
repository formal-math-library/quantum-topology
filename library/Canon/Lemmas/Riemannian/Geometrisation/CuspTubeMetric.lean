/-
The metric with scalar curvature at least -6 and less volume on a manifold filled by tubes.
-/
import Canon.Lemmas.Riemannian.Geometrisation.CuspTubeAtlas
import Canon.Lemmas.Riemannian.Geometrisation.CuspTubeVolume
import Canon.Lemmas.Riemannian.Geometrisation.ParamMetric
import Canon.Lemmas.Riemannian.Geometrisation.WarpedScalar
import Canon.Lemmas.Riemannian.Global.ImageVolume

/-!
# Filling a finite-volume hyperbolic manifold loses volume at scalar curvature at least `-6`

Let `D` be filling data for a complete hyperbolic structure on `X`, along slopes of any length,
and let `gH` be the hyperbolic metric of `X`, of finite volume.

* `Hyperbolic.CompleteStructure.CuspChart.exists_fundamental_set`: a fundamental domain of the
  lattice of a cusp, stretched along the core.
* `Hyperbolic.CompleteStructure.FillingData.sum_lintegral_le_volume`: the thick part and the
  parts of height greater than `2` of the cusps have at most the volume of `X`.
* `Hyperbolic.CompleteStructure.FillingData.exists_neg_six_le_scal_volume_lt`: a manifold
  homeomorphic to the filled one has a metric with `R ≥ -6` and less volume than `gH`.
-/

open Bundle Metric Set Topology MeasureTheory Riemannian Hyperbolic
open scoped Manifold ContDiff ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Hyperbolic.CompleteStructure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- A fundamental domain of the lattice of a cusp stretched by `s` along the core. -/
theorem CuspChart.exists_fundamental_set (C : S.CuspChart) {s : ℝ} (hs : 0 < s) :
    ∃ A : Set ℂ, MeasurableSet A ∧
      MeasureTheory.volume A = ENNReal.ofReal (s * (‖C.w‖ * |C.width|)) ∧
      (∀ z : E3, ∃ m n : ℤ,
        (⟨z 1 + m * ‖C.w‖ + n * C.shear, z 2 + n * (s * C.width)⟩ : ℂ) ∈ A) ∧
      ∀ (z z' : E3) (m n : ℤ), (⟨z 1, z 2⟩ : ℂ) ∈ A → (⟨z' 1, z' 2⟩ : ℂ) ∈ A →
        z' 1 = z 1 + m * ‖C.w‖ + n * C.shear → z' 2 = z 2 + n * (s * C.width) →
        z' 1 = z 1 ∧ z' 2 = z 2 := by
  obtain ⟨A, hA, hvol, hex, huniq⟩ := exists_lattice_fundamental_set (τ := C.shear) C.norm_w_pos
    (mul_ne_zero hs.ne' C.width_ne_zero)
  refine ⟨A, hA, ?_, hex, huniq⟩
  rw [hvol, abs_mul, abs_of_pos hs, mul_left_comm]

namespace FillingData

variable {ι : Type} (D : S.FillingData ι)

/-- The point of `X` with coordinates `(r, x, y)` in the `i`-th cusp, of height `e^{-r}`. -/
theorem proj_cusp_eq (i : ι) {z : E3} (hz : z 0 ≤ 0) :
    ∃ q, (q.2.2 : ℝ) = Real.exp (-z 0) ∧ (D.chart i).E q =
      S.proj ((D.chart i).g • UpperHalfSpace.horo.symm
        (PinchedFilling.cuspAffine (D.chart i).dir 0 z)) :=
  ⟨_, by simp, ((D.chart i).proj_cuspAffine_eq_apply 0 hz).symm⟩

/-- The metrics of the atlas of tubes are metrics on their domains. -/
theorem isMetricOn_tubeAtlas [TopologicalSpace ι] [DiscreteTopology ι] [Finite ι]
    (T : ∀ i, CuspTube (D.chart i)) (a : (D.tubeAtlas T).ι) :
    IsMetricOn ((D.tubeAtlas T).metric a) ((D.tubeAtlas T).dom a) := by
  refine ⟨(D.tubeAtlas T).isOpen_dom a, (D.tubeAtlas T).contDiffOn_metric a, ?_,
    fun z hz u hu => (D.tubeAtlas T).pos a z hz u hu⟩
  rcases a with u | i | i
  · exact fun z v w => warpedMetric_comm Real.exp Real.exp z v w
  · exact fun z v w => warpedMetric_comm (fun r => (D.chart i).scale * (T i).F r)
      (fun r => (D.chart i).scale * (T i).H r) z v w
  · exact fun z v w => warpedMetric_comm Real.exp Real.exp z v w

/-- The metrics of the atlas of tubes have scalar curvature at least `-6`. -/
theorem neg_six_le_scal_tubeAtlas [TopologicalSpace ι] [DiscreteTopology ι] [Finite ι]
    (T : ∀ i, CuspTube (D.chart i)) (a : (D.tubeAtlas T).ι) {y : E3}
    (hy : y ∈ (D.tubeAtlas T).dom a) :
    -6 ≤ Coord.scal ((D.tubeAtlas T).metric a) y := by
  have hexp : Coord.scal (warpedMetric Real.exp Real.exp) y = -6 := by
    simpa only [one_mul] using
      Coord.scal_warpedMetric_of_forall_mul_exp (A := 1) (B := 1) one_ne_zero one_ne_zero y
  rcases a with u | i | i
  · exact hexp.ge
  · have hy0 : 0 < y 0 := hy.1
    have hc := (D.chart i).scale_pos
    have hF := (T i).F_pos _ hy0
    have hH := (T i).H_pos (y 0)
    show -6 ≤ Coord.scal (warpedMetric (fun r => (D.chart i).scale * (T i).F r)
      fun r => (D.chart i).scale * (T i).H r) y
    refine Coord.neg_six_le_scal_warpedMetric (f := fun r => (D.chart i).scale * (T i).F r)
      (h := fun r => (D.chart i).scale * (T i).H r)
      (contDiff_const.mul ((T i).contDiff_F.of_le (by norm_cast))).contDiffAt
      (contDiff_const.mul ((T i).contDiff_H.of_le (by norm_cast))).contDiffAt
      (mul_pos hc hF).ne' (mul_pos hc hH).ne' ?_
    simp only [deriv_const_mul_field']
    refine le_of_eq_of_le ?_ ((T i).riccati_le _ hy0)
    field_simp
  · exact hexp.ge

variable [ChartedSpace E3 X] [IsManifold (𝓡 3) ∞ X]
  {gH : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : X => TangentSpace (𝓡 3) x)}

/-- An isometry followed by the projection is a local isometry in horospherical coordinates. -/
theorem inner_mfderiv_proj_comp
    (hp : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : E3 => S.proj (UpperHalfSpace.horo.symm y))
    (hg : ∀ y a b : E3, gH.inner (S.proj (UpperHalfSpace.horo.symm y))
      (mfderiv (𝓡 3) (𝓡 3) (fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) y a)
      (mfderiv (𝓡 3) (𝓡 3) (fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) y b) =
        warpedMetric Real.exp Real.exp y a b)
    {τ : E3 → E3} (hτ : ContDiff ℝ ∞ τ) {m : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ}
    (hm : ∀ y, PullsBackNear m (warpedMetric Real.exp Real.exp) τ y) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (fun y : E3 => S.proj (UpperHalfSpace.horo.symm (τ y))) ∧
      ∀ y a b : E3, gH.inner (S.proj (UpperHalfSpace.horo.symm (τ y)))
        (mfderiv (𝓡 3) (𝓡 3) (fun y : E3 => S.proj (UpperHalfSpace.horo.symm (τ y))) y a)
        (mfderiv (𝓡 3) (𝓡 3) (fun y : E3 => S.proj (UpperHalfSpace.horo.symm (τ y))) y b) =
          m y a b := by
  refine ⟨hp.comp hτ.contMDiff, fun y a b => ?_⟩
  have hc := mfderiv_comp y ((hp (τ y)).mdifferentiableAt (by simp))
    ((hτ.contMDiff y).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hc
  rw [show (fun y : E3 => S.proj (UpperHalfSpace.horo.symm (τ y))) =
    (fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) ∘ τ from rfl, hc, (hm y).self_of_nhds a b]
  exact hg (τ y) _ _

/-- The thick part and the parts of height greater than `2` of the cusps have at most the volume
of `X`. -/
theorem sum_lintegral_le_volume [Fintype ι]
    (hp : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : E3 => S.proj (UpperHalfSpace.horo.symm y))
    (hg : ∀ y a b : E3, gH.inner (S.proj (UpperHalfSpace.horo.symm y))
      (mfderiv (𝓡 3) (𝓡 3) (fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) y a)
      (mfderiv (𝓡 3) (𝓡 3) (fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) y b) =
        warpedMetric Real.exp Real.exp y a b)
    {B : Set E3} (hB : MeasurableSet B) (hBd : B ⊆ D.domThick)
    (hinj : InjOn (fun y => S.proj (UpperHalfSpace.horo.symm y)) B)
    {A : ι → Set ℂ} (hA : ∀ i, MeasurableSet (A i))
    (huniq : ∀ i (z z' : E3) (m n : ℤ), (⟨z 1, z 2⟩ : ℂ) ∈ A i → (⟨z' 1, z' 2⟩ : ℂ) ∈ A i →
      z' 1 = z 1 + m * ‖(D.chart i).w‖ + n * (D.chart i).shear →
      z' 2 = z 2 + n * (D.chart i).width → z' 1 = z 1 ∧ z' 2 = z 2) :
    (∫⁻ y in B, gramDensity (warpedMetric Real.exp Real.exp y)) +
      ∑ i, ∫⁻ z in {z : E3 | z 0 ∈ Iio (-Real.log 2) ∧ (⟨z 1, z 2⟩ : ℂ) ∈ A i},
        gramDensity (warpedMetric Real.exp Real.exp z) ≤ Riemannian.volume gH := by
  let piece : ι → Set E3 := fun i =>
    {z : E3 | z 0 ∈ Iio (-Real.log 2) ∧ (⟨z 1, z 2⟩ : ℂ) ∈ A i}
  let τ : Option ι → E3 → E3 := fun o => o.elim id fun i z => UpperHalfSpace.horo
    (moebius (D.chart i).g (UpperHalfSpace.horo.symm
      (PinchedFilling.cuspAffine (D.chart i).dir 0 z)))
  have hτ : ∀ o, ContDiff ℝ ∞ (τ o) := by
    rintro (_ | i)
    · exact contDiff_id
    · exact (contDiff_horo_isometry (moebius (D.chart i).g)).comp
        (PinchedFilling.contDiff_cuspAffine _ _)
  have hτm : ∀ o y, PullsBackNear (warpedMetric Real.exp Real.exp)
      (warpedMetric Real.exp Real.exp) (τ o) y := by
    rintro (_ | i) y
    · exact pullsBackNear_id _ y
    · have h := (PinchedFilling.pullsBackNear_cuspAffine (D.chart i).norm_dir 0 Real.exp y).comp
        (PinchedFilling.pullsBackNear_horo_isometry (moebius (D.chart i).g) _)
        ((PinchedFilling.contDiff_cuspAffine _ _).contDiffAt.of_le (by simp))
        ((contDiff_horo_isometry _).contDiffAt.of_le (by simp))
      simp only [sub_zero] at h
      exact h
  have hproj : ∀ i z, S.proj (UpperHalfSpace.horo.symm (τ (some i) z)) = S.proj ((D.chart i).g •
      UpperHalfSpace.horo.symm (PinchedFilling.cuspAffine (D.chart i).dir 0 z)) := fun i z => by
    show S.proj (UpperHalfSpace.horo.symm (UpperHalfSpace.horo (moebius (D.chart i).g _))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hhigh : ∀ i, ∀ z ∈ piece i, ∃ q, (2 : ℝ) ≤ (q.2.2 : ℝ) ∧
      (D.chart i).E q = S.proj (UpperHalfSpace.horo.symm (τ (some i) z)) := fun i z hz => by
    have hz0 : z 0 < -Real.log 2 := hz.1
    obtain ⟨q, hq, hqe⟩ := D.proj_cusp_eq i (z := z) (by linarith)
    refine ⟨q, ?_, hqe.trans (hproj i z).symm⟩
    rw [hq]
    exact (Real.exp_log two_pos).symm.le.trans (Real.exp_le_exp.2 (by linarith))
  have h := sum_lintegral_gramDensity_le_volume (g := gH) (ι := Option ι)
    (W := fun _ => univ) (fun _ => isOpen_univ)
    (φ := fun o y => S.proj (UpperHalfSpace.horo.symm (τ o y)))
    (fun o => (inner_mfderiv_proj_comp hp hg (hτ o) (hτm o)).1.contMDiffOn)
    (G := fun _ => warpedMetric Real.exp Real.exp)
    (fun o y _ a b => (inner_mfderiv_proj_comp hp hg (hτ o) (hτm o)).2 y a b)
    (B := fun o => o.elim B piece)
    (fun o => by
      cases o with
      | none => exact hB
      | some i => exact (lintegral_gramDensity_warpedMetric Real.measurable_exp
          Real.measurable_exp measurableSet_Iio (hA i)).1)
    (fun _ => subset_univ _)
    (fun o => by
      cases o with
      | none => exact hinj
      | some i =>
        intro z hz z' hz' he
        have he' := (hproj i z).symm.trans (he.trans (hproj i z'))
        have hz0 : z 0 < -Real.log 2 := hz.1
        have hz0' : z' 0 < -Real.log 2 := hz'.1
        obtain ⟨h0, m, n, h1, h2⟩ := PinchedFilling.exists_int_of_proj_cuspAffine_eq _
          (D.chart i).w_eq (D.chart i).v_eq 0 (by linarith) (by linarith) he'
        obtain ⟨e1, e2⟩ := huniq i z z' m n hz.2 hz'.2 h1 h2
        ext k
        fin_cases k <;> simp [h0, e1, e2])
    (fun o o' hoo => by
      show Disjoint _ _
      rw [Set.disjoint_left]
      rintro x ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
      rcases o with _ | i <;> rcases o' with _ | j
      · exact hoo rfl
      · obtain ⟨q, hq, hqe⟩ := hhigh j z' hz'
        exact hBd hz j ⟨q, hq, hqe.trans he⟩
      · obtain ⟨q, hq, hqe⟩ := hhigh i z hz
        exact hBd hz' i ⟨q, hq, hqe.trans he.symm⟩
      · obtain ⟨q, -, hqe⟩ := hhigh i z hz
        obtain ⟨q', -, hqe'⟩ := hhigh j z' hz'
        exact Set.disjoint_left.1 (D.disjoint (fun hij => hoo (congrArg some hij)))
          ⟨q, hqe⟩ ⟨q', hqe'.trans he⟩)
  rwa [Fintype.sum_option] at h

/-- **Filling by tubes.** The manifold filled along any slopes carries a metric with
scalar curvature at least `-6` and less volume than the finite-volume hyperbolic manifold. -/
theorem exists_neg_six_le_scal_volume_lt [TopologicalSpace ι] [DiscreteTopology ι] [Fintype ι]
    [Nonempty ι] {N : Type*} [TopologicalSpace N] (e : D.Model ≃ₜ N)
    (hp : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : E3 => S.proj (UpperHalfSpace.horo.symm y))
    (hg : ∀ y a b : E3, gH.inner (S.proj (UpperHalfSpace.horo.symm y))
      (mfderiv (𝓡 3) (𝓡 3) (fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) y a)
      (mfderiv (𝓡 3) (𝓡 3) (fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) y b) =
        warpedMetric Real.exp Real.exp y a b)
    (hvol : Riemannian.volume gH < ⊤) :
    ∃ (_ : ChartedSpace E3 N) (_ : IsManifold (𝓡 3) ∞ N)
      (G : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : N => TangentSpace (𝓡 3) x)),
      (∀ x, -6 ≤ Global.scal G x) ∧ Riemannian.volume G < Riemannian.volume gH := by
  let T : ∀ i, CuspTube (D.chart i) := fun i => (nonempty_cuspTube (D.chart i)).some
  let P := (D.tubeAtlas T).map e
  obtain ⟨cs, m, G, hG⟩ := P.exists_metric
  refine ⟨cs, m, G, ?_, ?_⟩
  · intro x
    obtain ⟨a, y, hy, rfl⟩ := P.cover x
    rw [(hG a).2.2 y hy (isMetricOn_tubeAtlas D T a)]
    exact neg_six_le_scal_tubeAtlas D T a hy
  let _ : MeasurableSpace N := borel _
  have : BorelSpace N := ⟨rfl⟩
  have : T2Space D.Model := D.t2Space_model
  have : T2Space N := e.t2Space
  have : Countable P.ι := inferInstanceAs (Countable (Unit ⊕ (ι ⊕ ι)))
  have : SecondCountableTopology N := P.secondCountableTopology
  obtain ⟨B, hBd, hB, hinj, himg⟩ := exists_measurableSet_injOn_image_eq D.isOpen_domThick
    ((S.proj_isCoveringMap.isLocalHomeomorph.comp
      UpperHalfSpace.horo.symm.isLocalHomeomorph).isLocalHomeomorphOn (s := D.domThick))
  choose A hA hvA _ huniqA using fun i => (D.chart i).exists_fundamental_set one_pos
  choose A' hA' hvA' hexA' huniqA' using
    fun i => (D.chart i).exists_fundamental_set (T i).stretch_pos
  let tube : ι → Set E3 := fun i =>
    {z : E3 | z 0 ∈ Ioc 0 (T i).seam ∧ (⟨z 1, z 2⟩ : ℂ) ∈ A' i}
  -- the volume of the three kinds of pieces
  have hthick : Riemannian.volumeMeasure G ((e ∘ D.paramThick) '' B) =
      ∫⁻ y in B, gramDensity (warpedMetric Real.exp Real.exp y) := by
    refine volumeMeasure_image_eq_lintegral_gramDensity (φ := e ∘ D.paramThick)
      (G := warpedMetric Real.exp Real.exp) D.isOpen_domThick (hG (.inl ())).1
      (hG (.inl ())).2.1 hB hBd fun y hy y' hy' h => hinj hy hy' ?_
    replace h := e.injective h
    rw [D.paramThick_of_mem (D.thick_subset_core (hBd hy)),
      D.paramThick_of_mem (D.thick_subset_core (hBd hy'))] at h
    exact congrArg Subtype.val
      (GluedSpace.inl_injective D.seamCore_injective seamTorus_injective h)
  have htube : ∀ i, Riemannian.volumeMeasure G ((e ∘ D.tubeParam T i) '' tube i) =
      ∫⁻ z in tube i, gramDensity ((T i).metric z) := fun i => by
    have hsub : tube i ⊆ D.tubeDom T i := fun z hz =>
      ⟨hz.1.1, hz.1.2.trans_lt (lt_add_of_pos_right _ (Real.log_pos one_lt_two))⟩
    refine volumeMeasure_image_eq_lintegral_gramDensity (φ := e ∘ D.tubeParam T i)
      (G := (T i).metric) (D.isOpen_tubeDom T i)
      (hG (.inr (.inl i))).1 (hG (.inr (.inl i))).2.1 (lintegral_gramDensity_warpedMetric
        measurable_id measurable_id measurableSet_Ioc (hA' i)).1 hsub fun z hz z' hz' h => ?_
    obtain ⟨-, h0, k, n, h1, h2⟩ := D.eq_of_tubeParam_eq T (hsub hz) (hsub hz') (e.injective h)
    obtain ⟨e1, e2⟩ := huniqA' i z z' k n hz.2 hz'.2 h1 h2
    ext j
    fin_cases j <;> simp [h0, e1, e2]
  let circ : ι → Set E3 := fun i =>
    {y | (Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y)).1 = 0}
  have hcirc : ∀ i, Riemannian.volumeMeasure G ((e ∘ D.tubeCoreParam T i) '' circ i) = 0 :=
      fun i => by
    have hW := PinchedFilling.isOpen_domCore (T i).core
    obtain ⟨C, hCW, hC, hCinj, hCimg⟩ := exists_measurableSet_injOn_image_eq hW
      (D.isLocalHomeomorphOn_tubeCoreParam T i)
    have hcd : circ i ⊆ PinchedFilling.domCore (T i).core := fun y hy => by
      show ‖_‖ < (T i).core
      rw [show (Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y)).1 = 0 from hy, norm_zero]
      exact (T i).core_pos
    have hclosed : IsClosed (circ i) := isClosed_eq
      (continuous_fst.comp (Tube.fermiHomeomorph.symm.continuous.comp
        UpperHalfSpace.horo.symm.continuous)) continuous_const
    have hzero : MeasureTheory.volume (circ i) = 0 := volume_fermiAxis
    refine measure_mono_null (t := (e ∘ D.tubeCoreParam T i) '' (C ∩ circ i)) ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨c, hc, hce⟩ := hCimg.ge ⟨y, hcd hy, rfl⟩
      refine ⟨c, ⟨hc, ?_⟩, congrArg e hce⟩
      have h := GluedSpace.inr_injective D.seamCore_injective seamTorus_injective hce
      have hn := congrArg (fun q : ι × (closedBall (0 : ℂ) 1 × Circle) => ‖(q.2.1 : ℂ)‖) h
      have hc' : ‖(Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm c)).1‖ ≤ (T i).seam :=
        (le_of_lt (hCW hc)).trans (T i).core_le_seam
      rw [Tube.norm_core_fst (T i).seam_pos hc', Tube.norm_core_fst (T i).seam_pos
        ((le_of_lt (hcd hy)).trans (T i).core_le_seam),
        show (Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y)).1 = 0 from hy, norm_zero,
        zero_div, div_eq_zero_iff] at hn
      exact norm_eq_zero.1 (hn.resolve_right (T i).seam_pos.ne')
    · rw [volumeMeasure_image_eq_lintegral_gramDensity (φ := e ∘ D.tubeCoreParam T i)
        (G := warpedMetric Real.exp Real.exp) hW (hG (.inr (.inr i))).1
        (hG (.inr (.inr i))).2.1 (hC.inter hclosed.measurableSet)
        (inter_subset_left.trans hCW) ((e.injective.comp_injOn hCinj).mono inter_subset_left)]
      exact setLIntegral_measure_zero _ _ (measure_mono_null inter_subset_right hzero)
  -- the pieces cover the model
  have hcov : (univ : Set N) ⊆ (e ∘ D.paramThick) '' B ∪
      ((⋃ i, (e ∘ D.tubeParam T i) '' tube i) ∪ ⋃ i, (e ∘ D.tubeCoreParam T i) '' circ i) := by
    intro x _
    obtain ⟨x, rfl⟩ := e.surjective x
    rcases D.exists_eq_paramThick_or_tubeParam_or_tubeCoreParam T x with
      ⟨y, hy, h⟩ | ⟨i, z, h0, h1, h⟩ | ⟨i, y, hy, h⟩
    · obtain ⟨b, hb, hbe⟩ := himg.ge ⟨y, hy, rfl⟩
      exact .inl ⟨b, hb, congrArg e ((congrArg D.ofCore hbe).trans h)⟩
    · obtain ⟨k, n, hkn⟩ := hexA' i z
      refine .inr (.inl (mem_iUnion.2 ⟨i, _, ⟨?_, ?_⟩, congrArg e
        ((D.tubeParam_add T i k n z).trans h)⟩))
      · simpa using ⟨h0, h1⟩
      · simpa [add_assoc] using hkn
    · exact .inr (.inr (mem_iUnion.2 ⟨i, y, hy, congrArg e h⟩))
  have hup : Riemannian.volume G ≤ (∫⁻ y in B, gramDensity (warpedMetric Real.exp Real.exp y)) +
      ∑ i, ∫⁻ z in tube i, gramDensity ((T i).metric z) := by
    rw [← volumeMeasure_univ]
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
    refine add_le_add hthick.le ((measure_union_le _ _).trans ?_)
    refine (add_le_add (measure_iUnion_fintype_le _ _) (measure_iUnion_fintype_le _ _)).trans ?_
    simp only [hcirc, htube, Finset.sum_const_zero, add_zero, le_refl]
  have hlow := D.sum_lintegral_le_volume hp hg hB hBd hinj hA
    (fun i z z' k n hz hz' h1 h2 => huniqA i z z' k n hz hz' h1 (by rw [one_mul]; exact h2))
  refine hup.trans_lt (lt_of_lt_of_le ?_ hlow)
  refine ENNReal.add_lt_add_left ((le_add_right le_rfl).trans hlow |>.trans_lt hvol).ne ?_
  refine ENNReal.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
    (T i).lintegral_metric_lt (mul_pos (D.chart i).norm_w_pos
      (abs_pos.2 (D.chart i).width_ne_zero)) (hA i) (hA' i) (by rw [hvA i, one_mul]) (hvA' i)

end FillingData

end Hyperbolic.CompleteStructure
