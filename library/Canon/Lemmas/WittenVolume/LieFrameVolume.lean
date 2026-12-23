/-
The volume of a left invariant frame and the constant of an exponential chart.
-/
import Canon.Lemmas.Manifold.FrameVolumeImage
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.Manifold.TangentSection
import Canon.Lemmas.WittenVolume.SliceIntegral

/-!
# The volume of a Lie group for a left invariant frame

On a compact Lie group the volume of a left invariant frame is a Haar measure.  If coordinates
`φ` near `1`, whose differential at `0` sends the standard basis to the frame, carry a density
`j` with `j 0 = 1` to `c⁻¹` times the Haar probability measure `μ`, the volume of the frame is
`c⁻¹ • μ`.

## Main statements

* `WittenVolume.mfderiv_mul_left_mulInvariantVectorField`: left translations preserve the frame.
* `WittenVolume.frameVolume_mulInvariant_eq_inv_smul`: the volume.
-/

open scoped Manifold ContDiff ENNReal Topology
open MeasureTheory Module Set Filter Manifold

noncomputable section

namespace WittenVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] in
/-- Left translations carry a left invariant vector field to itself. -/
theorem mfderiv_mul_left_mulInvariantVectorField (v : GroupLieAlgebra 𝓘(ℝ, E) G) (h x : G) :
    (show E from mulInvariantVectorField v (h * x)) =
      (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (h * ·) x (mulInvariantVectorField v x)) := by
  have hd : ∀ a y : G, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z : G => a * z) y := fun a y =>
    (contMDiff_mul_left (I := 𝓘(ℝ, E)) (n := ∞) (a := a)).contMDiffAt.mdifferentiableAt (by simp)
  have hcomp : (fun z : G => h * x * z) = (fun z => h * z) ∘ fun z => x * z :=
    funext fun z => mul_assoc h x z
  have h₁ := mfderiv_comp_apply (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) (1 : G)
    (hd h _) (hd x _) v
  rw [← hcomp] at h₁
  show (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (h * x * ·) 1 v) = _
  rw [h₁]
  show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (h * ·) (x * 1) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x * ·) 1 v) = _
  rw [mul_one]
  rfl

variable (b : Module.Basis ι ℝ E)

/-- **The volume of the frame in translated coordinates.**  It has one continuous density, equal
to `1` at `0`, in all translates of a small piece of the coordinates. -/
theorem exists_frameVolume_density {U₀ : Set (ι → ℝ)} (hU₀ : IsOpen U₀)
    (h0 : (0 : ι → ℝ) ∈ U₀) {φ : (ι → ℝ) → G} (hφ0 : φ 0 = 1)
    (hφ : ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ∞ φ U₀) (hinj : InjOn φ U₀)
    (hd : ∀ w, mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ 0 w = b.equivFun.symm w) :
    ∃ (r : ℝ) (K : (ι → ℝ) → ℝ), 0 < r ∧ Metric.ball 0 r ⊆ U₀ ∧
      ContinuousOn K (Metric.ball 0 r) ∧ K 0 = 1 ∧
      (∀ w ∈ Metric.ball 0 r, 0 ≤ K w ∧ K w ≤ 2) ∧
      φ '' Metric.ball 0 r ∈ 𝓝 (1 : G) ∧
      ∀ (h : G), ∀ B ⊆ Metric.ball (0 : ι → ℝ) r, MeasurableSet B →
        frameVolume (fun i => mulInvariantVectorField (I := 𝓘(ℝ, E)) (G := G) (b i : E))
            ((fun w => h * φ w) '' B) =
          ∫⁻ w in B, ENNReal.ofReal (K w) := by
  classical
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  have : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
    LieGroup.of_le (by
      rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top :
      minSmoothness ℝ 3 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
  set μE := (finBasis ℝ E).addHaar with hμE
  set P := μE (parallelepiped b) with hP
  set L : (ι → ℝ) ≃L[ℝ] E := b.equivFun.symm.toContinuousLinearEquiv with hL
  set f : E → G := fun t => φ (L.symm t) with hf
  set e : ι → (x : G) → TangentSpace 𝓘(ℝ, E) x :=
    fun i => mulInvariantVectorField (I := 𝓘(ℝ, E)) (G := G) (b i : E) with he
  set S := L '' U₀ with hS
  have hSo : IsOpen S := L.toHomeomorph.isOpenMap _ hU₀
  have hS0 : (0 : E) ∈ S := ⟨0, h0, map_zero L⟩
  have hfs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f S :=
    hφ.comp L.symm.contDiff.contMDiff.contMDiffOn (by
      rintro _ ⟨w, hw, rfl⟩
      simpa using hw)
  have hf0 : f 0 = 1 := by simp [hf, hφ0]
  have hdf : ∀ X : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f 0 X = X := by
    intro X
    have hφd : MDifferentiableAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ (L.symm 0) := by
      rw [map_zero]
      exact (hφ.contMDiffAt (hU₀.mem_nhds h0)).mdifferentiableAt (by simp)
    have h₁ := mfderiv_comp_apply (0 : E) hφd
      ((L.symm.contDiff (n := ∞)).contMDiff.contMDiffAt.mdifferentiableAt (by simp)) X
    have h₂ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) L.symm 0 X = L.symm X := by
      rw [mfderiv_eq_fderiv, L.symm.fderiv]
      rfl
    refine h₁.trans ?_
    have h₃ := congrArg (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ (L.symm 0)) h₂
    refine h₃.trans ?_
    have h₄ : mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ (L.symm 0) = mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ 0 := by
      rw [map_zero]
    exact ((DFunLike.congr_fun h₄ _).trans (hd _)).trans (L.apply_symm_apply X)
  -- the density in the chart at `1`
  have hcont : ∀ i, Continuous fun x => (⟨x, e i x⟩ : TangentBundle 𝓘(ℝ, E) G) := fun i =>
    continuous_mulInvariantVectorField _
  set gd : G → ℝ := fun x => b.det fun i => tangentCoordChange 𝓘(ℝ, E) x 1 x (e i x) with hgd
  have hdet : Continuous fun v : ι → E => b.det v := by
    simp only [Basis.det_apply]
    exact Continuous.matrix_det (continuous_matrix fun i j =>
      ((b.coord i).continuous_of_finiteDimensional).comp (continuous_apply j))
  have hgc : ContinuousOn gd (chartAt E (1 : G)).source := hdet.comp_continuousOn
    (continuousOn_pi.2 fun i => continuousOn_tangentCoordChange_apply (hcont i) 1)
  set S₁ := S ∩ f ⁻¹' (chartAt E (1 : G)).source with hS₁
  have hS₁o : IsOpen S₁ :=
    hfs.continuousOn.isOpen_inter_preimage hSo (chartAt E (1 : G)).open_source
  have hS₁0 : (0 : E) ∈ S₁ := ⟨hS0, by simp [hf0]⟩
  set Dt : E → ℝ := fun t => |(fderiv ℝ (extChartAt 𝓘(ℝ, E) (1 : G) ∘ f) t).det| with hDt
  have hcd : ContDiffOn ℝ ∞ (extChartAt 𝓘(ℝ, E) (1 : G) ∘ f) S₁ :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (x := (1 : G))).comp
      (hfs.mono inter_subset_left) fun t ht => ht.2)
  have hDc : ContinuousOn Dt S₁ := (ContinuousLinearMap.continuous_det.comp_continuousOn
    (hcd.continuousOn_fderiv_of_isOpen hS₁o (by simp))).abs
  have hfd : ∀ t ∈ S₁, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f t := fun t ht =>
    (hfs.contMDiffAt (hSo.mem_nhds ht.1)).mdifferentiableAt (by simp)
  have hsrc : ∀ t ∈ S₁, f t ∈ (extChartAt 𝓘(ℝ, E) (1 : G)).source := fun t ht => by
    rw [extChartAt_source]; exact ht.2
  have hfder : ∀ t ∈ S₁, fderiv ℝ (extChartAt 𝓘(ℝ, E) (1 : G) ∘ f) t =
      ((tangentCoordChange 𝓘(ℝ, E) (f t) 1 (f t)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f t) : E →L[ℝ] E) :=
    fun t ht => by
    have h : HasFDerivAt (extChartAt 𝓘(ℝ, E) (1 : G) ∘ f)
        ((tangentCoordChange 𝓘(ℝ, E) (f t) 1 (f t)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f t) :
          E →L[ℝ] E) t :=
      hasFDerivAt_extChartAt_comp 𝓘(ℝ, E) (hfd t ht) (hsrc t ht)
    exact h.fderiv
  have hD0 : Dt 0 = 1 := by
    have hid : fderiv ℝ (extChartAt 𝓘(ℝ, E) (1 : G) ∘ f) 0 = ContinuousLinearMap.id ℝ E := by
      rw [hfder 0 hS₁0]
      ext X
      have h := congrArg (tangentCoordChange 𝓘(ℝ, E) (f 0) 1 (f 0)) (hdf X)
      refine h.trans ?_
      rw [hf0]
      exact tangentCoordChange_self (mem_extChartAt_source 1)
    show |(fderiv ℝ (extChartAt 𝓘(ℝ, E) (1 : G) ∘ f) 0).det| = 1
    rw [hid]
    simp [ContinuousLinearMap.det]
  have hg0 : gd (f 0) = 1 := by
    rw [hf0]
    have h1 : (fun i => tangentCoordChange 𝓘(ℝ, E) (1 : G) 1 1 (e i 1)) = b := funext fun i => by
      refine (tangentCoordChange_self (mem_extChartAt_source (1 : G))).trans ?_
      have h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z : G => (1 : G) * z) 1 =
          ContinuousLinearMap.id ℝ _ := by
        rw [show (fun z : G => (1 : G) * z) = id from funext fun z => one_mul z, mfderiv_id]
      exact DFunLike.congr_fun h _
    show b.det _ = 1
    rw [h1, Basis.det_self]
  set K' : E → ℝ := fun t => Dt t / |gd (f t)| with hK'
  have hnear : ∀ᶠ t in 𝓝 (0 : E), t ∈ S₁ ∧ Dt t ≠ 0 ∧ gd (f t) ≠ 0 ∧ K' t < 2 := by
    have hDt0 : ContinuousAt Dt 0 := hDc.continuousAt (hS₁o.mem_nhds hS₁0)
    have hgf : ContinuousAt (fun t => gd (f t)) 0 :=
      (hgc.comp (hfs.continuousOn.mono inter_subset_left) fun t ht => ht.2).continuousAt
        (hS₁o.mem_nhds hS₁0)
    filter_upwards [hS₁o.mem_nhds hS₁0, hDt0.eventually_ne (by rw [hD0]; exact one_ne_zero),
      hgf.eventually_ne (by rw [hg0]; exact one_ne_zero),
      (hDt0.div hgf.abs (by rw [hg0]; norm_num)).eventually
        (gt_mem_nhds (show K' 0 < 2 by simp only [hK', hD0, hg0]; norm_num))]
      with t h₁ h₂ h₃ h₄ using ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    ((L.continuous.tendsto' (0 : ι → ℝ) 0 (map_zero L)).eventually hnear)
  obtain ⟨r', hr', hball'⟩ := Metric.isOpen_iff.1 hU₀ 0 h0
  set W := Metric.ball (0 : ι → ℝ) (min r r')
  have hW : ∀ w ∈ W, L w ∈ S₁ ∧ Dt (L w) ≠ 0 ∧ gd (f (L w)) ≠ 0 ∧ K' (L w) < 2 := fun w hw =>
    hball (lt_of_lt_of_le hw (min_le_left _ _))
  have hWU : W ⊆ U₀ := (Metric.ball_subset_ball (min_le_right _ _)).trans hball'
  refine ⟨min r r', fun w => K' (L w), lt_min hr hr', hWU, ?_, ?_, fun w hw => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact ((hDc.comp L.continuous.continuousOn fun w hw => (hW w hw).1).div
      ((hgc.comp (hfs.continuousOn.mono inter_subset_left) fun t ht => ht.2).abs.comp
        L.continuous.continuousOn fun w hw => (hW w hw).1)
      fun w hw => abs_ne_zero.2 (hW w hw).2.2.1)
  · simp [hK', map_zero, hD0, hg0]
  · exact div_nonneg (abs_nonneg _) (abs_nonneg _)
  · exact (hW w hw).2.2.2.le
  · -- the inverse function theorem
    set Ψ := extChartAt 𝓘(ℝ, E) (1 : G) ∘ f with hΨ
    have hid : HasFDerivAt Ψ (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) 0 := by
      refine (hasFDerivAt_extChartAt_comp 𝓘(ℝ, E) (hfd 0 hS₁0) (hsrc 0 hS₁0)).congr_fderiv ?_
      ext X
      refine (congrArg (tangentCoordChange 𝓘(ℝ, E) (f 0) 1 (f 0)) (hdf X)).trans ?_
      rw [hf0]
      exact tangentCoordChange_self (mem_extChartAt_source 1)
    have hmap := ((hcd.contDiffAt (hS₁o.mem_nhds hS₁0)).hasStrictFDerivAt' hid
      (by simp)).map_nhds_eq_of_equiv
    have hLW : L '' W ∈ 𝓝 (0 : E) := (L.toHomeomorph.isOpenMap _ Metric.isOpen_ball).mem_nhds
      ⟨0, Metric.mem_ball_self (lt_min hr hr'), map_zero L⟩
    have himg : Ψ '' (L '' W) ∈ 𝓝 (extChartAt 𝓘(ℝ, E) (1 : G) 1) := by
      have := image_mem_map (m := Ψ) hLW
      rwa [hmap, show Ψ 0 = extChartAt 𝓘(ℝ, E) (1 : G) 1 from congrArg _ hf0] at this
    refine mem_of_superset (inter_mem (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (1 : G))
      ((continuousAt_extChartAt (I := 𝓘(ℝ, E)) (1 : G)).preimage_mem_nhds himg)) ?_
    rintro z ⟨hz, _, ⟨w, hw, rfl⟩, hzw⟩
    exact ⟨w, hw, ((extChartAt 𝓘(ℝ, E) (1 : G)).injOn (hsrc _ (hW w hw).1) hz hzw).symm ▸
      (congrArg φ (L.symm_apply_apply w)).symm⟩
  -- the integrand does not depend on the translation or the chart
  have hPne : P ≠ 0 := by
    rw [hP, ← Basis.coe_parallelepiped]
    exact (Measure.measure_pos_of_nonempty_interior μE b.parallelepiped.interior_nonempty).ne'
  have hPtop : P ≠ ⊤ := by
    rw [hP, ← Basis.coe_parallelepiped]
    exact b.parallelepiped.isCompact.measure_lt_top.ne
  have hint : ∀ (h : G) (x : G), ∀ w ∈ W, h * f (L w) ∈ (chartAt E x).source →
      ENNReal.ofReal |(fderiv ℝ (extChartAt 𝓘(ℝ, E) x ∘ fun t => h * f t) (L w)).det| *
        chartDensity e x (extChartAt 𝓘(ℝ, E) x (h * f (L w))) =
      ENNReal.ofReal (K' (L w)) * P⁻¹ := by
    intro h x w hw hx
    obtain ⟨ht, hD, hg, -⟩ := hW w hw
    set t := L w
    have hinj₁ : Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f t) := by
      have hne : (fderiv ℝ (extChartAt 𝓘(ℝ, E) (1 : G) ∘ f) t).det ≠ 0 := fun h' =>
        hD (show |(fderiv ℝ (extChartAt 𝓘(ℝ, E) (1 : G) ∘ f) t).det| = 0 by rw [h', abs_zero])
      rw [hfder t ht] at hne
      have := (LinearMap.equivOfDetNeZero _ hne).injective
      exact Function.Injective.of_comp (f := tangentCoordChange 𝓘(ℝ, E) (f t) 1 (f t)) this
    have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f t) :=
      let F : E →ₗ[ℝ] E := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f t).toLinearMap
      LinearMap.surjective_of_injective (f := F) hinj₁
    choose v hv using fun i => hsurj (e i (f t))
    have h₁ := abs_det_mul_chartDensity_eq e (x₀ := (1 : G)) ht.2 (hfd t ht) hinj₁ v
      fun i => (hv i).symm
    have hmul : ∀ y : G, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z : G => h * z) y := fun y =>
      (contMDiff_mul_left (I := 𝓘(ℝ, E)) (n := ∞) (a := h)).contMDiffAt.mdifferentiableAt (by simp)
    have hdh : ∀ X : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun t => h * f t) t X =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (h * ·) (f t) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f t X) := fun X =>
      mfderiv_comp_apply (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) t (hmul _) (hfd t ht) X
    have hinjh : Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (h * ·) (f t)) := by
      have hc : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((fun z : G => h⁻¹ * z) ∘ fun z => h * z) (f t) =
          ContinuousLinearMap.id _ _ := by
        rw [show ((fun z : G => h⁻¹ * z) ∘ fun z => h * z) = id from funext fun z => by simp,
          mfderiv_id]
      rw [mfderiv_comp _ ((contMDiff_mul_left (I := 𝓘(ℝ, E)) (n := ∞)
        (a := h⁻¹)).contMDiffAt.mdifferentiableAt (by simp)) (hmul _)] at hc
      exact Function.Injective.of_comp
        (f := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z : G => h⁻¹ * z) (h * f t))
        (fun X Y hXY => (DFunLike.congr_fun hc X).symm.trans
          ((show _ = _ from hXY).trans (DFunLike.congr_fun hc Y)))
    have h₂ := abs_det_mul_chartDensity_eq e (f := fun t => h * f t) (x₀ := x) hx
      ((hmul _).comp t (hfd t ht))
      (fun X Y hXY => hinj₁ (hinjh ((hdh X).symm.trans (hXY.trans (hdh Y))))) v fun i =>
        ((mfderiv_mul_left_mulInvariantVectorField (b i : E) h (f t)).trans
          (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (h * ·) (f t)) (hv i).symm)).trans (hdh _).symm
    rw [h₂, ← h₁, chartDensity_extChartAt e (hsrc t ht), addHaar_parallelepiped_eq_mul μE b]
    show ENNReal.ofReal (Dt t) * (ENNReal.ofReal |gd (f t)| * P)⁻¹ = _
    rw [ENNReal.mul_inv (Or.inr hPtop) (Or.inl ENNReal.ofReal_ne_top)]
    show _ = ENNReal.ofReal (Dt t / |gd (f t)|) * P⁻¹
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.ofReal_inv_of_pos (abs_pos.2 hg), mul_assoc]
  -- the measures of the coordinates
  have hmap : μE = P • Measure.map L volume := by
    have hb : b.addHaar = Measure.map L volume := by
      have : (Measure.map L (volume : Measure (ι → ℝ))).IsAddHaarMeasure :=
        L.isAddHaarMeasure_map volume
      rw [Basis.addHaar_eq_iff]
      rw [← addHaarMeasure_eq_volume_pi, ← Basis.parallelepiped_basisFun, ← Basis.addHaar,
        (show MeasurableEmbedding L from L.toHomeomorph.measurableEmbedding).map_apply]
      have hpre : L ⁻¹' (b.parallelepiped : Set E) = parallelepiped (Pi.basisFun ℝ ι) := by
        have hb' : (b : ι → E) = L ∘ Pi.basisFun ℝ ι := funext fun i => by
          show b i = b.equivFun.symm (Pi.basisFun ℝ ι i)
          simp [Basis.equivFun_symm_apply]
        rw [Basis.coe_parallelepiped, hb']
        exact (congrArg (L ⁻¹' ·) (image_parallelepiped (L : (ι → ℝ) →L[ℝ] E).toLinearMap
          (Pi.basisFun ℝ ι)).symm).trans (L.toEquiv.preimage_image _)
      rw [hpre, Basis.addHaar_self]
    rw [← hb, Basis.addHaar_def, hP, ← Basis.coe_parallelepiped]
    exact Measure.addHaarMeasure_unique μE b.parallelepiped
  intro h B hB hBm
  have hfh : ContinuousOn (fun w => h * φ w) W :=
    continuousOn_const.mul (hφ.continuousOn.mono hWU)
  have hinjh : InjOn (fun w => h * φ w) W := fun w hw w' hw' he =>
    hinj (hWU hw) (hWU hw') (mul_left_cancel he)
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun x : G => (chartAt E x).source)
    (fun x => (chartAt E x).open_source) fun x _ => mem_iUnion.2 ⟨x, mem_chart_source E x⟩
  set C : Fin T.card → Set G := fun k => (chartAt E ((T.equivFin.symm k : T) : G)).source with hC
  set B' : Fin T.card → Set (ι → ℝ) := fun k =>
    B ∩ (fun w => h * φ w) ⁻¹' disjointed C k with hB'
  have hCm : ∀ k, MeasurableSet (C k) := fun k => (chartAt E _).open_source.measurableSet
  have hB'm : ∀ k, MeasurableSet (B' k) := fun k => by
    obtain ⟨u, hu, heq⟩ : ∃ u, MeasurableSet u ∧
        W ∩ (fun w => h * φ w) ⁻¹' disjointed C k = u := ⟨_, by
      rw [← Subtype.image_preimage_coe]
      exact Metric.isOpen_ball.measurableSet.subtype_image
        ((continuousOn_iff_continuous_domRestrict.1 hfh).measurable
          (disjointedRec (fun _ _ ht => ht.diff (hCm _)) (hCm k))), rfl⟩
    rw [show B' k = B ∩ u by rw [← heq, ← inter_assoc, inter_eq_left.2 hB]]
    exact hBm.inter hu
  have hunion : B = ⋃ k, B' k := by
    rw [hB', ← inter_iUnion, ← preimage_iUnion, iUnion_disjointed, inter_eq_left.2]
    intro w hw
    obtain ⟨x, hx, hwx⟩ := mem_iUnion₂.1 (hT (mem_univ (h * φ w)))
    exact mem_iUnion.2 ⟨T.equivFin ⟨x, hx⟩, by simpa [hC] using hwx⟩
  have hdisj : Pairwise (Function.onFun Disjoint B') := fun k l hkl =>
    ((disjoint_disjointed C hkl).preimage _).mono inter_subset_right inter_subset_right
  rw [hunion, image_iUnion, lintegral_iUnion hB'm hdisj, measure_iUnion (fun k l hkl =>
    (hdisj hkl).image hinjh (inter_subset_left.trans hB) (inter_subset_left.trans hB))
    fun k => (hB'm k).image_of_continuousOn_injOn (hfh.mono (inter_subset_left.trans hB))
      (hinjh.mono (inter_subset_left.trans hB))]
  refine tsum_congr fun k => ?_
  have hk : B' k ⊆ W := inter_subset_left.trans hB
  have himg : (fun w => h * φ w) '' B' k = (fun t => h * f t) '' (L '' B' k) := by
    rw [← image_comp]
    simp [hf]
  rw [himg, frameVolume_image_eq_lintegral e ((T.equivFin.symm k : T) : G)
    ((show MeasurableEmbedding L from L.toHomeomorph.measurableEmbedding).measurableSet_image.2
      (hB'm k))
    (himg ▸ (hB'm k).image_of_continuousOn_injOn (hfh.mono hk) (hinjh.mono hk))
    (by
      rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ he
      exact congrArg L (hinjh (hk hw) (hk hw') (by simpa [hf] using he)))
    (by
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      simpa [hf] using disjointed_subset C k hw.2)
    (by
      rintro _ ⟨w, hw, rfl⟩
      exact ((contMDiff_mul_left (I := 𝓘(ℝ, E)) (n := ∞) (a := h)).contMDiffAt.mdifferentiableAt
        (by simp)).comp _ (hfd _ (hW w (hk hw)).1))]
  rw [← hμE, hmap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    (show MeasurableEmbedding L from L.toHomeomorph.measurableEmbedding).restrict_map,
    (show MeasurableEmbedding L from L.toHomeomorph.measurableEmbedding).lintegral_map,
    L.injective.preimage_image]
  rw [← lintegral_const_mul' _ _ hPtop]
  refine setLIntegral_congr_fun (hB'm k) fun w hw => ?_
  rw [hint h _ w (hk hw) (by simpa [hf] using disjointed_subset C k hw.2), mul_left_comm,
    ENNReal.mul_inv_cancel hPne hPtop, mul_one]

/-- **The volume of a left invariant frame.** -/
theorem frameVolume_mulInvariant_eq_inv_smul (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsHaarMeasure] {U₀ : Set (ι → ℝ)} (hU₀ : IsOpen U₀) (h0 : (0 : ι → ℝ) ∈ U₀)
    {φ : (ι → ℝ) → G} (hφc : Continuous φ) (hφ0 : φ 0 = 1)
    (hφ : ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ∞ φ U₀) (hinj : InjOn φ U₀)
    (hd : ∀ w, mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ 0 w = b.equivFun.symm w)
    {j : (ι → ℝ) → ℝ} (hj : Continuous j) (hjnn : ∀ w, 0 ≤ j w) (hj0 : j 0 = 1) {c : ℝ≥0∞}
    (hc : c ≠ ⊤)
    (hμ : μ.restrict (φ '' U₀) =
      c • Measure.map φ ((volume.restrict U₀).withDensity fun w => ENNReal.ofReal (j w))) :
    frameVolume (fun i => mulInvariantVectorField (I := 𝓘(ℝ, E)) (G := G) (b i : E)) = c⁻¹ • μ := by
  classical
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  obtain ⟨r, K, hr, hWU, hKc, hK0, hKb, hnb, hν⟩ :=
    exists_frameVolume_density b hU₀ h0 hφ0 hφ hinj hd
  set ν := frameVolume (fun i => mulInvariantVectorField (I := 𝓘(ℝ, E)) (G := G) (b i : E))
    with hνdef
  set W := Metric.ball (0 : ι → ℝ) r
  have hinjW : InjOn φ W := hinj.mono hWU
  -- translates of a neighbourhood of `1`
  obtain ⟨V, hV, hVo, hV1⟩ := mem_nhds_iff.1 hnb
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun h : G => (fun z => h * z) '' V)
    (fun h => isOpenMap_mul_left h _ hVo)
    fun x _ => mem_iUnion.2 ⟨x, 1, hV1, mul_one x⟩
  set C : Fin T.card → Set G :=
    fun k => (fun z => ((T.equivFin.symm k : T) : G) * z) '' V with hC
  have hCm : ∀ k, MeasurableSet (C k) := fun k => (isOpenMap_mul_left _ _ hVo).measurableSet
  have hfin : IsFiniteMeasure ν := by
    refine ⟨(measure_mono (show univ ⊆ ⋃ k, C k from fun x _ => ?_)).trans_lt
      ((measure_iUnion_le C).trans_lt ?_)⟩
    · obtain ⟨h, hh, hx⟩ := mem_iUnion₂.1 (hT (mem_univ x))
      exact mem_iUnion.2 ⟨T.equivFin ⟨h, hh⟩, by simpa [hC] using hx⟩
    rw [tsum_fintype]
    refine ENNReal.sum_lt_top.2 fun k _ =>
      (measure_mono (image_mono (show V ⊆ φ '' W from hV))).trans_lt ?_
    rw [← image_comp]
    refine (hν _ W subset_rfl Metric.isOpen_ball.measurableSet).trans_lt ?_
    refine (setLIntegral_mono measurable_const fun w hw =>
      ENNReal.ofReal_le_ofReal (hKb w hw).2).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hinv : ν.IsMulLeftInvariant := by
    refine ⟨fun h => ?_⟩
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply (measurable_const_mul h) hA]
    have hcov : ⋃ k, disjointed C k = univ := by
      rw [iUnion_disjointed, eq_univ_iff_forall]
      intro x
      obtain ⟨y, hy, hx⟩ := mem_iUnion₂.1 (hT (mem_univ x))
      exact mem_iUnion.2 ⟨T.equivFin ⟨y, hy⟩, by simpa [hC] using hx⟩
    have hsplit : A = ⋃ k, A ∩ disjointed C k := by rw [← inter_iUnion, hcov, inter_univ]
    have hdm : ∀ k, MeasurableSet (A ∩ disjointed C k) := fun k =>
      hA.inter (disjointedRec (fun _ _ ht => ht.diff (hCm _)) (hCm k))
    have hdd : Pairwise (Function.onFun Disjoint fun k => A ∩ disjointed C k) := fun k l hkl =>
      (disjoint_disjointed C hkl).mono inter_subset_right inter_subset_right
    conv_lhs => rw [hsplit, preimage_iUnion]
    conv_rhs => rw [hsplit]
    rw [measure_iUnion hdd hdm,
      measure_iUnion (fun k l hkl => (hdd hkl).preimage _) fun k => measurable_const_mul h (hdm k)]
    refine tsum_congr fun k => ?_
    set a := ((T.equivFin.symm k : T) : G)
    set B := W ∩ (fun w => a * φ w) ⁻¹' (A ∩ disjointed C k) with hB
    have hBm : MeasurableSet B :=
      Metric.isOpen_ball.measurableSet.inter ((continuous_const.mul hφc).measurable (hdm k))
    have himg : (fun w => a * φ w) '' B = A ∩ disjointed C k := by
      refine Set.Subset.antisymm (by rintro _ ⟨w, hw, rfl⟩; exact hw.2) fun x hx => ?_
      obtain ⟨z, hz, rfl⟩ := disjointed_subset C k hx.2
      obtain ⟨w, hw, rfl⟩ := hV hz
      exact ⟨w, ⟨hw, hx⟩, rfl⟩
    have himg' : (fun z => h * z) ⁻¹' (A ∩ disjointed C k) =
        (fun w => h⁻¹ * a * φ w) '' B := by
      rw [← image_mul_left', ← himg, ← image_comp]
      exact image_congr fun w _ => by simp [mul_assoc]
    rw [himg', ← himg, hν _ B inter_subset_left hBm, hν _ B inter_subset_left hBm]
  obtain ⟨V', hV'⟩ : ∃ V' : NNReal, ν = (V' : ℝ≥0∞) • μ :=
    ⟨_, Measure.isMulLeftInvariant_eq_smul ν μ⟩
  suffices hVc : (V' : ℝ) * c.toReal = 1 by
    rw [hV']
    congr 1
    refine ENNReal.eq_inv_of_mul_eq_one_left ?_
    rw [← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), hVc, ENNReal.ofReal_one]
  have hcont : ContinuousAt (fun w => K w - (V' : ℝ) * c.toReal * j w) 0 :=
    (hKc.continuousAt (Metric.ball_mem_nhds _ hr)).sub (continuousAt_const.mul hj.continuousAt)
  have hKi : IntegrableOn K W := IntegrableOn.of_bound measure_ball_lt_top
    (hKc.aestronglyMeasurable Metric.isOpen_ball.measurableSet) 2
    ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun w hw => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hKb w hw).1]; exact (hKb w hw).2)
  have hji : IntegrableOn j W :=
    (hj.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      Metric.ball_subset_closedBall
  have hzero := eq_zero_of_forall_setIntegral_ball volume hcont hr
    (hKi.sub (hji.const_mul _)) fun s hs hsr => ?_
  · rw [hK0, hj0, mul_one, sub_eq_zero] at hzero
    exact hzero.symm
  set B := Metric.ball (0 : ι → ℝ) s
  have hBW : B ⊆ W := Metric.ball_subset_ball hsr.le
  have hBU : B ⊆ U₀ := hBW.trans hWU
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have h₁ : ν (φ '' B) = ∫⁻ w in B, ENNReal.ofReal (K w) := by simpa using hν 1 B hBW hBm
  have himgm : MeasurableSet (φ '' B) :=
    hBm.image_of_continuousOn_injOn hφc.continuousOn (hinj.mono hBU)
  have h₂ : μ (φ '' B) = c * ∫⁻ w in B, ENNReal.ofReal (j w) := by
    have hpre : φ ⁻¹' (φ '' B) ∩ U₀ = B := Set.Subset.antisymm
      (fun w ⟨⟨w', hw', he⟩, hw⟩ => hinj (hBU hw') hw he ▸ hw')
      fun w hw => ⟨mem_image_of_mem _ hw, hBU hw⟩
    rw [← inter_eq_left.2 (image_mono hBU), ← Measure.restrict_apply himgm, hμ,
      Measure.smul_apply, smul_eq_mul, Measure.map_apply hφc.measurable himgm,
      withDensity_apply _ (hφc.measurable himgm), Measure.restrict_restrict (hφc.measurable himgm),
      hpre]
  rw [hV', Measure.smul_apply, smul_eq_mul, h₂] at h₁
  have h₃ := congrArg ENNReal.toReal h₁
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ← integral_eq_lintegral_of_nonneg_ae (.of_forall hjnn) hj.aestronglyMeasurable,
    ← integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_mem hBm).mono fun w hw => (hKb w (hBW hw)).1)
      (hKc.mono hBW |>.aestronglyMeasurable hBm)] at h₃
  rw [integral_sub (hKi.mono_set hBW) ((hji.mono_set hBW).const_mul _), integral_const_mul, ← h₃]
  ring

end WittenVolume
