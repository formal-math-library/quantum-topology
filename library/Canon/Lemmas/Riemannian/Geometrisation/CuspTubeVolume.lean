/-
The volume of a tube that replaces a cusp.
-/
import Canon.Lemmas.Hyperbolic.LatticeArea
import Canon.Lemmas.Riemannian.Geometrisation.CuspTube
import Canon.Lemmas.Riemannian.VolumePullback
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The volume of a tube against that of a cusp

* `Riemannian.volume_fermiAxis`: the axis of Fermi coordinates is a null set.
* `Riemannian.lintegral_gramDensity_warpedMetric`: the volume of a product of radii and a domain
  of the plane for a warped metric.
* `Riemannian.exists_lattice_fundamental_set`: a fundamental domain of a lattice of the plane of
  the last two coordinates.
* `Hyperbolic.volume_coreCircle_eq_zero`: the axis of a tube is a null set.
* `Hyperbolic.CuspTube.lintegral_metric_lt`: a tube has less volume than the part of height above
  `2` of the cusp it replaces.
-/

open Set MeasureTheory Riemannian Hyperbolic
open scoped ENNReal

noncomputable section

namespace Riemannian

/-- The axis of Fermi coordinates is a null set in horospherical coordinates. -/
theorem volume_fermiAxis : MeasureTheory.volume
    {y : E3 | (Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y)).1 = 0} = 0 := by
  refine measure_mono_null (t := (coord (1 : Fin 3)).ker) (fun y hy => ?_)
    (Measure.addHaar_submodule _ _ fun htop => ?_)
  · show y 1 = 0
    have e : UpperHalfSpace.horo.symm y =
        ConeModel.fermi ((0 : ℂ), (Tube.fermiHomeomorph.symm
          (UpperHalfSpace.horo.symm y)).2) := by
      rw [← Tube.fermiHomeomorph_apply, ← show (Tube.fermiHomeomorph.symm
        (UpperHalfSpace.horo.symm y)).1 = 0 from hy, Prod.mk.eta, Homeomorph.apply_symm_apply]
    have e' := congrArg (fun p : UpperHalfSpace => p.z.re) e
    rw [UpperHalfSpace.horo_symm_apply] at e'
    simpa [Tube.fermi_z] using e'
  · have := (Submodule.eq_top_iff'.1 htop) (EuclideanSpace.single 1 1)
    simp at this

/-- The volume density of a warped metric. -/
theorem gramDensity_warpedMetric (f h : ℝ → ℝ) (y : E3) :
    gramDensity (warpedMetric f h y) = ENNReal.ofReal |f (y 0) * h (y 0)| := by
  rw [gramDensity, Matrix.det_fin_three, ← Real.sqrt_sq_eq_abs]
  simp only [Matrix.of_apply, warpedMetric_apply]
  congr 2
  simp
  ring

/-- Euclidean space as the product of the line of radii and the plane keeps the volume. -/
theorem exists_measurePreserving_radius_plane :
    ∃ ψ : E3 ≃ᵐ ℝ × ℂ, MeasurePreserving ψ volume volume ∧
      ∀ z : E3, ψ z = (z 0, (⟨z 1, z 2⟩ : ℂ)) := by
  refine ⟨(MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr Complex.measurableEquivPi.symm)),
    (PiLp.volume_preserving_ofLp (Fin 3)).trans
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
        ((MeasurePreserving.id _).prod (Complex.volume_preserving_equiv_pi.symm _))),
    fun z => Prod.ext ?_ (Complex.ext ?_ ?_)⟩ <;>
    simp [MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr] <;> rfl

/-- The volume of a product of a set of radii and a domain of the plane, for a warped metric. -/
theorem lintegral_gramDensity_warpedMetric {f h : ℝ → ℝ} (hf : Measurable f) (hh : Measurable h)
    {I : Set ℝ} (hI : MeasurableSet I) {A : Set ℂ} (hA : MeasurableSet A) :
    MeasurableSet {z : E3 | z 0 ∈ I ∧ (⟨z 1, z 2⟩ : ℂ) ∈ A} ∧
      ∫⁻ z in {z : E3 | z 0 ∈ I ∧ (⟨z 1, z 2⟩ : ℂ) ∈ A}, gramDensity (warpedMetric f h z) =
        (∫⁻ r in I, ENNReal.ofReal |f r * h r|) * volume A := by
  obtain ⟨ψ, hψm, hψ⟩ := exists_measurePreserving_radius_plane
  have e : {z : E3 | z 0 ∈ I ∧ (⟨z 1, z 2⟩ : ℂ) ∈ A} = ψ ⁻¹' (I ×ˢ A) := by
    ext z
    simp [hψ]
  refine ⟨e ▸ ψ.measurable (hI.prod hA), ?_⟩
  rw [e]
  have hd : ∀ z : E3, gramDensity (warpedMetric f h z) =
      ENNReal.ofReal |f (ψ z).1 * h (ψ z).1| := fun z => by
    rw [gramDensity_warpedMetric, hψ]
  simp only [hd]
  rw [hψm.setLIntegral_comp_preimage_emb ψ.measurableEmbedding
    (fun q : ℝ × ℂ => ENNReal.ofReal |f q.1 * h q.1|) (I ×ˢ A), Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  have := lintegral_prod_mul (μ := volume.restrict I) (ν := volume.restrict A)
    (f := fun r => ENNReal.ofReal |f r * h r|) (g := fun _ => (1 : ℝ≥0∞))
    (by fun_prop) (by fun_prop)
  simpa using this

/-- A fundamental domain of the lattice spanned by `(w, 0)` and `(τ, h)`. -/
theorem exists_lattice_fundamental_set {w τ h : ℝ} (hw : 0 < w) (hh : h ≠ 0) :
    ∃ A : Set ℂ, MeasurableSet A ∧ volume A = ENNReal.ofReal (w * |h|) ∧
      (∀ z : E3, ∃ m n : ℤ, (⟨z 1 + m * w + n * τ, z 2 + n * h⟩ : ℂ) ∈ A) ∧
      ∀ (z z' : E3) (m n : ℤ), (⟨z 1, z 2⟩ : ℂ) ∈ A → (⟨z' 1, z' 2⟩ : ℂ) ∈ A →
        z' 1 = z 1 + m * w + n * τ → z' 2 = z 2 + n * h → z' 1 = z 1 ∧ z' 2 = z 2 := by
  have hli : LinearIndependent ℝ ![(w : ℂ), (⟨τ, h⟩ : ℂ)] := by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h1 := congrArg Complex.re hab
    have h2 := congrArg Complex.im hab
    simp [hh] at h2
    subst h2
    simpa [hw.ne'] using h1
  have e : ∀ (z : E3) (m n : ℤ), (⟨z 1, z 2⟩ : ℂ) + ((m : ℂ) * (w : ℂ) + (n : ℂ) * ⟨τ, h⟩) =
      ⟨z 1 + m * w + n * τ, z 2 + n * h⟩ := fun z m n => by
    apply Complex.ext
    · simp
      ring
    · simp
  obtain ⟨A, hA, hvol, hex, huniq⟩ :=
    Complex.exists_measurableSet_volume_eq_of_linearIndependent hli
  refine ⟨A, hA, ?_, fun z => ?_, fun z z' m n hz hz' h1 h2 => ?_⟩
  · rw [hvol]
    congr 1
    simp [abs_of_pos hw]
  · obtain ⟨m, n, hmn⟩ := hex ⟨z 1, z 2⟩
    exact ⟨m, n, e z m n ▸ hmn⟩
  · obtain ⟨rfl, rfl⟩ := huniq _ hz m n (by rw [e, ← h1, ← h2]; exact hz')
    simp only [Int.cast_zero, zero_mul, add_zero] at h1 h2
    exact ⟨h1, h2⟩

end Riemannian

namespace Hyperbolic

/-- In horospherical coordinates the axis of a tube is a null set. -/
theorem volume_coreCircle_eq_zero :
    MeasureTheory.volume
      {y : E3 | (Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y)).1 = 0} = 0 := by
  refine measure_mono_null (t := (coord (1 : Fin 3)).ker) (fun y hy => ?_)
    (Measure.addHaar_submodule _ _ fun htop => ?_)
  · show y 1 = 0
    have e : UpperHalfSpace.horo.symm y =
        ConeModel.fermi ((0 : ℂ), (Tube.fermiHomeomorph.symm
          (UpperHalfSpace.horo.symm y)).2) := by
      rw [← Tube.fermiHomeomorph_apply, ← show (Tube.fermiHomeomorph.symm
        (UpperHalfSpace.horo.symm y)).1 = 0 from hy, Prod.mk.eta,
        Homeomorph.apply_symm_apply]
    have e' := congrArg (fun p : UpperHalfSpace => p.z.re) e
    rw [UpperHalfSpace.horo_symm_apply] at e'
    simpa [Tube.fermi_z] using e'
  · have := (Submodule.eq_top_iff'.1 htop) (EuclideanSpace.single 1 1)
    simp at this

/-- The volume density of the cusp from height `2` on. -/
theorem lintegral_exp_cusp :
    ∫⁻ r in Iio (-Real.log 2), ENNReal.ofReal |Real.exp r * Real.exp r| =
      ENNReal.ofReal (1 / 8) := by
  have e : ∀ r, |Real.exp r * Real.exp r| = Real.exp (2 * r) := fun r => by
    rw [abs_of_pos (by positivity), ← Real.exp_add, two_mul]
  simp only [e]
  rw [setLIntegral_congr Iio_ae_eq_Iic,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic two_pos _)
      (Filter.Eventually.of_forall fun r => (Real.exp_pos _).le),
    integral_exp_mul_Iic two_pos, show 2 * -Real.log 2 = -Real.log 2 + -Real.log 2 by ring,
    Real.exp_add, Real.exp_neg, Real.exp_log two_pos]
  norm_num

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {C : S.CuspChart}

/-- **A tube has less volume than its cusp.** Here `a` is the area of a period parallelogram of
the cusp and `stretch * a` that of one of the tube. -/
theorem CuspTube.lintegral_metric_lt (T : CuspTube C) {a : ℝ} (ha : 0 < a) {A A' : Set ℂ}
    (hA : MeasurableSet A) (hA' : MeasurableSet A') (hvA : volume A = ENNReal.ofReal a)
    (hvA' : volume A' = ENNReal.ofReal (T.stretch * a)) :
    ∫⁻ z in {z : E3 | z 0 ∈ Ioc 0 T.seam ∧ (⟨z 1, z 2⟩ : ℂ) ∈ A'}, gramDensity (T.metric z) <
      ∫⁻ z in {z : E3 | z 0 ∈ Iio (-Real.log 2) ∧ (⟨z 1, z 2⟩ : ℂ) ∈ A},
        gramDensity (warpedMetric Real.exp Real.exp z) := by
  have hc := C.scale_pos
  have hFm : Measurable fun r => C.scale * T.F r :=
    (continuous_const.mul T.contDiff_F.continuous).measurable
  have hHm : Measurable fun r => C.scale * T.H r :=
    (continuous_const.mul T.contDiff_H.continuous).measurable
  rw [CuspTube.metric, (lintegral_gramDensity_warpedMetric hFm hHm measurableSet_Ioc hA').2,
    (lintegral_gramDensity_warpedMetric Real.measurable_exp Real.measurable_exp measurableSet_Iio
      hA).2, lintegral_exp_cusp, hvA, hvA']
  have h1 : ∫⁻ r in Ioc 0 T.seam, ENNReal.ofReal |C.scale * T.F r * (C.scale * T.H r)| =
      ENNReal.ofReal (C.scale ^ 2 * ∫ r in (0 : ℝ)..T.seam, T.F r * T.H r) := by
    have hi : IntegrableOn (fun r => C.scale ^ 2 * (T.F r * T.H r)) (Ioc 0 T.seam) :=
      ((continuous_const.mul (T.contDiff_F.continuous.mul
        T.contDiff_H.continuous)).continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Ioc_subset_Icc_self
    rw [intervalIntegral.integral_of_le T.seam_pos.le, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal hi
        ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun r hr =>
          mul_nonneg (sq_nonneg _) (mul_pos (T.F_pos r hr.1) (T.H_pos r)).le))]
    refine setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    show ENNReal.ofReal |C.scale * T.F r * (C.scale * T.H r)| = _
    rw [abs_of_pos (mul_pos (mul_pos hc (T.F_pos r hr.1)) (mul_pos hc (T.H_pos r)))]
    congr 1
    ring
  rw [h1, ← ENNReal.ofReal_mul' (mul_nonneg T.stretch_pos.le ha.le),
    ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  calc C.scale ^ 2 * (∫ r in (0 : ℝ)..T.seam, T.F r * T.H r) * (T.stretch * a)
      = C.scale ^ 2 * T.stretch * (∫ r in (0 : ℝ)..T.seam, T.F r * T.H r) * a := by ring
    _ < 1 / 8 * a := mul_lt_mul_of_pos_right T.integral_lt ha

end Hyperbolic
