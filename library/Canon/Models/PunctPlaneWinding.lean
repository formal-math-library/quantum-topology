import Canon.Models.FirstHomology
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Instances.AddCircle.Real

noncomputable section

namespace PunctPlaneWinding

open Bundle FirstHomology
open scoped Manifold ContDiff

/-- The punctured plane `ℂ ∖ {0}`, an open subset of `ℂ`. -/
def punctured : TopologicalSpace.Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- Multiplication by `i` on `ℂ`, as a real-linear map. -/
def mulI : ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℂ Complex.I

/-- Every chart of `ℂ ∖ {0}` is defined on the whole of it. -/
theorem mem_chart_source_punctured (x z : punctured) : z ∈ (chartAt ℂ x).source := by
  rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source, chartAt_self_eq]
  trivial

/-- The tangent coordinate changes of `ℂ ∖ {0}` are the identity: its charts are restrictions of
the identity of `ℂ`. -/
theorem tangentCoordChange_eq_one (x y z : punctured) :
    tangentCoordChange 𝓘(ℝ, ℂ) x y z = 1 := by
  rw [tangentCoordChange_def, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  have h : (extChartAt 𝓘(ℝ, ℂ) y ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) =ᶠ[nhds (extChartAt 𝓘(ℝ, ℂ) x z)]
      id := by
    filter_upwards [extChartAt_target_mem_nhds' (I := 𝓘(ℝ, ℂ)) (x := x) (y := z)
      ((extChartAt 𝓘(ℝ, ℂ) x).map_source
        (by rw [extChartAt_source]; exact mem_chart_source_punctured x z))] with p hp
    exact (extChartAt 𝓘(ℝ, ℂ) x).right_inv hp
  rw [h.fderiv_eq, fderiv_id]
  rfl

/-- The constant section `x ↦ i` of the endomorphism bundle of the tangent bundle of `ℂ ∖ {0}` is
smooth. -/
theorem contMDiff_mulI : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] ℂ)) ∞
    (fun x : punctured => TotalSpace.mk' (ℂ →L[ℝ] ℂ)
      (E := fun x : punctured => TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x) x
      (mulI : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x)) := by
  intro x
  refine (contMDiffAt_section (E := fun x : punctured =>
    TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x) (s := fun x =>
      (mulI : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x)) x).2 ?_
  convert! contMDiffAt_const (c := mulI)
  ext v
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
  rename_i y
  have hy : y ∈ (chartAt ℂ x).source := mem_chart_source_punctured x y
  change (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x).continuousLinearMapAt ℝ y
    (mulI ((trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x).symmL ℝ y v)) = mulI v
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy,
    TangentBundle.symmL_trivializationAt_eq_core hy]
  change tangentCoordChange 𝓘(ℝ, ℂ) y x y (mulI (tangentCoordChange 𝓘(ℝ, ℂ) x y y v)) = mulI v
  rw [tangentCoordChange_eq_one, tangentCoordChange_eq_one]
  rfl

/-- `i ∘ i = -1`. -/
theorem mulI_comp_mulI : mulI.comp mulI = -ContinuousLinearMap.id ℝ ℂ :=
  ContinuousLinearMap.ext fun v => by
    change Complex.I * (Complex.I * v) = -v
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]

/-- A point of `ℂ ∖ {0}` has positive norm. -/
theorem norm_pos (z : punctured) : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 z.2

/-- `z / ‖z‖` lies on the unit circle. -/
theorem ret_mem (z : punctured) :
    (‖(z : ℂ)‖⁻¹ : ℝ) • (z : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
    inv_mul_cancel₀ (norm_pos z).ne']

/-- The radial retraction `z ↦ z / ‖z‖` of `ℂ ∖ {0}` onto the unit circle. -/
def ret : C(punctured, Circle) :=
  ⟨fun z => ⟨(‖(z : ℂ)‖⁻¹ : ℝ) • (z : ℂ), ret_mem z⟩,
    ((Continuous.inv₀ (continuous_norm.comp continuous_subtype_val) fun z => (norm_pos z).ne').smul
      continuous_subtype_val).subtype_mk _⟩

/-- The unit circle inside `ℂ ∖ {0}`. -/
def incl : C(Circle, punctured) :=
  ⟨fun w => ⟨(w : ℂ), Circle.coe_ne_zero w⟩, by fun_prop⟩

/-- The retraction `ret` is the identity on the unit circle. -/
theorem ret_comp_incl : ret.comp incl = ContinuousMap.id Circle := by
  ext z
  change ((‖(z : ℂ)‖⁻¹ : ℝ) • (z : ℂ)) = z
  rw [Circle.norm_coe, inv_one, one_smul]

/-- The winding number mod 2, a homomorphism `H₁(ℂ ∖ {0}; ℤ) → ℤ/2`. -/
def windMod2 : H1 ℤ punctured →+ ZMod 2 :=
  (Int.castAddHom (ZMod 2)).comp
    ((circleDeg ℤ).toAddMonoidHom.comp (H1map ℤ ret).toAddMonoidHom)

/-- The winding number mod 2 of the unit circle is `1`. -/
theorem windMod2_circle : windMod2 (H1map ℤ incl (cls ℤ circPath)) = 1 := by
  have h : H1map ℤ ret (H1map ℤ incl (cls ℤ circPath)) = cls ℤ circPath := by
    rw [← LinearMap.comp_apply, ← H1map_comp, ret_comp_incl, H1map_id, LinearMap.id_apply]
  simp only [windMod2, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, h,
    circleDeg_circPath, Int.coe_castAddHom, Int.cast_one]

/-- The winding number mod 2 is a non-zero class. -/
theorem windMod2_ne_zero : windMod2 ≠ 0 := fun h => by
  have := windMod2_circle
  rw [h, AddMonoidHom.zero_apply] at this
  exact zero_ne_one this

/-- The map `y ↦ e^{2πi y₀}` from the 3-torus `(ℝ/ℤ)³` to `ℂ ∖ {0}`: the first coordinate. -/
def endMap : C(Fin 3 → UnitAddCircle, punctured) :=
  ⟨fun y => ⟨((y 0).toCircle : ℂ), Circle.coe_ne_zero _⟩,
    Continuous.subtype_mk (f := fun y : Fin 3 → UnitAddCircle => ((y 0).toCircle : ℂ))
      (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (continuous_apply 0))) _⟩

/-- On the slice `y₀ = 0` the map `endMap` is constant, so it is zero on `H₁` of the slice. -/
theorem H1map_endMap_slice :
    H1map ℤ (endMap.comp ⟨Subtype.val, continuous_subtype_val⟩ :
      C({y : Fin 3 → UnitAddCircle | y 0 = 0}, punctured)) = 0 := by
  have : (endMap.comp ⟨Subtype.val, continuous_subtype_val⟩ :
      C({y : Fin 3 → UnitAddCircle | y 0 = 0}, punctured)) =
      ContinuousMap.const _ (endMap 0) := by
    ext y
    change ((y.1 0).toCircle : ℂ) = ((0 : UnitAddCircle).toCircle : ℂ)
    rw [y.2]
  rw [this, H1map_const]

/-- The loop `t ↦ (t, 0, 0)` of the 3-torus `(ℝ/ℤ)³` along its first circle factor. -/
def knotLoop : Path (0 : Fin 3 → UnitAddCircle) 0 where
  toFun t := Pi.single 0 ((t : ℝ) : UnitAddCircle)
  continuous_toFun := continuous_pi fun i => by
    by_cases h : i = 0
    · subst h
      simp only [Pi.single_eq_same]
      exact (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val
    · simpa [Pi.single_apply, h] using continuous_const
  source' := by simp
  target' := by simp [AddCircle.coe_period]

/-- The loop `knotLoop` lies on the circle `y₁ = y₂ = 0`. -/
theorem knotLoop_mem (t : unitInterval) :
    knotLoop t ∈ {y : Fin 3 → UnitAddCircle | y 1 = 0 ∧ y 2 = 0} := by
  simp [knotLoop]

/-- `endMap` sends the loop `knotLoop` once round the unit circle, so the winding number mod 2
of its image is `1`. -/
theorem windMod2_knotLoop : windMod2 (H1map ℤ endMap (cls ℤ knotLoop)) = 1 := by
  rw [H1map_cls' ℤ endMap knotLoop (circPath.map incl.continuous) fun t => ?_,
    ← H1map_cls, windMod2_circle]
  apply Subtype.ext
  change (((Pi.single 0 ((t : ℝ) : UnitAddCircle) : Fin 3 → UnitAddCircle) 0).toCircle : ℂ) =
    (Circle.exp (2 * Real.pi * t) : ℂ)
  rw [Pi.single_eq_same, AddCircle.toCircle_apply_mk, div_one]

end PunctPlaneWinding
