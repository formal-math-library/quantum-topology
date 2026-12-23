/-
Planar coordinates of a surface that are positive for an orientation of its thickening.
-/
import Canon.Skein.Stated.Basic
import Mathlib.LinearAlgebra.Complex.Determinant
import Canon.Skein.Surface.ThickenedOrientation
import Canon.Lemmas.Manifold.Orientation.OfManifoldOrientation

/-!
# Positive planar coordinates

An orientation `o` of `F × [-1,1]` orients the surface `F`: a linear identification `C` of the
model plane with `ℂ` is positive at `y` when `C⁻¹` followed by the upward vertical carries the
standard orientation of `ℝ³` to `o` at `(y, 0)`.  Every point has such an identification, and the
changes of coordinates between the positive coordinates of nearby points have positive
determinant.

## Main results

* `SkeinFrame.exists_isPositiveFrame`: positive planar coordinates exist at every point.
* `SkeinFrame.eventually_det_change_pos`: nearby positive coordinates differ by a positive change.
-/

noncomputable section

open Set Topology Module
open scoped Manifold ContDiff

namespace SkeinFrame

/-- `ℝ³` as `ℂ × ℝ`. -/
def flatEquiv : (ℝ × ℝ × ℝ) ≃L[ℝ] ℂ × ℝ :=
  ((ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm).trans
    (Complex.equivRealProdCLM.symm.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))

/-- The value of `flatEquiv`. -/
theorem flatEquiv_apply (v : ℝ × ℝ × ℝ) : flatEquiv v = ((⟨v.1, v.2.1⟩ : ℂ), v.2.2) := by
  refine Prod.ext ?_ rfl
  exact Complex.equivRealProdCLM.symm_apply_eq.2 rfl

/-- The determinant of a product map read on `ℝ³`. -/
theorem det_conj_flatEquiv (N : ℂ →ₗ[ℝ] ℂ) (d : ℝ →ₗ[ℝ] ℝ) :
    LinearMap.det ((flatEquiv.toLinearEquiv.symm : (ℂ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) ∘ₗ N.prodMap d ∘ₗ
      (flatEquiv.toLinearEquiv : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℂ × ℝ)) = LinearMap.det N * LinearMap.det d := by
  rw [← LinearMap.det_prodMap]
  exact LinearMap.det_conj (N.prodMap d) flatEquiv.toLinearEquiv.symm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝₀ : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [FiniteDimensional ℝ E] [IsManifold 𝓝₀ ∞ F] [Fact (Module.finrank ℝ E = 2)]

/-- A planar identification followed by the upward vertical, as a map of `ℝ³`. -/
def spaceEquiv (C : E ≃L[ℝ] ℂ) : (ℝ × ℝ × ℝ) ≃L[ℝ] E × EuclideanSpace ℝ (Fin 1) :=
  flatEquiv.trans (C.symm.prodCongr ThickenedOrientation.toE)

/-- The height zero. -/
def zeroHeight : Icc (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩

/-- `C` is a positive planar identification at `y` for the orientation `o` of the thickening. -/
def IsPositiveFrame (o : ManifoldOrientation (𝓝₀.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)) (y : F)
    (C : E ≃L[ℝ] ℂ) : Prop :=
  Orientation.map (Fin 3) (spaceEquiv C).toLinearEquiv Canon.Skein.StandardBall.orientation =
    Orientation.reindex ℝ (E × EuclideanSpace ℝ (Fin 1))
      (finCongr (Fact.out : Module.finrank ℝ (E × EuclideanSpace ℝ (Fin 1)) = 3))
      (o.toFun (y, zeroHeight))

variable (o : ManifoldOrientation (𝓝₀.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1))

omit [IsManifold 𝓝₀ ∞ F] in
/-- A positive planar identification exists at every point. -/
theorem exists_isPositiveFrame (y : F) : ∃ C : E ≃L[ℝ] ℂ, IsPositiveFrame o y C := by
  obtain ⟨ι⟩ : Nonempty (E ≃L[ℝ] ℂ) := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (by rw [(Fact.out : Module.finrank ℝ E = 2), Complex.finrank_real_complex])
  by_cases h : IsPositiveFrame o y ι
  · exact ⟨ι, h⟩
  refine ⟨ι.trans Complex.conjCLE, ?_⟩
  have h' := (Orientation.eq_or_eq_neg _ _ (by
    rw [Fintype.card_fin]
    exact (Fact.out : Module.finrank ℝ (E × EuclideanSpace ℝ (Fin 1)) = 3).symm)).resolve_left h
  let M : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ × ℝ :=
    (flatEquiv.toLinearEquiv.trans ((Complex.conjAe.toLinearEquiv).prodCongr
      (LinearEquiv.refl ℝ ℝ))).trans flatEquiv.toLinearEquiv.symm
  have hdet : LinearMap.det (M : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) < 0 := by
    have e : (M : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) =
        (flatEquiv.toLinearEquiv.symm : (ℂ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) ∘ₗ
          Complex.conjAe.toLinearEquiv.toLinearMap.prodMap LinearMap.id ∘ₗ
          (flatEquiv.toLinearEquiv : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℂ × ℝ) :=
      LinearMap.ext fun v => rfl
    rw [e, det_conj_flatEquiv, Complex.det_conjAe, LinearMap.det_id]
    norm_num
  have hM : Orientation.map (Fin 3) M Canon.Skein.StandardBall.orientation =
      -Canon.Skein.StandardBall.orientation :=
    (Orientation.map_eq_neg_iff_det_neg _ _ (by simp)).2 hdet
  have he : (spaceEquiv (ι.trans Complex.conjCLE)).toLinearEquiv =
      M.trans (spaceEquiv ι).toLinearEquiv := by
    refine LinearEquiv.ext fun v => ?_
    simp [spaceEquiv, M, flatEquiv_apply, ContinuousLinearEquiv.symm_apply_eq]
  show Orientation.map _ _ _ = _
  rw [he, ← ManifoldOrientation.orientation_map_map, hM]
  rw [Orientation.map_neg, h']
  exact neg_neg (G := Module.Ray ℝ ((E × EuclideanSpace ℝ (Fin 1)) [⋀^Fin 3]→ₗ[ℝ] ℝ)) _

/-- A positive planar identification at `y`. -/
def frame (y : F) : E ≃L[ℝ] ℂ := (exists_isPositiveFrame o y).choose

omit [IsManifold 𝓝₀ ∞ F] in
/-- The chosen identification is positive. -/
theorem isPositiveFrame_frame (y : F) : IsPositiveFrame o y (frame o y) :=
  (exists_isPositiveFrame o y).choose_spec

/-- The positive planar coordinate at `y`. -/
def coord (y : F) (x : F) : ℂ := frame o y (extChartAt 𝓝₀ y x)

omit [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 2)] in
/-- The derivative of the product chart at the height zero. -/
theorem hasMFDerivAt_extChartAt_zero {a y : F} (hy : y ∈ (chartAt H a).source) :
    HasMFDerivAt (𝓝₀.prod (𝓡∂ 1)) 𝓘(ℝ, E × EuclideanSpace ℝ (Fin 1))
      (extChartAt (𝓝₀.prod (𝓡∂ 1)) (a, zeroHeight)) (y, zeroHeight)
      ((show E →L[ℝ] E from mfderiv 𝓝₀ 𝓘(ℝ, E) (extChartAt 𝓝₀ a) y).prodMap
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))) := by
  refine ⟨continuousAt_extChartAt' (by
    rw [extChartAt_source, prodChartedSpace_chartAt]
    exact ⟨hy, mem_chart_source _ zeroHeight⟩), ?_⟩
  have h1 := ((mdifferentiableAt_extChartAt (I := 𝓝₀) hy).hasMFDerivAt).2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe] at h1
  have hr : MapsTo Prod.fst (range (𝓝₀.prod (𝓡∂ 1))) (range 𝓝₀) := by
    rw [ModelWithCorners.range_prod]
    exact fun v hv => hv.1
  let p := extChartAt (𝓝₀.prod (𝓡∂ 1)) (y, zeroHeight) (y, zeroHeight)
  have hp : p.1 = extChartAt 𝓝₀ y y := by simp [p]
  rw [← hp] at h1
  have h2 := (h1.comp p hasFDerivWithinAt_fst hr).prodMk
    (hasFDerivWithinAt_snd (𝕜 := ℝ) (p := p) (s := range (𝓝₀.prod (𝓡∂ 1))))
  suffices hev : writtenInExtChartAt (𝓝₀.prod (𝓡∂ 1)) 𝓘(ℝ, E × EuclideanSpace ℝ (Fin 1))
      (y, zeroHeight) (extChartAt (𝓝₀.prod (𝓡∂ 1)) (a, zeroHeight)) =ᶠ[𝓝[range
        (𝓝₀.prod (𝓡∂ 1))] p] fun x => (((id ∘ extChartAt 𝓝₀ a ∘ (extChartAt 𝓝₀ y).symm) ∘
          Prod.fst) x, x.2) from
    HasFDerivWithinAt.congr_of_eventuallyEq h2 hev
      (hev.eq_of_nhdsWithin (extChartAt_target_subset_range _ (mem_extChartAt_target _)))
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓝₀.prod (𝓡∂ 1)) (y, zeroHeight)]
    with v hv
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.comp_apply, id_eq, extChartAt_prod, PartialEquiv.prod_coe,
    PartialEquiv.prod_coe_symm, PartialEquiv.prod_target] at hv ⊢
  exact Prod.ext rfl ((extChartAt (𝓡∂ 1) zeroHeight).right_inv hv.2)

/-- The derivative of the change from the positive coordinate at `y` to that at `a`. -/
def change (a y : F) : ℂ →L[ℝ] ℂ :=
  ((frame o a : E →L[ℝ] ℂ).comp (show E →L[ℝ] E from mfderiv 𝓝₀ 𝓘(ℝ, E) (extChartAt 𝓝₀ a) y)).comp
    ((frame o y).symm : ℂ →L[ℝ] E)

/-- **Nearby positive coordinates differ by a positive change.** -/
theorem eventually_det_change_pos (a : F) : ∀ᶠ y in 𝓝 a, 0 < (change o a y).det := by
  have hev := ((Continuous.prodMk_left zeroHeight).continuousAt (x := a)).eventually
    (o.eventually_det_pos (a, zeroHeight))
  filter_upwards [hev, chart_source_mem_nhds H a] with y hdet hy
  have : Nonempty (Fin (finrank ℝ (E × EuclideanSpace ℝ (Fin 1)))) :=
    ⟨⟨0, by rw [(Fact.out : Module.finrank ℝ (E × EuclideanSpace ℝ (Fin 1)) = 3)]; norm_num⟩⟩
  let b := (finBasis ℝ (E × EuclideanSpace ℝ (Fin 1))).adjustToOrientation (o.toFun (a, zeroHeight))
  let b' := (finBasis ℝ (E × EuclideanSpace ℝ (Fin 1))).adjustToOrientation
    (o.toFun (y, zeroHeight))
  have hb : b.orientation = o.toFun (a, zeroHeight) := Basis.orientation_adjustToOrientation _ _
  have hb' : b'.orientation = o.toFun (y, zeroHeight) := Basis.orientation_adjustToOrientation _ _
  let A : E →L[ℝ] E := mfderiv 𝓝₀ 𝓘(ℝ, E) (extChartAt 𝓝₀ a) y
  let X : E × EuclideanSpace ℝ (Fin 1) →L[ℝ] E × EuclideanSpace ℝ (Fin 1) :=
    A.prodMap (ContinuousLinearMap.id ℝ _)
  have hpos : 0 < b.det fun i => X (b' i) := by
    have h := hdet b b' hb hb'
    rw [(hasMFDerivAt_extChartAt_zero hy).mfderiv] at h
    exact h
  have hbasis := (Module.Basis.is_basis_iff_det b).2 (Ne.isUnit hpos.ne')
  let c := Basis.mk hbasis.1 hbasis.2.ge
  let Y := b'.equiv c (Equiv.refl _)
  have hY : ∀ v, Y v = X v := by
    refine fun v => LinearMap.congr_fun (b'.ext (f₁ := Y.toLinearMap) (f₂ := X.toLinearMap)
      fun i => ?_) v
    simp [Y, c]
  have hor : Orientation.map _ Y (o.toFun (y, zeroHeight)) = o.toFun (a, zeroHeight) := by
    rw [← hb', ← Basis.orientation_map, ← hb, eq_comm, Basis.orientation_eq_iff_det_pos]
    have e : (⇑(b'.map Y) : _ → _) = fun i => X (b' i) := funext fun i => by
      rw [Basis.map_apply, hY]
    rwa [e]
  -- compare on the standard space
  let M : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ × ℝ :=
    ((spaceEquiv (frame o y)).toLinearEquiv.trans Y).trans
      (spaceEquiv (frame o a)).toLinearEquiv.symm
  have hM : Orientation.map (Fin 3) M Canon.Skein.StandardBall.orientation =
      Canon.Skein.StandardBall.orientation := by
    rw [← ManifoldOrientation.orientation_map_map, ← ManifoldOrientation.orientation_map_map,
      isPositiveFrame_frame o y, ← Manifold.Orientation.reindex_map_apply, hor,
      ← isPositiveFrame_frame o a, ManifoldOrientation.orientation_map_map,
      LinearEquiv.self_trans_symm, Orientation.map_refl]
    rfl
  have hMdet := (Orientation.map_eq_iff_det_pos _ _ (by simp)).1 hM
  have e : (M : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) =
      (flatEquiv.toLinearEquiv.symm : (ℂ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) ∘ₗ
        (change o a y).toLinearMap.prodMap LinearMap.id ∘ₗ
        (flatEquiv.toLinearEquiv : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℂ × ℝ) := by
    refine LinearMap.ext fun v => ?_
    show (spaceEquiv (frame o a)).symm (Y (spaceEquiv (frame o y) v)) = _
    rw [hY]
    simp only [spaceEquiv, X, A, change]
    simp
    exact ⟨rfl, ThickenedOrientation.toE.symm_apply_apply _⟩
  rw [e, det_conj_flatEquiv, LinearMap.det_id, mul_one] at hMdet
  exact hMdet

end SkeinFrame
