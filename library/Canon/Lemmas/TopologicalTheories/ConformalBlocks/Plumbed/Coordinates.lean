/-
Complex structures given by coordinates, and coordinates along a smooth path of curves.
-/
import Canon.TopologicalTheories.ConformalBlocks.MarkedCurve
import Canon.TopologicalTheories.ConformalBlocks.Periods
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Paths.DilationPath
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Coordinates of curves

A function is holomorphic for a complex structure when its differential is a complex multiple of
that of a chart; a covering by smooth coordinates whose differentials are complex multiples of
each other gives a complex structure in which they are holomorphic.  Along a smooth path of
pointed curves the inverses of the coordinates at the points depend smoothly on time.

## Main results

* `FarTopology.ConformalBlocks.ComplexStructure.exists_of_coordinates`: the structure.
* `FarTopology.ConformalBlocks.PointedCurve.IsSmoothPath.eventually_coordInv`: the inverses.
-/

noncomputable section

open BordismB Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

variable {S : BordismB.ClosedOrientedManifold 2}

/-- A positive Jacobian preserves the orientation of the plane. -/
theorem preservesAt_plane_of_det_pos {F : ℂ → ℂ} {z : ℂ} {T : ℂ →L[ℝ] ℂ} (hT : HasFDerivAt F T z)
    (h : 0 < T.det) : planeOrientation.PreservesAt planeOrientation F z :=
  Orientation.preservesAt_of_det_mfderiv_pos (o := planeOrientation) (o₂ := planeOrientation)
    rfl rfl (D := T) (by rw [mfderiv_eq_fderiv, hT.fderiv]) h

/-- The conjugation has Jacobian `-1`. -/
theorem det_conjCLE_comp (T : ℂ →L[ℝ] ℂ) :
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp T).det = -T.det := by
  show LinearMap.det ((Complex.conjCLE : ℂ →L[ℝ] ℂ).toLinearMap.comp T.toLinearMap) = _
  rw [LinearMap.det_comp]
  have e : LinearMap.det (Complex.conjCLE : ℂ →L[ℝ] ℂ).toLinearMap = -1 := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
  rw [e, neg_one_mul]

/-- A multiplication by a nonzero complex number after a map which preserves the orientation
preserves it. -/
theorem preservesAt_of_eq_mul {f g : S.carrier → ℂ} {y : S.carrier}
    (hf : S.orientation.PreservesAt planeOrientation f y)
    (hfd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) f y) {a : ℂ} (ha : a ≠ 0)
    (h : ∀ v, coordinateDifferential g y v = a * coordinateDifferential f y v) :
    S.orientation.PreservesAt planeOrientation g y := by
  let M : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ a
  have hM : ∀ z, HasFDerivAt (fun w => a * w) M z := fun z => M.hasFDerivAt
  have hd : planeOrientation.PreservesAt planeOrientation (fun w => a * w) (f y) :=
    Orientation.preservesAt_of_det_mfderiv_pos (o := planeOrientation) (o₂ := planeOrientation)
      rfl rfl (D := M) (by rw [mfderiv_eq_fderiv, (hM _).fderiv]) (by
        rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
        simpa [M, LinearMap.toMatrix_apply, Complex.normSq_apply] using Complex.normSq_pos.2 ha)
  have hc := Orientation.preservesAt_iff_carriesOrientation.1
    (hd.comp hf ((hM _).differentiableAt.mdifferentiableAt) hfd)
  refine Orientation.preservesAt_iff_carriesOrientation.2 ?_
  have e : (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) g y : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) =
      mfderiv (𝓡 2) 𝓘(ℝ, ℂ) ((fun w => a * w) ∘ f) y := by
    rw [mfderiv_comp y (hM _).differentiableAt.mdifferentiableAt hfd, mfderiv_eq_fderiv,
      (hM _).fderiv]
    exact ContinuousLinearMap.ext h
  rw [e]
  exact hc

/-- The differential of a map which preserves the orientation is bijective. -/
theorem bijective_coordinateDifferential_of_preservesAt {f : S.carrier → ℂ} {y : S.carrier}
    (hf : S.orientation.PreservesAt planeOrientation f y) :
    Function.Bijective (coordinateDifferential f y) := by
  obtain ⟨A, hA, -⟩ := hf
  rw [show (coordinateDifferential f y : _ → ℂ) = A from funext fun v => (hA v).symm]
  exact A.bijective

/-- The inverse of a smooth coordinate with invertible differentials is smooth. -/
theorem contMDiffOn_symm_of_bijective {e : OpenPartialHomeomorph S.carrier ℂ}
    (he : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)
    (hd : ∀ y ∈ e.source, Function.Bijective (coordinateDifferential e y)) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ e.symm e.target := by
  intro z hz
  have hy : e.symm z ∈ e.source := e.map_target hz
  have hloc : IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ e (e.symm z) :=
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      ((e.open_source.eventually_mem hy).mono fun x hx =>
        he.contMDiffAt (e.open_source.mem_nhds hx)) (hd _ hy)
  have hc := hloc.localInverse_contMDiffAt
  rw [e.right_inv hz] at hc
  refine (hc.congr_of_eventuallyEq ?_).contMDiffWithinAt
  have h1 : hloc.localInverse z = e.symm z := by
    have h0 := hloc.localInverse_left_inv hloc.localInverse_mem_target
    rwa [e.right_inv hz] at h0
  have h2 := hloc.localInverse_eventuallyEq_right
  rw [e.right_inv hz] at h2
  filter_upwards [h2, hc.continuousAt.preimage_mem_nhds
    (by rw [h1]; exact e.open_source.mem_nhds hy)] with w hw hwU
  calc e.symm w = e.symm (e (hloc.localInverse w)) := by rw [show e _ = w from hw]
    _ = _ := e.left_inv hwU

namespace ComplexStructure

variable (C : ComplexStructure S)

/-- The differential of a holomorphic function is a complex multiple of that of a coordinate. -/
theorem exists_eq_mul_of_mdifferentiableAt {e : OpenPartialHomeomorph C.Curve ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.Curve) {y : S.carrier} (hy : y ∈ e.source)
    (hes : MDifferentiableAt (M := S.carrier) (𝓡 2) 𝓘(ℝ, ℂ) e y) {f : S.carrier → ℂ}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) f y) :
    ∃ a : ℂ, ∀ v, coordinateDifferential f y v =
      a * coordinateDifferential (X := S.carrier) e y v := by
  have hg : DifferentiableAt ℂ (f ∘ e.symm) (e y) := by
    refine mdifferentiableAt_iff_differentiableAt.1 ?_
    refine MDifferentiableAt.comp (I' := 𝓘(ℂ)) (M' := C.Curve) _ ?_
      (((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
        (e.open_target.mem_nhds (e.map_source hy))).mdifferentiableAt (by simp))
    rwa [e.left_inv hy]
  refine ⟨deriv (f ∘ e.symm) (e y), fun v => ?_⟩
  have hev : f =ᶠ[𝓝 (y : S.carrier)] (f ∘ e.symm) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hy] with x hx
    exact congrArg f (e.left_inv hx).symm
  rw [coordinateDifferential, hev.mfderiv_eq]
  exact DFunLike.congr_fun
    ((hg.hasDerivAt.complexToReal_fderiv.hasMFDerivAt).comp y hes.hasMFDerivAt).mfderiv v

/-- The coordinates of a curve are smooth and preserve the orientation. -/
theorem preservesAt_of_mem_maximalAtlas {e : OpenPartialHomeomorph C.Curve ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.Curve) {y : S.carrier} (hy : y ∈ e.source)
    (hes : MDifferentiableAt (M := S.carrier) (𝓡 2) 𝓘(ℝ, ℂ) e y) :
    S.orientation.PreservesAt planeOrientation (e : S.carrier → ℂ) y := by
  let χ := chartAt ℂ (M := C.Curve) y
  have hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.Curve :=
    IsManifold.chart_mem_maximalAtlas (M := C.Curve) y
  have hyχ : y ∈ χ.source := mem_chart_source ℂ (M := C.Curve) y
  have hd : MDifferentiableAt (M := S.carrier) (𝓡 2) 𝓘(ℝ, ℂ) χ y :=
    ((C.contMDiffOn_chart χ (chart_mem_atlas ℂ (M := C.Curve) y)).contMDiffAt
      (χ.open_source.mem_nhds hyχ)).mdifferentiableAt (by simp)
  obtain ⟨a, ha⟩ := C.exists_eq_mul_of_mdifferentiableAt hχ hyχ hd
    (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hy))
      |>.mdifferentiableAt (by simp))
  obtain ⟨b, hb⟩ := C.exists_eq_mul_of_mdifferentiableAt he hy hes
    (mdifferentiableAt_atlas (chart_mem_atlas ℂ (M := C.Curve) y) hyχ)
  have hp := C.preservesAt_chart χ (chart_mem_atlas ℂ (M := C.Curve) y) y hyχ
  refine preservesAt_of_eq_mul hp hd (fun h0 => ?_) ha
  obtain ⟨v, hv⟩ := (bijective_coordinateDifferential_of_preservesAt hp).2 1
  exact one_ne_zero (hv.symm.trans ((hb v).trans (by simp [ha v, h0])))

/-- A smooth function whose differential is a complex multiple of that of a coordinate is
holomorphic there. -/
theorem mdifferentiableAt_of_eq_mul {e : OpenPartialHomeomorph C.Curve ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.Curve) {y : S.carrier} (hy : y ∈ e.source)
    (hes : ContMDiffOn (M := S.carrier) (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source) {f : S.carrier → ℂ}
    (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) f y) {a : ℂ}
    (h : ∀ v, coordinateDifferential f y v = a * coordinateDifferential (X := S.carrier) e y v) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) f y := by
  let e' : OpenPartialHomeomorph S.carrier ℂ := e
  have hb : ∀ x ∈ e'.source, Function.Bijective (coordinateDifferential e' x) := fun x hx =>
    bijective_coordinateDifferential_of_preservesAt (C.preservesAt_of_mem_maximalAtlas he hx
      ((hes.contMDiffAt (e'.open_source.mem_nhds hx)).mdifferentiableAt (by simp)))
  have hs : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) e'.symm (e' y) :=
    ((contMDiffOn_symm_of_bijective hes hb).contMDiffAt
      (e'.open_target.mem_nhds (e'.map_source hy))).mdifferentiableAt (by simp)
  have hr : DifferentiableAt ℝ (f ∘ e'.symm) (e' y) :=
    mdifferentiableAt_iff_differentiableAt.1
      (MDifferentiableAt.comp _ (by rwa [e'.left_inv hy]) hs)
  have hev : f =ᶠ[𝓝 (y : S.carrier)] (f ∘ e'.symm) ∘ e' := by
    filter_upwards [e'.open_source.mem_nhds hy] with x hx
    exact congrArg f (e'.left_inv hx).symm
  have key : ∀ w, fderiv ℝ (f ∘ e'.symm) (e' y) w = a * w := fun w => by
    obtain ⟨v, rfl⟩ := (hb y hy).2 w
    refine Eq.trans ?_ (h v)
    conv_rhs => rw [coordinateDifferential, hev.mfderiv_eq]
    exact (DFunLike.congr_fun (hr.hasFDerivAt.hasMFDerivAt.comp y
      ((hes.contMDiffAt (e'.open_source.mem_nhds hy)).mdifferentiableAt
        (by simp)).hasMFDerivAt).mfderiv v).symm
  have hC : DifferentiableAt ℂ (f ∘ e'.symm) (e' y) :=
    differentiableAt_complex_iff_differentiableAt_real.2 ⟨hr, by
      rw [key, key, smul_eq_mul]; ring⟩
  refine (hC.mdifferentiableAt.comp (I' := 𝓘(ℂ)) (M := C.Curve) y
    (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hy))
      |>.mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
  exact hev

/-- **A covering by compatible coordinates gives a complex structure** in which they are
holomorphic. -/
theorem exists_of_coordinates {ι : Type*} (U : ι → Set S.carrier) (f : ι → S.carrier → ℂ)
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ y, ∃ i, y ∈ U i)
    (hf : ∀ i, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (f i) (U i))
    (hp : ∀ i, ∀ y ∈ U i, S.orientation.PreservesAt planeOrientation (f i) y)
    (hcomp : ∀ i j, ∀ y ∈ U i, y ∈ U j →
      ∃ a : ℂ, ∀ v, coordinateDifferential (f j) y v = a * coordinateDifferential (f i) y v) :
    ∃ C : ComplexStructure S, ∀ i, C.IsHolomorphicOn (f i) (U i) := by
  let A : Set (OpenPartialHomeomorph S.carrier ℂ) := {e |
    ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source ∧
      (∀ y ∈ e.source, S.orientation.PreservesAt planeOrientation e y) ∧
      ∀ i, ∀ y ∈ e.source, y ∈ U i →
        ∃ a : ℂ, ∀ v, coordinateDifferential e y v = a * coordinateDifferential (f i) y v}
  have hA : ∀ y, ∃ e ∈ A, y ∈ e.source := by
    intro y
    obtain ⟨i, hi⟩ := hcov y
    have hloc : IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (f i) y :=
      isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
        (((hU i).eventually_mem hi).mono fun x hx => (hf i).contMDiffAt ((hU i).mem_nhds hx))
        (bijective_coordinateDifferential_of_preservesAt (hp i y hi))
    obtain ⟨Φ, hyΦ, hΦ⟩ := hloc
    let e := Φ.toOpenPartialHomeomorph.restrOpen (U i) (hU i)
    have hev : ∀ x ∈ e.source, (e : S.carrier → ℂ) =ᶠ[𝓝 x] f i := fun x hx => by
      filter_upwards [e.open_source.mem_nhds hx] with z hz
      exact (hΦ hz.1).symm
    refine ⟨e, ⟨fun x hx => (((hf i).contMDiffAt ((hU i).mem_nhds hx.2)).congr_of_eventuallyEq
      (hev x hx)).contMDiffWithinAt,
      fun x hx => (hp i x hx.2).congr_of_eventuallyEq (hev x hx).symm,
      fun j x hx hxj => ?_⟩, hyΦ, hi⟩
    obtain ⟨a, ha⟩ := hcomp j i x hxj hx.2
    exact ⟨a, fun v => by rw [coordinateDifferential, (hev x hx).mfderiv_eq]; exact ha v⟩
  choose e heA hey using hA
  let cs : ChartedSpace ℂ S.carrier :=
    { atlas := A
      chartAt := e
      mem_chart_source := hey
      chart_mem_atlas := heA }
  have hman : @IsManifold ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) ω S.carrier _ cs := by
    refine isManifold_of_contDiffOn _ _ _ fun e₁ e₂ h₁ h₂ => ?_
    have hd : DifferentiableOn ℂ (e₂ ∘ e₁.symm) (e₁.symm.trans e₂).source := by
      rintro z ⟨hz₁, hz₂⟩
      have hy₁ : e₁.symm z ∈ e₁.source := e₁.map_target hz₁
      obtain ⟨i, hi⟩ := hcov (e₁.symm z)
      obtain ⟨a, ha⟩ := h₁.2.2 i _ hy₁ hi
      obtain ⟨b, hb⟩ := h₂.2.2 i _ hz₂ hi
      have hb₁ := fun x hx => bijective_coordinateDifferential_of_preservesAt (h₁.2.1 x hx)
      have hs : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) e₁.symm z :=
        ((contMDiffOn_symm_of_bijective h₁.1 hb₁).contMDiffAt
          (e₁.open_target.mem_nhds hz₁)).mdifferentiableAt (by simp)
      have hr : DifferentiableAt ℝ (e₂ ∘ e₁.symm) z :=
        mdifferentiableAt_iff_differentiableAt.1 (((h₂.1.contMDiffAt
          (e₂.open_source.mem_nhds hz₂)).mdifferentiableAt (by simp)).comp z hs)
      have hev : (e₂ : S.carrier → ℂ) =ᶠ[𝓝 (e₁.symm z)] (e₂ ∘ e₁.symm) ∘ e₁ := by
        filter_upwards [e₁.open_source.mem_nhds hy₁] with x hx
        exact congrArg e₂ (e₁.left_inv hx).symm
      have hz' : e₁ (e₁.symm z) = z := e₁.right_inv hz₁
      have hr' : DifferentiableAt ℝ (e₂ ∘ e₁.symm) (e₁ (e₁.symm z)) := by rwa [hz']
      have key : ∀ w, a * fderiv ℝ (e₂ ∘ e₁.symm) z w = b * w := fun w => by
        obtain ⟨v, rfl⟩ := (hb₁ _ hy₁).2 w
        have e' : coordinateDifferential e₂ (e₁.symm z) v =
            fderiv ℝ (e₂ ∘ e₁.symm) z (coordinateDifferential e₁ (e₁.symm z) v) := by
          conv_lhs => rw [coordinateDifferential, hev.mfderiv_eq]
          refine (DFunLike.congr_fun (hr'.hasFDerivAt.hasMFDerivAt.comp _
            ((h₁.1.contMDiffAt (e₁.open_source.mem_nhds hy₁)).mdifferentiableAt
              (by simp)).hasMFDerivAt).mfderiv v).trans ?_
          rw [hz']
          rfl
        rw [← e', show coordinateDifferential e₂ (e₁.symm z) v =
          b * coordinateDifferential (f i) (e₁.symm z) v from hb v, ha]
        ring
      have ha0 : a ≠ 0 := fun h0 => by
        obtain ⟨v, hv⟩ := (hb₁ _ hy₁).2 1
        exact one_ne_zero (hv.symm.trans (by rw [ha, h0, zero_mul]))
      refine (differentiableAt_complex_iff_differentiableAt_real.2
        ⟨hr, mul_left_cancel₀ ha0 ?_⟩).differentiableWithinAt
      rw [key, smul_eq_mul, mul_left_comm, key]
      ring
    simpa using (hd.analyticOnNhd (e₁.symm.trans e₂).open_source).contDiffOn (n := ω)
      (e₁.symm.trans e₂).open_source.uniqueDiffOn
  let C : ComplexStructure S :=
    { chartedSpace := cs
      isRiemannSurface := { toIsManifold := hman, toT2Space := inferInstance }
      contMDiffOn_chart := fun e he => he.1
      preservesAt_chart := fun e he => he.2.1 }
  refine ⟨C, fun i y hy => ?_⟩
  obtain ⟨a, ha⟩ := (heA y).2.2 i y (hey y) hy
  have ha0 : a ≠ 0 := fun h0 => by
    obtain ⟨v, hv⟩ :=
      (bijective_coordinateDifferential_of_preservesAt ((heA y).2.1 y (hey y))).2 1
    exact one_ne_zero (hv.symm.trans (by rw [ha, h0, zero_mul]))
  exact C.mdifferentiableAt_of_eq_mul (IsManifold.chart_mem_maximalAtlas (M := C.Curve) y) (hey y)
    (heA y).1 (((hf i).contMDiffAt ((hU i).mem_nhds hy)).mdifferentiableAt (by simp)) (a := a⁻¹)
    fun v => by
      change _ = a⁻¹ * coordinateDifferential (e y) y v
      rw [ha v, inv_mul_cancel_left₀ ha0]

end ComplexStructure

end FarTopology.ConformalBlocks

end
