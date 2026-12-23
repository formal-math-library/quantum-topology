/-
The angular form under the reflection at a seam.
-/
import Canon.Lemmas.Manifold.Integral.Frame
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.AngularNaturality
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.Image
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# The reflection at a seam

Near a seam the reflection `r` of a glued manifold is covered by the reflection `R` of the target
in the hyperplane orthogonal to the normal.  With a radial bump and no translation the angular
form is invariant under `r` in the base and changes sign under `R` in the fibre: `r` reverses the
orientation and `R` reverses the orientation of every tangent plane.

## Main definitions

* `QuantisationTheory.BVBFV.normalReflection`: the reflection of the target.

## Main results

* `QuantisationTheory.BVBFV.exists_angular_invariant`: the two invariances.
-/

open MeasureTheory Module Set Function Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace
open BVBFV AngularForm

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n N : ℕ}

/-- The reflection in the hyperplane orthogonal to `ν`. -/
def normalReflection (ν : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
  (Submodule.span ℝ {ν}).reflection.trans (LinearIsometryEquiv.neg ℝ)

/-- For a unit vector it is `v ↦ v - 2 ⟪ν, v⟫ ν`. -/
theorem normalReflection_apply {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1)
    (v : EuclideanSpace ℝ (Fin N)) : normalReflection ν v = v - (2 * ⟪ν, v⟫) • ν := by
  show -((Submodule.span ℝ {ν}).reflection v) = _
  rw [Submodule.reflection_singleton_apply, hν]
  simp [mul_smul, two_smul]

/-- The differential after that of a map is the differential of the composite. -/
theorem mfderiv_comp_of_eventuallyEq {P : PolarisedManifold n} {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {r : P.M → P.M} {h h' : P.M → V} {y : P.M}
    (hh : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, V) h (r y))
    (hd : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r y) (hev : h ∘ r =ᶠ[𝓝 y] h')
    (S : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hS : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), S v = mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r y v)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, V) h (r y) (S v) = mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, V) h' y v := by
  rw [← hev.mfderiv_eq]
  exact (congrArg _ (hS v)).trans (DFunLike.congr_fun (mfderiv_comp y hh hd) v).symm

variable {P : PolarisedManifold n} {A : AngularForm.Data (𝓡∂ (n + 1)) P.M N}
  {es : P.M → EuclideanSpace ℝ (Fin N)} {t : P.M → ℝ} {ν : EuclideanSpace ℝ (Fin N)}
  {r : P.M → P.M} {W : Set P.M}
  (hW : SeamRegularisation.IsSeamFrame A es t ν W) (heW : ∀ x ∈ W, A.e x = es x + t x • ν)
  (hr : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ r W)
  (hrW : ∀ x ∈ W, r x ∈ W ∧ r (r x) = x ∧ es (r x) = es x ∧ t (r x) = -t x)

include hW heW in
/-- On the frame the differential of the immersion is intertwined with the reflection by an
involution of determinant `-1`. -/
theorem exists_frameReflection {y : P.M} (hy : y ∈ W) :
    ∃ T : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      LinearMap.det (T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))).toLinearMap = -1 ∧
      ∀ v, derivAt (𝓡∂ (n + 1)) A.e y (T v) =
        normalReflection ν (derivAt (𝓡∂ (n + 1)) A.e y v) := by
  set I := 𝓡∂ (n + 1)
  set dt : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := mvfderiv I t y
  set des : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N) := mvfderiv I es y
  have hts := hW.contMDiff_height.mdifferentiableAt (x := y) (by simp)
  have hess := hW.contMDiff_horizontal.mdifferentiableAt (x := y) (by simp)
  have hWn : W ∈ 𝓝 y := hW.isOpen.mem_nhds hy
  have hde : ∀ v, derivAt I A.e y v = des v + dt v • ν := fun v => by
    have hev : A.e =ᶠ[𝓝 y] es + fun x => t x • ν := eventually_of_mem hWn fun x hx => heW x hx
    show mvfderiv I A.e y v = _
    simp only [mvfderiv]
    rw [hev.mfderiv_eq]
    refine (DFunLike.congr_fun (mvfderiv_add (I := I) hess
      (hts.smul mdifferentiableAt_const)) v).trans ?_
    refine congrArg (fun b : EuclideanSpace ℝ (Fin N) => des v + b) ?_
    refine (DFunLike.congr_fun (mvfderiv_smul hts (mdifferentiableAt_const (c := ν))) v).trans ?_
    rw [mvfderiv_const]
    simp
    rfl
  have hort : ∀ v, ⟪ν, des v⟫ = 0 := fun v => by
    have hev : (innerSL ℝ ν) ∘ es =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
      eventually_of_mem hWn fun x hx => hW.inner_horizontal _ hx
    have h1 := mfderiv_comp y ((innerSL ℝ ν).contMDiff.mdifferentiableAt (n := ∞) (by simp)) hess
    rw [hev.mfderiv_eq, mfderiv_const, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h1
    exact (DFunLike.congr_fun h1 v).symm
  have hproj : ∀ v, ⟪ν, derivAt I A.e y v⟫ = dt v := fun v => by
    rw [hde, inner_add_right, hort, inner_smul_right, real_inner_self_eq_norm_sq, hW.norm_normal]
    simp
  obtain ⟨u, hu⟩ := hW.mem_range y hy
  have hu1 : dt u = 1 := by
    rw [← hproj, hu, real_inner_self_eq_norm_sq, hW.norm_normal, one_pow]
  set T₀ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ContinuousLinearMap.id ℝ _ - (2 : ℝ) • dt.smulRight u
  have hinv : ∀ v, T₀ (T₀ v) = v := fun v => by
    simp only [T₀, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, map_sub, map_smul, hu1, one_smul]
    module
  refine ⟨ContinuousLinearEquiv.equivOfInverse T₀ T₀ hinv hinv, ?_, fun v => ?_⟩
  · have h := AngularForm.det_id_add_comp_sub
      (A := LinearMap.toSpanSingleton ℝ (EuclideanSpace ℝ (Fin (n + 1))) u)
      (C := dt.toLinearMap) (LinearMap.ext fun c => by simp [hu1]) (-LinearMap.id)
    rw [show (ContinuousLinearEquiv.equivOfInverse T₀ T₀ hinv hinv :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))).toLinearMap =
      LinearMap.id + LinearMap.toSpanSingleton ℝ (EuclideanSpace ℝ (Fin (n + 1))) u ∘ₗ
        (-LinearMap.id - LinearMap.id) ∘ₗ dt.toLinearMap from LinearMap.ext fun v => by
          simp [T₀]; module, h]
    rw [← neg_one_smul ℝ (LinearMap.id : ℝ →ₗ[ℝ] ℝ), LinearMap.det_smul]
    simp
  · rw [normalReflection_apply hW.norm_normal, hproj]
    show derivAt I A.e y (T₀ v) = _
    simp only [T₀, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, map_sub, map_smul, smul_smul]
    rw [show derivAt I A.e y u = ν from hu]

include hW heW hrW in
/-- On the frame the immersion intertwines the two reflections. -/
theorem immersion_comp_reflection {x : P.M} (hx : x ∈ W) :
    A.e (r x) = normalReflection ν (A.e x) := by
  obtain ⟨h1, -, h3, h4⟩ := hrW x hx
  rw [heW _ h1, heW _ hx, h3, h4, normalReflection_apply hW.norm_normal, inner_add_right,
    hW.inner_horizontal x hx, inner_smul_right, real_inner_self_eq_norm_sq, hW.norm_normal]
  module

include hW hr hrW in
/-- The differential of the reflection is invertible. -/
theorem exists_reflectionEquiv {y : P.M} (hy : y ∈ W) :
    ∃ S : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      ∀ v : EuclideanSpace ℝ (Fin (n + 1)), S v = mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r y v := by
  set I := 𝓡∂ (n + 1)
  set S₀ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := mfderiv I I r y
  have hd : ∀ x ∈ W, MDifferentiableAt I I r x := fun x hx =>
    (hr.contMDiffAt (hW.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hinj : Injective S₀ := fun a b hab => by
    have hev : r ∘ r =ᶠ[𝓝 y] id :=
      eventually_of_mem (hW.isOpen.mem_nhds hy) fun x hx => (hrW x hx).2.1
    have h := mfderiv_comp y (hd _ (hrW y hy).1) (hd y hy)
    rw [hev.mfderiv_eq, mfderiv_id] at h
    exact ((DFunLike.congr_fun h a).trans (congrArg (mfderiv I I r (r y)) hab)).trans
      (DFunLike.congr_fun h b).symm
  exact ⟨ContinuousLinearEquiv.ofBijective S₀ (LinearMap.ker_eq_bot.2 hinj)
    (LinearMap.range_eq_top.2 ((LinearMap.injective_iff_surjective (f := S₀.toLinearMap)).1 hinj)),
    fun _ => rfl⟩

include hW heW hr hrW in
/-- The differential at the reflected point after that of the reflection is the differential
after the reflection of the frame. -/
theorem derivAt_comp_reflection {y : P.M} (hy : y ∈ W) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    derivAt (𝓡∂ (n + 1)) A.e (r y) (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r y v) =
      normalReflection ν (derivAt (𝓡∂ (n + 1)) A.e y v) := by
  set I := 𝓡∂ (n + 1)
  set R := (normalReflection ν).toContinuousLinearEquiv.toContinuousLinearMap
  have hd : MDifferentiableAt I I r y :=
    (hr.contMDiffAt (hW.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)
  have hev : A.e ∘ r =ᶠ[𝓝 y] R ∘ A.e := eventually_of_mem (hW.isOpen.mem_nhds hy)
    fun x hx => immersion_comp_reflection hW heW hrW hx
  have h1 := mfderiv_comp y (A.contMDiff_e.mdifferentiableAt (by simp)) hd
  have h2 := mfderiv_comp y (R.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    (A.contMDiff_e.mdifferentiableAt (x := y) (by simp))
  rw [hev.mfderiv_eq] at h1
  rw [mfderiv_eq_fderiv, R.fderiv] at h2
  exact (DFunLike.congr_fun h1 v).symm.trans (DFunLike.congr_fun h2 v)

include hW heW hr hrW in
/-- The projections are invariant under both reflections. -/
theorem proj_invariant {y : P.M} (hy : y ∈ W) :
    A.proj (r y) = A.proj y ∧
      ∀ x, A.proj y (normalReflection ν x) = normalReflection ν (A.proj y x) := by
  obtain ⟨S, hS⟩ := exists_reflectionEquiv hW hr hrW hy
  obtain ⟨T, -, hT⟩ := exists_frameReflection hW heW hy
  have hTr := rangeProj_comp (A.derivAt_mem_immersive y) T
  refine ⟨?_, fun x => ?_⟩
  · show rangeProj (derivAt (𝓡∂ (n + 1)) A.e (r y)) = rangeProj (derivAt (𝓡∂ (n + 1)) A.e y)
    rw [← rangeProj_comp (A.derivAt_mem_immersive (r y)) S, ← hTr]
    refine congrArg rangeProj (ContinuousLinearMap.ext fun v => ?_)
    show derivAt (𝓡∂ (n + 1)) A.e (r y) (S v) = derivAt (𝓡∂ (n + 1)) A.e y (T v)
    rw [hS v, hT v]
    exact derivAt_comp_reflection hW heW hr hrW hy v
  · have h : rangeProj (((normalReflection ν).toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∘L
          derivAt (𝓡∂ (n + 1)) A.e y) = A.proj y :=
      (congrArg rangeProj (ContinuousLinearMap.ext fun v => (hT v).symm)).trans hTr
    refine (DFunLike.congr_fun h (normalReflection ν x)).symm.trans ?_
    rw [rangeProj_apply, leftInv_isometry_comp]
    simp [Data.proj, rangeProj_apply]

variable (hs : ∀ x, A.s x = 0) (hgr : ∀ a b, ‖a‖ = ‖b‖ → A.g a = A.g b)

include hW heW hr hrW hs in
/-- The jets at a point and at its reflection. -/
theorem jet_reflection {y : P.M} (hy : y ∈ W)
    (S T : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hS : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), S v = mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r y v)
    (hT : ∀ v, derivAt (𝓡∂ (n + 1)) A.e y (T v) =
      normalReflection ν (derivAt (𝓡∂ (n + 1)) A.e y v)) :
    (A.jet (r y)).precomp S =
      ((A.jet y).1 ∘L (T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))), (A.jet y).2) := by
  set I := 𝓡∂ (n + 1)
  have hWn : W ∈ 𝓝 y := hW.isOpen.mem_nhds hy
  have hd : MDifferentiableAt I I r y := (hr.contMDiffAt hWn).mdifferentiableAt (by simp)
  have hs0 : derivAt I A.s = fun _ => 0 := by
    funext x
    rw [show A.s = fun _ => 0 from funext hs]
    exact mfderiv_const
  refine Prod.ext (ContinuousLinearMap.ext fun v => ?_)
    (Prod.ext (ContinuousLinearMap.ext fun v => ?_) (Prod.ext ?_ ?_))
  · show derivAt I A.e (r y) (S v) = derivAt I A.e y (T v)
    rw [hS v, hT v]
    exact derivAt_comp_reflection hW heW hr hrW hy v
  · exact mfderiv_comp_of_eventuallyEq (A.contMDiff_proj.mdifferentiableAt (x := r y) (by simp))
      hd (eventually_of_mem hWn fun x hx => (proj_invariant hW heW hr hrW hx).1) S hS v
  · exact (hs (r y)).trans (hs y).symm
  · show derivAt I A.s (r y) ∘L _ = derivAt I A.s y
    rw [hs0]
    simp

include hW heW hr hrW hs hgr in
/-- The Thom value changes under the reflection of the fibre by the sign of the reflection of
the frame. -/
theorem thomValue_reflection {y : P.M} (hy : y ∈ W)
    (T : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hT : ∀ v, derivAt (𝓡∂ (n + 1)) A.e y (T v) =
      normalReflection ν (derivAt (𝓡∂ (n + 1)) A.e y v))
    (u : EuclideanSpace ℝ (Fin N)) :
    (thomValue A.g (A.jet y) (normalReflection ν u)).compContinuousLinearMap
        (((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (n + 1)))).prodCongr
          (normalReflection ν).toContinuousLinearEquiv) :
          EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N) →L[ℝ] _) =
      ((|LinearMap.det (T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))).toLinearMap| /
        LinearMap.det (T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))).toLinearMap)⁻¹) • thomValue A.g (A.jet y) u := by
  set I := 𝓡∂ (n + 1)
  set R := normalReflection ν
  have hWn : W ∈ 𝓝 y := hW.isOpen.mem_nhds hy
  have hpd := A.contMDiff_proj.mdifferentiableAt (x := y) (by simp)
  have hs0 : derivAt I A.s = fun _ => 0 := by
    funext x
    rw [show A.s = fun _ => 0 from funext hs]
    exact mfderiv_const
  set dP : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ]
    EuclideanSpace ℝ (Fin N) := (A.jet y).2.1
  have hdP : ∀ v x, dP v (R x) = R (dP v x) := fun v x => by
    set Λ := (R.toContinuousLinearEquiv.arrowCongr R.toContinuousLinearEquiv).toContinuousLinearMap
    have hev : Λ ∘ A.proj =ᶠ[𝓝 y] A.proj := eventually_of_mem hWn fun z hz => by
      refine ContinuousLinearMap.ext fun w => ?_
      show R (A.proj z (R.symm w)) = A.proj z w
      rw [← (proj_invariant hW heW hr hrW hz).2, LinearIsometryEquiv.apply_symm_apply]
    have h := mfderiv_comp y (Λ.contMDiff.mdifferentiableAt (n := ∞) (by simp)) hpd
    rw [hev.mfderiv_eq, mfderiv_eq_fderiv, Λ.fderiv] at h
    have h' : dP v (R x) = Λ (dP v) (R x) := congrArg
      (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) => L (R x))
      (DFunLike.congr_fun h v)
    rw [h']
    show R (dP v (R.symm (R x))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  set c := |LinearMap.det (T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
    EuclideanSpace ℝ (Fin (n + 1))).toLinearMap| / LinearMap.det (T :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))).toLinearMap with hc
  have hc0 : c ≠ 0 := div_ne_zero (abs_ne_zero.2 (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero)
    (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero
  have h := thomValue_comp_isometry R (g := A.g) (fun x => hgr _ _ (R.norm_map x))
    (δ := A.jet y) (δ' := ((A.jet y).1 ∘L (T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))), (A.jet y).2))
    (fun v => hT v) hdP (by show A.s y = R (A.s y); rw [hs, map_zero])
    (fun v => by show derivAt I A.s y v = R (derivAt I A.s y v); rw [hs0]; simp) u
  rw [thomValue_comp_range A.contDiff_g A.support_g (δ := A.jet y) (A.derivAt_mem_immersive y) T,
    ← hc] at h
  rw [← h]
  ext v
  simp [hc0]

include hW heW hr hrW in
/-- Near a fixed point the reflection reverses the orientation. -/
theorem eventually_chartSign_reflection {z : P.M} (hz : z ∈ W) (hzr : r z = z) :
    ∀ᶠ y in 𝓝 z, ∀ S : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      (∀ v : EuclideanSpace ℝ (Fin (n + 1)), S v = mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r y v) →
      A.chartSign y = A.chartSign (r y) * (-1) * ((SignType.sign (LinearMap.det
        (S : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin (n + 1))).toLinearMap) : SignType) : ℝ) := by
  set I := 𝓡∂ (n + 1)
  set φ := extChartAt I z
  have hWn : W ∈ 𝓝 z := hW.isOpen.mem_nhds hz
  have hsrc : ∀ᶠ y in 𝓝 z, y ∈ W ∧ y ∈ φ.source ∧ r y ∈ φ.source := by
    have hc : ContinuousAt r z := (hr.contMDiffAt hWn).continuousAt
    filter_upwards [hWn, extChartAt_source_mem_nhds (I := I) z,
      hc.preimage_mem_nhds (by rw [hzr]; exact extChartAt_source_mem_nhds (I := I) z)] with y a b c
      using ⟨a, b, c⟩
  have hzt : φ z ∈ φ.target := mem_extChartAt_target z
  have hint : range I ∈ 𝓝 (φ z) :=
    mem_interior_iff_mem_nhds.1 (hW.isInteriorPoint z hz)
  set ρ := (φ ∘ r) ∘ φ.symm
  -- the derivative of the reflection in the chart at `z`
  have hρ : ∀ y ∈ W, y ∈ φ.source → r y ∈ φ.source → range I ∈ 𝓝 (φ y) →
      ∀ v : EuclideanSpace ℝ (Fin (n + 1)), fderiv ℝ ρ (φ y) v =
        tangentCoordChange I (r y) z (r y)
          (mfderiv I I r y (tangentCoordChange I z y y v)) := fun y hyW hy hry hn v => by
    have hd : MDifferentiableAt I I r y :=
      (hr.contMDiffAt (hW.isOpen.mem_nhds hyW)).mdifferentiableAt (by simp)
    have hry' : r y ∈ (chartAt (EuclideanHalfSpace (n + 1)) z).source := by
      rwa [← extChartAt_source I]
    have hdφ := mdifferentiableAt_extChartAt (I := I) hry'
    have h := AngularForm.hasFDerivWithinAt_comp_symm (I := I) (f := φ ∘ r) z (φ.map_source hy)
      (by rw [φ.left_inv hy]; exact hdφ.comp y hd)
    rw [(h.hasFDerivAt hn).fderiv, φ.left_inv hy]
    show mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (φ ∘ r) y
      (tangentCoordChange I z y y v) = _
    rw [mfderiv_comp y hdφ hd, Manifold.mfderiv_extChartAt_eq_tangentCoordChange hry']
    rfl
  obtain ⟨T, hTd, hT⟩ := exists_frameReflection hW heW hz
  have hdet : LinearMap.det (fderiv ℝ ρ (φ z)).toLinearMap < 0 := by
    rw [show fderiv ℝ ρ (φ z) =
      (T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) from
        ContinuousLinearMap.ext fun v => by
          rw [hρ z hz (mem_extChartAt_source z) (by rw [hzr]; exact mem_extChartAt_source z) hint v,
            tangentCoordChange_self (mem_extChartAt_source z)]
          refine (A.injective_mfderiv z) ?_
          have h1 := derivAt_comp_reflection hW heW hr hrW hz v
          rw [hzr] at h1 ⊢
          refine Eq.trans ?_ (h1.trans (hT v).symm)
          exact congrArg (derivAt I A.e z) (tangentCoordChange_self (mem_extChartAt_source z)), hTd]
    norm_num
  have hρs : ContDiffAt ℝ ∞ ρ (φ z) := by
    refine ((contMDiffAt_iff_of_mem_source (I' := I) (n := ∞)
      (mem_chart_source (EuclideanHalfSpace (n + 1)) z)
      (by rw [hzr]; exact mem_chart_source (EuclideanHalfSpace (n + 1)) z)).1
        (hr.contMDiffAt hWn)).2.contDiffAt hint
  have hev : ∀ᶠ y in 𝓝 z, LinearMap.det (fderiv ℝ ρ (φ y)).toLinearMap < 0 ∧
      range I ∈ 𝓝 (φ y) := by
    have h5 : ∀ᶠ w in 𝓝 (φ z),
        LinearMap.det (fderiv ℝ ρ w).toLinearMap < 0 ∧ range I ∈ 𝓝 w := by
      refine ((ContinuousLinearMap.continuous_det.continuousAt.comp
        (hρs.continuousAt_fderiv (by simp))).eventually_lt_const hdet).and ?_
      filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hint)] with w hw
        using mem_interior_iff_mem_nhds.1 hw
    exact (continuousAt_extChartAt (I := I) z).eventually h5
  have hsign : ∀ᶠ y in 𝓝 z, A.signIn z (φ y) = A.signIn z (φ z) :=
    ((tendsto_nhdsWithin_iff.2 ⟨continuousAt_extChartAt (I := I) z,
      eventually_of_mem (extChartAt_source_mem_nhds z) fun y hy => φ.map_source hy⟩).eventually
        (A.signIn_eventuallyEq hzt))
  have hsign' : ∀ᶠ y in 𝓝 z, A.signIn z (φ (r y)) = A.signIn z (φ z) :=
    ((hr.contMDiffAt hWn).continuousAt.tendsto.congr' EventuallyEq.rfl).eventually
      (show ∀ᶠ y in 𝓝 (r z), A.signIn z (φ y) = A.signIn z (φ z) by rwa [hzr])
  filter_upwards [hsrc, hev, hsign, hsign'] with y ⟨hyW, hy, hry⟩ ⟨hneg, hn⟩ h1 h2 S hS
  set L := toCentre I z y
  set L' := toCentre I z (r y)
  set K : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    tangentCoordChange I (r y) z (r y)
  set dS := LinearMap.det (S : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
    EuclideanSpace ℝ (Fin (n + 1))).toLinearMap
  have hKL : LinearMap.det K.toLinearMap * LinearMap.det L'.toLinearMap = 1 := by
    rw [← LinearMap.det_comp, show K.toLinearMap ∘ₗ L'.toLinearMap = LinearMap.id from
      LinearMap.ext fun v => (tangentCoordChange_comp (I := I)
        ⟨⟨hry, mem_extChartAt_source (r y)⟩, hry⟩).trans (tangentCoordChange_self hry),
      LinearMap.det_id]
  have hprod : LinearMap.det K.toLinearMap * (dS * LinearMap.det L.toLinearMap) < 0 := by
    rw [← LinearMap.det_comp, ← LinearMap.det_comp]
    refine lt_of_eq_of_lt (congrArg LinearMap.det (LinearMap.ext fun v => ?_)) hneg
    show K (S (L v)) = fderiv ℝ ρ (φ y) v
    rw [hρ y hyW hy hry hn v, hS]
    rfl
  have h3 : A.chartSign y * (|LinearMap.det L.toLinearMap| / LinearMap.det L.toLinearMap) =
      A.chartSign (r y) * (|LinearMap.det L'.toLinearMap| / LinearMap.det L'.toLinearMap) := by
    have h4 := h1.trans h2.symm
    simp only [Data.signIn] at h4
    rw [show (extChartAt (𝓡∂ (n + 1)) z).symm (φ y) = y from φ.left_inv hy,
      show (extChartAt (𝓡∂ (n + 1)) z).symm (φ (r y)) = r y from φ.left_inv hry] at h4
    exact h4
  obtain ⟨hK0, hS0, hL0⟩ : LinearMap.det K.toLinearMap ≠ 0 ∧ dS ≠ 0 ∧
      LinearMap.det L.toLinearMap ≠ 0 := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [h] at hprod
  have hL'0 : LinearMap.det L'.toLinearMap ≠ 0 := fun h => by simp [h] at hKL
  rw [abs_div_eq_sign hL0, abs_div_eq_sign hL'0] at h3
  set sK : ℝ := ((SignType.sign (LinearMap.det K.toLinearMap) : SignType) : ℝ)
  set sL : ℝ := ((SignType.sign (LinearMap.det L.toLinearMap) : SignType) : ℝ)
  set sL' : ℝ := ((SignType.sign (LinearMap.det L'.toLinearMap) : SignType) : ℝ)
  set sS : ℝ := ((SignType.sign dS : SignType) : ℝ)
  have hsq : ∀ x : ℝ, x ≠ 0 →
      ((SignType.sign x : SignType) : ℝ) * ((SignType.sign x : SignType) : ℝ) = 1 := fun x hx => by
    rcases lt_or_gt_of_ne hx with h | h <;> simp [h]
  have hP : sK * (sS * sL) = -1 := by
    rw [← SignType.coe_mul, ← SignType.coe_mul, ← sign_mul, ← sign_mul, sign_neg hprod]
    simp
  have hQ : sK * sL' = 1 := by
    rw [← SignType.coe_mul, ← sign_mul, hKL]
    simp
  calc A.chartSign y = A.chartSign y * (sL * sL) := by rw [hsq _ hL0, mul_one]
    _ = A.chartSign (r y) * (sL' * (sK * sK)) * sL := by rw [hsq _ hK0, mul_one, ← mul_assoc, h3]
    _ = A.chartSign (r y) * ((sK * sL') * (sK * (sS * sL)) * sS) := by
      linear_combination -(A.chartSign (r y) * sL' * sK * sK * sL) * hsq _ hS0
    _ = A.chartSign (r y) * (-1) * sS := by rw [hQ, hP]; ring

include hW heW hr hrW hs hgr in
/-- **The invariances at a seam.**  On an open set around the fixed points, stable under the
reflection, the angular form is invariant under the reflection in the base and odd under the
reflection in the fibre. -/
theorem exists_angular_invariant {Z : Set P.M} (hZW : Z ⊆ W) (hZ : ∀ z ∈ Z, r z = z) :
    ∃ W' : Set P.M, IsOpen W' ∧ Z ⊆ W' ∧ W' ⊆ W ∧ (∀ x ∈ W', r x ∈ W') ∧
      ∀ y ∈ W', ∀ (u : EuclideanSpace ℝ (Fin N))
        (v : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)),
        A.angular (r y, u) (fun i => (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r y (v i).1, (v i).2)) =
          A.angular (y, u) v ∧
        A.angular (y, normalReflection ν u) (fun i => ((v i).1, normalReflection ν (v i).2)) =
          -A.angular (y, u) v := by
  set I := 𝓡∂ (n + 1)
  set O : Set P.M := W ∩ interior {y | ∀ S : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)),
    (∀ v : EuclideanSpace ℝ (Fin (n + 1)), S v = mfderiv I I r y v) →
    A.chartSign y = A.chartSign (r y) * (-1) * ((SignType.sign (LinearMap.det
      (S : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))).toLinearMap) : SignType) : ℝ)}
  have hOo : IsOpen O := hW.isOpen.inter isOpen_interior
  have hZO : Z ⊆ O := fun z hz => ⟨hZW hz, mem_interior_iff_mem_nhds.2
    (eventually_chartSign_reflection hW heW hr hrW (hZW hz) (hZ z hz))⟩
  refine ⟨O ∩ r ⁻¹' O, (hr.continuousOn.mono inter_subset_left).isOpen_inter_preimage hOo hOo,
    fun z hz => ⟨hZO hz, by rw [mem_preimage, hZ z hz]; exact hZO hz⟩, fun x hx => hx.1.1,
    fun x hx => ⟨hx.2, by rw [mem_preimage, (hrW x hx.1.1).2.1]; exact hx.1⟩, fun y hy u v => ?_⟩
  obtain ⟨S, hS⟩ := exists_reflectionEquiv hW hr hrW hy.1.1
  obtain ⟨T, hTd, hT⟩ := exists_frameReflection hW heW hy.1.1
  have hjet := jet_reflection hW heW hr hrW hs hy.1.1 S T hS hT
  have hthom := thomValue_reflection hW heW hr hrW hs hgr hy.1.1 T hT
  refine ⟨?_, ?_⟩
  · have h := angular_eq_compContinuousLinearMap A A (y := y) (x := r y) rfl S T hjet (by
      have h0 : A.chartSign y = A.chartSign (r y) * (-1) * ((SignType.sign (LinearMap.det
          (S : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
            EuclideanSpace ℝ (Fin (n + 1))).toLinearMap) : SignType) : ℝ) := interior_subset
                hy.1.2 S hS
      rw [h0, hTd, sign_neg (by norm_num : (-1 : ℝ) < 0)]
      simp) u
    refine Eq.trans ?_ (DFunLike.congr_fun h v).symm
    exact congrArg (A.angular (r y, u)) (funext fun i => Prod.ext (hS (v i).1).symm rfl)
  · set R := normalReflection ν
    set L := ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (n + 1)))).prodCongr
      R.toContinuousLinearEquiv)
    have h1 := radialValue_comp_equiv (thomValue A.g (A.jet y)) 1 1
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (n + 1)))) R.toContinuousLinearEquiv u
    have h2 : (fun w => (1 : ℝ) • (thomValue A.g (A.jet y)
        (R.toContinuousLinearEquiv w)).compContinuousLinearMap
          (L : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N) →L[ℝ] _)) =
        fun w => -thomValue A.g (A.jet y) w := funext fun w => by
      rw [one_smul]
      refine (hthom w).trans ?_
      rw [hTd]
      norm_num
    have h3 : radialValue (fun w => -thomValue A.g (A.jet y) w) 1 u =
        -radialValue (thomValue A.g (A.jet y)) 1 u := by
      simp only [radialValue, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
      ext ξ
      rfl
    rw [h2, h3, one_smul] at h1
    have h4 := DFunLike.congr_fun h1 v
    show A.chartSign y • radialValue (thomValue A.g (A.jet y)) 1 (R u) _ =
      -(A.chartSign y • radialValue (thomValue A.g (A.jet y)) 1 u v)
    rw [← smul_neg]
    refine congrArg (A.chartSign y • ·) ?_
    exact h4.symm

end QuantisationTheory.BVBFV
