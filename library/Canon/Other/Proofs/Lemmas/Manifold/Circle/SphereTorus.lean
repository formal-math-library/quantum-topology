import Canon.Other.Proofs.Lemmas.Manifold.FlatTorus.Quot
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FlatUnknotSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Surface
import Canon.Other.Proofs.Manifold.BoundaryOrientation

/-!
# The flat torus in the product of the circle and the two-sphere

The circle times the equator is a smoothly embedded torus in `S¹ × S²`. The lift of the torus to
space less the origin is the plane less the origin, so the vertical vector crosses it upwards.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Metric Real Function Module

namespace Canon.CircleSurgery

/-- A point of the equator of the two-sphere. -/
def equatorPt (z : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[(z : ℂ).re, (z : ℂ).im, 0], by
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simpa [sq] using h⟩

/-- The circle times the equator, as a map of the flat torus. -/
def torusMap (x : FlatTorus.Space 2) : CircleTimesSphere :=
  ((circleProdHomeomorph x).1, equatorPt (circleProdHomeomorph x).2)

/-- The lift of the torus: the plane less the origin, in polar coordinates. -/
def planeLift (b : EuclideanSpace ℝ (Fin 2)) : puncturedSpace :=
  ⟨CircleProdSphere.polar (2 * π * b 0, equatorPt (Circle.exp (2 * π * b 1))),
    smul_ne_zero (exp_pos _).ne' (ne_of_mem_sphere (equatorPt _).2 one_ne_zero)⟩

theorem homeomorphCircle_quot (b : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    AddCircle.homeomorphCircle one_ne_zero (FlatTorus.quot b i) = Circle.exp (2 * π * b i) := by
  simp [FlatTorus.quot, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]

theorem torusMap_quot (b : EuclideanSpace ℝ (Fin 2)) :
    torusMap (FlatTorus.quot b) = dilationProj (planeLift b) := by
  rw [dilationProj, planeLift, CircleProdSphere.quotientMap_polar]
  exact Prod.ext (homeomorphCircle_quot b 0) (congrArg equatorPt (homeomorphCircle_quot b 1))

theorem isEmbedding_torusMap : Topology.IsEmbedding torusMap := by
  have hc : Continuous equatorPt := by unfold equatorPt; fun_prop
  have hf : Continuous torusMap :=
    (continuous_fst.comp circleProdHomeomorph.continuous).prodMk
      (hc.comp (continuous_snd.comp circleProdHomeomorph.continuous))
  refine (hf.isClosedEmbedding fun x y h => ?_).isEmbedding
  have h2 := congrArg (fun p : CircleTimesSphere => (p.2 : EuclideanSpace ℝ (Fin 3))) h
  refine circleProdHomeomorph.injective (Prod.ext
    (congrArg (fun p : CircleTimesSphere => p.1) h) (Circle.ext (Complex.ext
    ?_ ?_)))
  · simpa [torusMap, equatorPt] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h2
  · simpa [torusMap, equatorPt] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h2

/-- The linear part of the logarithmic coordinates. -/
def straightLinear : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × ℂ where
  toFun u := (u 0, (u 2 : ℂ) + ((2 * π * u 1 : ℝ) : ℂ) * Complex.I)
  map_add' u v := by
    refine Prod.ext (by simp) (Complex.ext ?_ ?_) <;> simp [mul_add]
  map_smul' c u := by
    refine Prod.ext (by simp) (Complex.ext ?_ ?_) <;> simp [mul_left_comm]

theorem straightLinear_re (u : EuclideanSpace ℝ (Fin 3)) : (straightLinear u).2.re = u 2 := by
  simp [straightLinear]

theorem straightLinear_im (u : EuclideanSpace ℝ (Fin 3)) :
    (straightLinear u).2.im = 2 * π * u 1 := by
  simp [straightLinear]

/-- Coordinates `(s, θ, h) ↦ (s, exp (h + 2πiθ))` near the unit circle. -/
def straightCoord (u : EuclideanSpace ℝ (Fin 3)) : ℝ × ℂ :=
  ((straightLinear u).1, Complex.exp (straightLinear u).2)

theorem isLocalDiffeomorphAt_straightCoord (a : EuclideanSpace ℝ (Fin 3)) :
    IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ straightCoord a := by
  set z₀ : ℂ := (straightLinear a).2 with hz₀
  let back : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun p =>
    !₂[p.1, (Complex.log (p.2 * Complex.exp (-z₀)) + z₀).im / (2 * π),
      (Complex.log (p.2 * Complex.exp (-z₀)) + z₀).re]
  have hcd : ContDiff ℝ ∞ straightLinear :=
    (straightLinear.toContinuousLinearMap).contDiff
  have hkey : ∀ z : ℂ, Complex.exp z * Complex.exp (-z₀) = Complex.exp (z - z₀) := fun z => by
    rw [← Complex.exp_add, sub_eq_add_neg]
  refine ⟨{ toFun := straightCoord
            invFun := back
            source := {u | |(straightLinear u).2.im - z₀.im| < π}
            target := {p | p.2 * Complex.exp (-z₀) ∈ Complex.slitPlane}
            map_source' := fun u (hu : |_| < π) => ?_
            map_target' := fun p (hp : _ ∈ Complex.slitPlane) => ?_
            left_inv' := fun u (hu : |_| < π) => ?_
            right_inv' := fun p (hp : _ ∈ Complex.slitPlane) => ?_
            open_source := isOpen_lt (by fun_prop) continuous_const
            open_target := Complex.isOpen_slitPlane.preimage (by fun_prop)
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, ?_, fun _ _ => rfl⟩
  · show Complex.exp _ * _ ∈ Complex.slitPlane
    rw [hkey, Complex.mem_slitPlane_iff_arg]
    refine ⟨fun h => ?_, Complex.exp_ne_zero _⟩
    rw [Complex.arg_exp, toIocMod_eq_self _ |>.2] at h
    · simp at h
      linarith [(abs_lt.1 hu).2]
    · obtain ⟨h₁, h₂⟩ := abs_lt.1 hu
      simp only [Complex.sub_im, Set.mem_Ioc]
      constructor <;> linarith
  · show |(straightLinear (back p)).2.im - z₀.im| < π
    have h₁ := Complex.neg_pi_lt_log_im (p.2 * Complex.exp (-z₀))
    have h₂ := (Complex.log_im_le_pi (p.2 * Complex.exp (-z₀))).lt_of_ne (by
      rw [Complex.log_im]; exact (Complex.mem_slitPlane_iff_arg.1 hp).1)
    simp [straightLinear_im, back, mul_div_cancel₀ _ two_pi_pos.ne', abs_lt]
    constructor <;> linarith
  · obtain ⟨h₁, h₂⟩ := abs_lt.1 hu
    have : Complex.log ((straightCoord u).2 * Complex.exp (-z₀)) + z₀ = (straightLinear u).2 := by
      rw [straightCoord, hkey, Complex.log_exp (by simp; linarith) (by simp; linarith),
        sub_add_cancel]
    simp only [back, this]
    ext i
    fin_cases i <;> simp [straightCoord, straightLinear]
  · have : (straightLinear (back p)).2 = Complex.log (p.2 * Complex.exp (-z₀)) + z₀ := by
      refine Complex.ext ?_ ?_ <;>
        simp [straightLinear_im, straightLinear_re, back, mul_div_cancel₀ _ two_pi_pos.ne']
    refine Prod.ext (by simp [straightCoord, straightLinear, back]) ?_
    show Complex.exp _ = _
    rw [this, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hp), mul_assoc,
      ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  · exact (hcd.fst.prodMk hcd.snd.cexp).contMDiff.contMDiffOn
  · refine ContDiffOn.contMDiffOn fun p (hp : _ ∈ Complex.slitPlane) =>
      ContDiffAt.contDiffWithinAt ?_
    have hl : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => Complex.log (q.2 * Complex.exp (-z₀)) + z₀) p :=
      (((Complex.contDiffAt_log hp).restrict_scalars ℝ).comp p
        (contDiffAt_snd.mul contDiffAt_const)).add contDiffAt_const
    refine (contDiffAt_piLp 2).2 fun i => ?_
    fin_cases i
    · exact contDiffAt_fst
    · exact (Complex.imCLM.contDiff.contDiffAt.comp p hl).div_const _
    · exact Complex.reCLM.contDiff.contDiffAt.comp p hl
  · show |_| < π
    simp [← hz₀, pi_pos]

/-- The plane in three variables. -/
def planeInclusion (b : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) := !₂[b 0, b 1, 0]

theorem stereoProd_straightCoord (b : EuclideanSpace ℝ (Fin 2)) :
    stereoProd 1 (straightCoord (planeInclusion b)) = torusMap (FlatTorus.quot b) := by
  rw [torusMap_quot, stereoProd]
  refine congrArg dilationProj (Subtype.ext ?_)
  have h : (Complex.exp (((2 * π * b 1 : ℝ) : ℂ) * Complex.I)) = Circle.exp (2 * π * b 1) :=
    (Circle.coe_exp _).symm
  ext i
  fin_cases i <;>
    simp [polarPoint, polarVec, sphereVec, planeLift, CircleProdSphere.polar, equatorPt,
      straightCoord, straightLinear, planeInclusion, ← h, Complex.normSq_eq_norm_sq,
      Complex.norm_exp] <;> ring

theorem isSmoothEmbedding_torusMap : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ torusMap := by
  refine ⟨⟨ℝ, inferInstance, inferInstance, fun x => ?_⟩, isEmbedding_torusMap⟩
  obtain ⟨b, rfl⟩ := FlatTorus.isOpenQuotientMap_quot.surjective x
  obtain ⟨Φ, hΦb, hΦ⟩ := (isLocalDiffeomorphAt_straightCoord (planeInclusion b)).comp (K := 𝓡 3)
    (P := CircleTimesSphere) (isLocalDiffeomorphAt_stereoProd 1 _)
  let L : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p => !₂[p.1 0, p.1 1, p.2]
        invFun := fun v => (!₂[v 0, v 1], v 2)
        left_inv := fun p => by
          refine Prod.ext (PiLp.ext fun i => ?_) ?_
          · fin_cases i <;> simp
          · simp
        right_inv := fun v => by ext i; fin_cases i <;> simp
        map_add' := fun p p' => by ext i; fin_cases i <;> simp
        map_smul' := fun r p => by ext i; fin_cases i <;> simp }
  let W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨planeInclusion ⁻¹' Φ.source, Φ.open_source.preimage (by unfold planeInclusion; fun_prop)⟩
  let dom := FlatTorus.chart b ≫ₕ OpenPartialHomeomorph.ofSet (W : Set _) W.isOpen
  have hb : FlatTorus.chart b ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (FlatTorus.Space 2) :=
    IsManifold.subset_maximalAtlas ⟨b, rfl⟩
  have hdom : dom ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (FlatTorus.Space 2) :=
    dom.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hb).mono inter_subset_left)
      ((contMDiffOn_symm_of_mem_maximalAtlas hb).mono fun z hz => hz.2)
  have hcod : Φ.toOpenPartialHomeomorph.symm ∈ IsManifold.maximalAtlas (𝓡 3) ∞ CircleTimesSphere :=
    Φ.toOpenPartialHomeomorph.symm.mem_maximalAtlas_of_contMDiffOn Φ.contMDiffOn_invFun
      Φ.contMDiffOn_toFun
  have hbox : b ∈ FlatTorus.box b := fun i => by simp
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    isEmbedding_torusMap.continuous.continuousAt L dom Φ.toOpenPartialHomeomorph.symm
    ⟨⟨b, hbox, rfl⟩, ?_⟩ ?_ hdom hcod fun u hu => ?_
  · show FlatTorus.chart b (FlatTorus.quot b) ∈ W
    rw [FlatTorus.chart_quot hbox]
    exact hΦb
  · rw [← stereoProd_straightCoord]
    rw [show stereoProd 1 (straightCoord (planeInclusion b)) = Φ (planeInclusion b) from hΦ hΦb]
    exact Φ.map_source hΦb
  · have hu' : u ∈ (W : Set _) ∧ u ∈ FlatTorus.box b := by
      simpa [dom, FlatTorus.chart_target] using hu
    have hw : planeInclusion u ∈ Φ.source := hu'.1
    show Φ.invFun (torusMap (FlatTorus.quot u)) = L (u, 0)
    rw [← stereoProd_straightCoord]
    rw [show stereoProd 1 (straightCoord (planeInclusion u)) = Φ (planeInclusion u) from hΦ hw]
    exact Φ.left_inv' hw

theorem extChartAt_symm_apply (z : CircleTimesSphere) {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ (extChartAt (𝓡 3) z).target) :
    w ≠ 0 ∧ (extChartAt (𝓡 3) z).symm w = CircleProdSphere.quotientMap w := by
  set v := surjective_dilationProj.hasRightInverse.choose z
  set j := chartAt (EuclideanSpace ℝ (Fin 3)) v
  obtain ⟨hj, -⟩ : w ∈ ((isLocalHomeomorph_dilationProj.localInverseAt v).trans j).target := by
    exact (show w ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) z).target by simpa using hw)
  have e : ((j.symm w : puncturedSpace) : EuclideanSpace ℝ (Fin 3)) = w := j.right_inv hj
  refine ⟨e ▸ ne_zero_of_mem (j.symm w), ?_⟩
  show (isLocalHomeomorph_dilationProj.localInverseAt v).symm (j.symm w) = _
  rw [isLocalHomeomorph_dilationProj.localInverseAt_symm, dilationProj, e]

/-- Every chart of the product reads the quotient map as a positive dilation. -/
theorem exists_dilation_chart (p : puncturedSpace) :
    ∃ k : ℝ, 0 < k ∧
      extChartAt (𝓡 3) (dilationProj p) (dilationProj p) = k • (p : EuclideanSpace ℝ (Fin 3)) ∧
      HasFDerivAt (fun w => extChartAt (𝓡 3) (dilationProj p) (CircleProdSphere.quotientMap w))
        (k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) p.1 := by
  set e := extChartAt (𝓡 3) (dilationProj p)
  set c := e (dilationProj p)
  have hc : c ∈ e.target := mem_extChartAt_target (I := 𝓡 3) _
  obtain ⟨hc0, hcq⟩ := extChartAt_symm_apply _ hc
  obtain ⟨n, -, hn⟩ := CircleProdSphere.exists_int_smul hc0 p.2
    (hcq.symm.trans (e.left_inv (mem_extChartAt_source _)))
  refine ⟨exp (n * (2 * π)), exp_pos _, hn, ?_⟩
  have hk : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) => exp (n * (2 * π)) • w)
      (exp (n * (2 * π)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) p.1 :=
    (hasFDerivAt_id p.1).fun_const_smul (exp (n * (2 * π)))
  refine hk.congr_of_eventuallyEq ?_
  filter_upwards [hk.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_target _).mem_nhds
    (hn ▸ hc)), puncturedSpace.isOpen.mem_nhds p.2] with w hw hw0
  obtain ⟨-, h⟩ := extChartAt_symm_apply _ hw
  have h' : CircleProdSphere.quotientMap (exp (n * (2 * π)) • w) =
      CircleProdSphere.quotientMap w := dilationProj_dilate n ⟨w, hw0⟩
  rw [← h', ← h]
  exact e.right_inv hw

/-- The quotient map on space, with a value at the origin that is not used. -/
def quotientMapAll (w : EuclideanSpace ℝ (Fin 3)) : CircleTimesSphere :=
  CircleProdSphere.quotientMap w

theorem exists_hasMFDerivAt_quotientMapAll (p : puncturedSpace) :
    ∃ k : ℝ, 0 < k ∧
      extChartAt (𝓡 3) (dilationProj p) (dilationProj p) = k • (p : EuclideanSpace ℝ (Fin 3)) ∧
      HasMFDerivAt (𝓡 3) (𝓡 3) quotientMapAll p.1
        (k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨k, hk, hc, hd⟩ := exists_dilation_chart p
  have hq : ContMDiffAt (𝓡 3) (𝓡 3) ∞ quotientMapAll p.1 :=
    contMDiffAt_subtype_iff.1 (isLocalDiffeomorph_dilationProj p).contMDiffAt
  refine ⟨k, hk, hc, hq.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, mfld_simps]
  exact hd.hasFDerivWithinAt

theorem exists_differential_dilationProj (p : puncturedSpace) :
    ∃ k : ℝ, 0 < k ∧ differential (𝓡 3) (𝓡 3) dilationProj p =
      k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨k, hk, -, hd⟩ := exists_hasMFDerivAt_quotientMapAll p
  refine ⟨k, hk, ?_⟩
  have h := mfderiv_comp p hd.mdifferentiableAt
    ((contMDiff_subtype_val (U := puncturedSpace) (I := 𝓡 3) (n := ∞)).mdifferentiable (by simp) p)
  rw [mfderiv_opens_val, hd.mfderiv] at h
  exact h.trans (ContinuousLinearMap.comp_id _)

theorem preservesOrientation_smul_id {k : ℝ} (hk : 0 < k)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))) :
    PreservesOrientation
      (k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).toLinearMap o o :=
  (preservesOrientation_self_iff_det_pos _ _).2 (by simp [LinearMap.det_smul, hk])

/-- In every chart the orientation of the product is the standard one. -/
theorem dilationOrientation_orient (z : CircleTimesSphere) :
    dilationOrientation.orient z = euclideanOrientation 3 := by
  obtain ⟨k, hk, hD⟩ := exists_differential_dilationProj (surjInv surjective_dilationProj z)
  have h₁ : PreservesOrientation (differential (𝓡 3) (𝓡 3) dilationProj
      (surjInv surjective_dilationProj z)).toLinearMap
      (puncturedOrientation.orient (surjInv surjective_dilationProj z))
      (dilationOrientation.orient z) := preservesOrientation_push (LinearEquiv.ofBijective _ _) _
  rw [puncturedOrientation, standardOrientation,
    ManifoldOrientation.restrict_ofVectorSpace_orient, hD] at h₁
  exact h₁.unique (preservesOrientation_smul_id hk _)

/-- The derivative of the lift of the torus. -/
def planeFrame (b : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (2 * π * exp (2 * π * b 0)) •
        !₂[cos (2 * π * b 1) * v 0 - sin (2 * π * b 1) * v 1,
          sin (2 * π * b 1) * v 0 + cos (2 * π * b 1) * v 1, 0]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }

theorem hasFDerivAt_planeLift (b : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y => (planeLift y : EuclideanSpace ℝ (Fin 3))) (planeFrame b) b := by
  have hp : ∀ i : Fin 2, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => 2 * π * y i)
      ((2 * π) • EuclideanSpace.proj (𝕜 := ℝ) i) b := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.const_mul _
  refine hasFDerivWithinAt_univ.1
    (hasFDerivWithinAt_euclidean.2 fun i => hasFDerivWithinAt_univ.2 ?_)
  fin_cases i
  · refine (((hp 0).exp.fun_mul (hp 1).cos).congr_of_eventuallyEq
      (.of_forall fun y => ?_)).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    · simp [planeLift, CircleProdSphere.polar, equatorPt, Circle.coe_exp, Complex.exp_re]
    · simp [planeFrame]; ring
  · refine (((hp 0).exp.fun_mul (hp 1).sin).congr_of_eventuallyEq
      (.of_forall fun y => ?_)).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    · simp [planeLift, CircleProdSphere.polar, equatorPt, Circle.coe_exp, Complex.exp_im]
    · simp [planeFrame]; ring
  · refine ((hasFDerivAt_const (0 : ℝ) b).congr_of_eventuallyEq
      (.of_forall fun y => ?_)).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    · simp [planeLift, CircleProdSphere.polar, equatorPt]
    · simp [planeFrame]

theorem preservesOrientation_normal_planeFrame (b : EuclideanSpace ℝ (Fin 2)) :
    PreservesOrientation ((ContinuousLinearMap.toSpanSingleton ℝ
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).coprod (planeFrame b)).toLinearMap
      (prodOrientation realOrientation (euclideanOrientation 2)) (euclideanOrientation 3) := by
  set A := ((ContinuousLinearMap.toSpanSingleton ℝ
    (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).coprod (planeFrame b)).toLinearMap
  have hr : 0 < 2 * π * exp (2 * π * b 0) := by positivity
  have hA : Bijective A := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A)
      (by simp [Module.finrank_prod])).1 ?_ |> fun h => ⟨?_, h⟩
    all_goals
      refine (injective_iff_map_eq_zero A).2 fun v hv => ?_
      have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) hv
      have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) hv
      have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) hv
      simp [A, planeFrame, hr.ne'] at h0 h1 h2
      have hs := sin_sq_add_cos_sq (2 * π * b 1)
      refine Prod.ext h2 (PiLp.ext fun i => ?_)
      fin_cases i
      · show v.2 0 = 0
        linear_combination cos (2 * π * b 1) * h0 + sin (2 * π * b 1) * h1 - v.2 0 * hs
      · show v.2 1 = 0
        linear_combination -sin (2 * π * b 1) * h0 + cos (2 * π * b 1) * h1 - v.2 1 * hs
  refine (preservesOrientation_or_neg hA _ _).resolve_right fun hn => ?_
  obtain ⟨h, hn⟩ := hn
  have e₂ := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)
  let u : Fin (finrank ℝ ℝ) → ℝ := fun _ => 1
  let w : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2) :=
    fun i => EuclideanSpace.single (Fin.cast e₂ i) 1
  have hu : IsPositiveFrame realOrientation u := by
    convert isPositiveFrame_orientation_self ((Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (finrank_self ℝ).symm)) using 1
    · rfl
    · funext i; simp [u]
  have hw : IsPositiveFrame (euclideanOrientation 2) w := by
    convert isPositiveFrame_orientation_self ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
      (finCongr e₂.symm)) using 1
    all_goals first | rfl | (funext i; simp [w])
  have hneg := (hn (prodFrame u w)).1
    ((isPositiveFrame_prodOrientation_iff _ _ _ _).2 (Or.inl ⟨hu, hw⟩))
  refine IsPositiveFrame.not_neg ?_ hneg
  unfold euclideanOrientation
  rw [Basis.isPositiveFrame_orientation, Basis.det_reindex, Basis.det_apply,
    show ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
      (frameMap A h (prodFrame u w) ∘ finCongr finrank_euclideanSpace_fin.symm)) =
      !![0, 2 * π * exp (2 * π * b 0) * cos (2 * π * b 1),
          -(2 * π * exp (2 * π * b 0) * sin (2 * π * b 1));
        0, 2 * π * exp (2 * π * b 0) * sin (2 * π * b 1),
          2 * π * exp (2 * π * b 0) * cos (2 * π * b 1);
        1, 0, 0] from ?_]
  · rw [Matrix.det_fin_three]
    simp
    nlinarith [mul_pos hr hr, sin_sq_add_cos_sq (2 * π * b 1)]
  · have hi : ∀ i : Fin 3, frameMap A h (prodFrame u w)
        (finCongr finrank_euclideanSpace_fin.symm i) =
        ![EuclideanSpace.single 2 1, planeFrame b (EuclideanSpace.single 0 1),
          planeFrame b (EuclideanSpace.single 1 1)] i := by
      intro i
      simp only [frameMap, prodFrame, comp_apply]
      match i with
      | 0 =>
        rw [show (prodFrameEquiv ℝ (EuclideanSpace ℝ (Fin 2))).symm
          (Fin.cast h (finCongr finrank_euclideanSpace_fin.symm (0 : Fin 3))) =
          Sum.inl (Fin.cast (finrank_self ℝ).symm 0) from
            (Equiv.symm_apply_eq _).2 (Fin.ext (by simp [prodFrameEquiv]))]
        simp [A, u]
      | 1 =>
        rw [show (prodFrameEquiv ℝ (EuclideanSpace ℝ (Fin 2))).symm
          (Fin.cast h (finCongr finrank_euclideanSpace_fin.symm (1 : Fin 3))) =
          Sum.inr (Fin.cast e₂.symm 0) from
            (Equiv.symm_apply_eq _).2 (Fin.ext (by simp [prodFrameEquiv]))]
        simp [A, w]
      | 2 =>
        rw [show (prodFrameEquiv ℝ (EuclideanSpace ℝ (Fin 2))).symm
          (Fin.cast h (finCongr finrank_euclideanSpace_fin.symm (2 : Fin 3))) =
          Sum.inr (Fin.cast e₂.symm 1) from
            (Equiv.symm_apply_eq _).2 (Fin.ext (by simp [prodFrameEquiv]))]
        simp [A, w]
    ext i j
    simp only [Basis.toMatrix_apply, comp_apply, hi]
    fin_cases i <;> fin_cases j <;> simp [planeFrame]

theorem differential_torusMap (b : EuclideanSpace ℝ (Fin 2)) {k : ℝ}
    (hd : HasMFDerivAt (𝓡 3) (𝓡 3) quotientMapAll (planeLift b).1
      (k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) :
    differential (𝓡 2) (𝓡 3) torusMap (FlatTorus.quot b) = k • planeFrame b := by
  have h₁ := (hd.comp b (hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_planeLift b)))
  have h₂ := (isSmoothEmbedding_torusMap.contMDiff.mdifferentiable (by simp)
    (FlatTorus.quot b)).hasMFDerivAt.comp b (FlatTorus.hasMFDerivAt_quot b)
  have e : quotientMapAll ∘ (fun y => (planeLift y : EuclideanSpace ℝ (Fin 3))) =
      torusMap ∘ FlatTorus.quot := funext fun y => (torusMap_quot y).symm
  rw [e] at h₁
  have h := hasMFDerivAt_unique h₂ h₁
  exact (ContinuousLinearMap.comp_id _).symm.trans h

/-- A vertical vector crosses the torus from the lower to the upper cap and, before a positive
frame of the flat torus, is a positive frame. -/
theorem exists_crossing_vector_torusMap (x : FlatTorus.Space 2) : ∃ ν : EuclideanSpace ℝ (Fin 3),
    (∀ᶠ t : ℝ in 𝓝[>] 0, 0 < ((extChartAt (𝓡 3) (torusMap x)).symm
        (extChartAt (𝓡 3) (torusMap x) (torusMap x) + t • ν)).2.1 2) ∧
    (∀ᶠ t : ℝ in 𝓝[<] 0, ((extChartAt (𝓡 3) (torusMap x)).symm
        (extChartAt (𝓡 3) (torusMap x) (torusMap x) + t • ν)).2.1 2 < 0) ∧
    PreservesOrientation (normalFirstMap (𝓡 3) (𝓡 2) torusMap x ν).toLinearMap
      (prodOrientation realOrientation ((FlatTorus.orientation 2).orient x))
      (dilationOrientation.orient (torusMap x)) := by
  obtain ⟨b, rfl⟩ := FlatTorus.isOpenQuotientMap_quot.surjective x
  obtain ⟨k, hk, hc, hd⟩ := exists_hasMFDerivAt_quotientMapAll (planeLift b)
  rw [torusMap_quot]
  set z := dilationProj (planeLift b)
  set c := extChartAt (𝓡 3) z z
  set ν : EuclideanSpace ℝ (Fin 3) := k • EuclideanSpace.single 2 1
  have hc2 : c 2 = 0 := by
    rw [hc]
    simp [planeLift, CircleProdSphere.polar, equatorPt]
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, c + t • ν ∈ (extChartAt (𝓡 3) z).target := by
    refine (show Continuous fun t : ℝ => c + t • ν by fun_prop).continuousAt.preimage_mem_nhds ?_
    simpa [c] using (isOpen_extChartAt_target (I := 𝓡 3) z).mem_nhds (mem_extChartAt_target z)
  have hz : ∀ t : ℝ, c + t • ν ∈ (extChartAt (𝓡 3) z).target →
      ((extChartAt (𝓡 3) z).symm (c + t • ν)).2.1 2 = ‖c + t • ν‖⁻¹ * (t * k) ∧
        0 < ‖c + t • ν‖⁻¹ := fun t ht => by
    obtain ⟨h0, hq⟩ := extChartAt_symm_apply z ht
    refine ⟨?_, inv_pos.2 (norm_pos_iff.2 h0)⟩
    rw [hq]
    simp [CircleProdSphere.quotientMap, h0, ν, hc2]
  refine ⟨ν, ?_, ?_, ?_⟩
  · filter_upwards [hmem.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
    rw [(hz t ht).1]
    exact mul_pos (hz t ht).2 (mul_pos ht0 hk)
  · filter_upwards [hmem.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
    rw [(hz t ht).1]
    exact mul_neg_of_pos_of_neg (hz t ht).2 (mul_neg_of_neg_of_pos ht0 hk)
  · rw [dilationOrientation_orient]
    have hA : (normalFirstMap (𝓡 3) (𝓡 2) torusMap (FlatTorus.quot b) ν).toLinearMap =
        (k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).toLinearMap ∘ₗ
          ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (2 : Fin 3)
            (1 : ℝ))).coprod (planeFrame b)).toLinearMap := by
      refine LinearMap.ext fun v => ?_
      simp [normalFirstMap, differential_torusMap b hd, ν, smul_comm k]
    rw [hA]
    exact (preservesOrientation_normal_planeFrame b).comp (preservesOrientation_smul_id hk _)

end Canon.CircleSurgery

end
