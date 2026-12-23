/-
The torus of revolution in three-space over the point, as an object of the site of submersions
with fibres of dimension two over cartesian spaces, for the site of ordinary smooth manifolds.
-/
import Canon.Lemmas.Manifold.StructuredPlane
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The torus in three-space over the point

For the site of ordinary smooth manifolds (`StructuredManifoldSite.Sanity.manSite`) this file
provides the torus `torusMan`, diffeomorphic to the product of two circles by `torusDiffeo`,
with the three coordinates `torusCoord` of its embedding into three-space as the surface got by
revolving the circle of radius `1/2` around the centre `(2, 0, 0)` about the third axis, and

* the object `torusOverPoint` of `manSite.FEmb 2` given by the map of the torus to the point;
* `exists_mfderiv_torusCoord_eq`: the differential of the first two coordinates is onto except
  on the two equators, where the squared distance from the axis is `9/4` or `25/4`, and there
  each of the two coordinates has a nonzero differential where the other one does not vanish.
-/

open CategoryTheory Limits Topology Set Filter
open scoped Manifold ContDiff

noncomputable section

namespace StructuredManifoldSite.Sanity

open SmallSmoothManifoldCat.Sanity

attribute [local instance] finrank_real_complex_fact'

/-- An injection of the product of two circles into the line, which names its points. -/
def torusInj (w : Circle × Circle) : ℝ :=
  nonempty_prod_embedding.some (nonempty_prod_embedding.some ((w.1 : ℂ).re, (w.1 : ℂ).im),
    nonempty_prod_embedding.some ((w.2 : ℂ).re, (w.2 : ℂ).im))

/-- The map `torusInj` of the product of two circles to the line is injective. -/
theorem torusInj_injective : Function.Injective torusInj := by
  intro v w h
  have h' := nonempty_prod_embedding.some.injective h
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h'
  exact Prod.ext (Circle.ext (Complex.ext h'.1.1 h'.1.2)) (Circle.ext (Complex.ext h'.2.1 h'.2.2))

/-- The torus, as a small smooth manifold. -/
abbrev torusMan : SmallSmoothManifoldCat :=
  ofEmbedding ((𝓡 1).prod (𝓡 1)) 2 (prodModelEquiv 1 1) torusInj torusInj_injective

/-- The torus is diffeomorphic to the product of two circles. -/
def torusDiffeo : Diffeomorph (𝓡 2) ((𝓡 1).prod (𝓡 1)) torusMan (Circle × Circle) ∞ :=
  ofEmbedding.diffeo _ _ _ _ _

instance : CompactSpace torusMan :=
  torusDiffeo.toHomeomorph.symm.compactSpace

/-- The map of the torus to the point. -/
def torusToPoint : torusMan ⟶ point := ContMDiffMap.const default

theorem circle_chartAt_target (w : Circle) :
    (chartAt (EuclideanSpace ℝ (Fin 1)) w).target = univ :=
  stereographic'_target _

/-- Every point of the torus lies in the range of an open embedding of the plane: the chart
around it is onto, being a pair of stereographic projections. -/
theorem exists_isOpenEmbedding_planeMan_torusMan (x : torusMan) :
    ∃ a : planeMan ⟶ torusMan, Manifold.IsSmoothOpenEmbedding a ∧ x ∈ range a := by
  set c := chartAt (EuclideanSpace ℝ (Fin 2)) x with hc
  have htgt : c.target = univ := by
    rw [hc, ofEmbedding.chartAt_eq]
    ext y
    simp [prodChartedSpace_chartAt, circle_chartAt_target]
  have hs : ∀ y, c.symm y ∈ c.source := fun y => c.map_target (htgt ▸ mem_univ y)
  let P : PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) torusMan ∞ :=
    { toPartialEquiv := c.symm.toPartialEquiv
      open_source := c.symm.open_source
      open_target := c.symm.open_target
      contMDiffOn_toFun := contMDiffOn_chart_symm
      contMDiffOn_invFun := contMDiffOn_chart }
  have hP : ContMDiff (𝓡 2) (𝓡 2) ∞ c.symm := by
    have h := contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) (x := x)
    rw [← hc, htgt] at h
    exact contMDiffOn_univ.1 h
  refine ⟨⟨c.symm ∘ planeDiffeo, hP.comp planeDiffeo.contMDiff⟩, ⟨?_, fun z => ?_⟩,
    planeDiffeo.symm (c x), ?_⟩
  · refine (c.symm.isOpenEmbedding ?_).comp planeDiffeo.toHomeomorph.isOpenEmbedding
    rw [OpenPartialHomeomorph.symm_source, htgt]
  · exact IsLocalDiffeomorphAt.comp (hf := planeDiffeo.isLocalDiffeomorph z)
      (hg := (⟨P, show planeDiffeo z ∈ c.target from htgt ▸ mem_univ _, fun _ _ => rfl⟩ :
        IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ c.symm (planeDiffeo z)))
  · show c.symm (planeDiffeo (planeDiffeo.symm (c x))) = x
    rw [Diffeomorph.apply_symm_apply]
    exact c.left_inv (mem_chart_source _ x)

/-- The map of the torus to the point is a submersion with fibres of dimension two for the site
of smooth manifolds. -/
theorem isSubmersion_torusToPoint :
    StructuredManifoldSite.IsSubmersion (S := manSite) 2 torusToPoint := by
  refine generate_mem_topology _ (fun _ _ h => h.1) fun x => ?_
  obtain ⟨a, ha, hx⟩ := exists_isOpenEmbedding_planeMan_torusMan x
  exact ⟨planeMan, a, ⟨(manSite_isOpenEmbedding_iff _).2 ha, planeMan, point, 𝟙 _, planeProdPoint,
    ⟨planeDiffeo⟩, ⟨0, point_isDiffeomorphicEuclidean_zero⟩,
    (manSite_isOpenEmbedding_iff _).2 (isOpenEmbedding_id _), isTerminalPoint.hom_ext _ _⟩, hx⟩

/-- The torus over the point: a submersion with fibres of dimension two. -/
def torusOverPoint : manSite.FEmb 2 :=
  ⟨⟨Arrow.mk torusToPoint, isSubmersion_torusToPoint,
    ⟨0, point_isDiffeomorphicEuclidean_zero⟩⟩⟩

/-- The distance of a point of the torus from the axis. -/
def torusRadius (z : torusMan) : ℝ := 2 + ((torusDiffeo z).2 : ℂ).re / 2

/-- The coordinates in three-space of a point of the torus. -/
def torusCoord (i : Fin 3) (z : torusMan) : ℝ :=
  ![torusRadius z * ((torusDiffeo z).1 : ℂ).re, torusRadius z * ((torusDiffeo z).1 : ℂ).im,
    ((torusDiffeo z).2 : ℂ).im / 2] i

/-- The distance of a point of the torus from the axis is at least `3/2`. -/
theorem le_torusRadius (z : torusMan) : 3 / 2 ≤ torusRadius z := by
  have h := (abs_le.1 ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe (torusDiffeo z).2))).1
  rw [torusRadius]
  linarith

/-- The distance of a point of the torus from the axis is at most `5/2`. -/
theorem torusRadius_le (z : torusMan) : torusRadius z ≤ 5 / 2 := by
  have h := (abs_le.1 ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe (torusDiffeo z).2))).2
  rw [torusRadius]
  linarith

theorem re_sq_add_im_sq (w : Circle) : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe w
  rw [Complex.normSq_apply] at h
  linarith

/-- The first two coordinates of a point of the torus give its distance from the axis. -/
theorem torusCoord_zero_sq_add_one_sq (z : torusMan) :
    torusCoord 0 z ^ 2 + torusCoord 1 z ^ 2 = torusRadius z ^ 2 := by
  show (torusRadius z * _) ^ 2 + (torusRadius z * _) ^ 2 = _
  linear_combination torusRadius z ^ 2 * re_sq_add_im_sq (torusDiffeo z).1

/-- The first two coordinates of the points of the torus are at most `5/2` in absolute value. -/
theorem abs_torusCoord_le (i : Fin 2) (z : torusMan) : |torusCoord i.castSucc z| ≤ 5 / 2 := by
  have h := torusCoord_zero_sq_add_one_sq z
  have h' : torusRadius z ^ 2 ≤ (5 / 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith [le_torusRadius z]) (torusRadius_le z) 2
  refine abs_le_of_sq_le_sq ?_ (by norm_num)
  fin_cases i
  · show torusCoord 0 z ^ 2 ≤ _
    linarith [sq_nonneg (torusCoord 1 z)]
  · show torusCoord 1 z ^ 2 ≤ _
    linarith [sq_nonneg (torusCoord 0 z)]

/-- The three coordinates embed the torus into three-space. -/
theorem torusCoord_injective : Function.Injective fun z i => torusCoord i z := by
  intro z w h
  have h0 : torusRadius z * _ = torusRadius w * _ := congrFun h 0
  have h1 : torusRadius z * _ = torusRadius w * _ := congrFun h 1
  have h2 : ((torusDiffeo z).2 : ℂ).im / 2 = ((torusDiffeo w).2 : ℂ).im / 2 := congrFun h 2
  have hr : torusRadius z = torusRadius w := by
    refine (pow_left_inj₀ (by linarith [le_torusRadius z]) (by linarith [le_torusRadius w])
      two_ne_zero).1 ?_
    rw [← torusCoord_zero_sq_add_one_sq, ← torusCoord_zero_sq_add_one_sq]
    exact congrArg₂ (fun a b : ℝ => a ^ 2 + b ^ 2) h0 h1
  have hne : torusRadius z ≠ 0 := by linarith [le_torusRadius z]
  rw [← hr] at h0 h1
  have h3 : 2 + ((torusDiffeo z).2 : ℂ).re / 2 = 2 + ((torusDiffeo w).2 : ℂ).re / 2 := hr
  have hp : torusDiffeo z = torusDiffeo w := Prod.ext
    (Circle.ext (Complex.ext (mul_left_cancel₀ hne h0) (mul_left_cancel₀ hne h1)))
    (Circle.ext (Complex.ext (by linarith) (by linarith)))
  exact torusDiffeo.injective hp

/-- The coordinates of the torus in three-space are smooth. -/
theorem contMDiff_torusCoord (i : Fin 3) : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (torusCoord i) := by
  have hcoe : ContMDiff (M := Circle) (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w => (w : ℂ)) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1)
  have h1 : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun z : torusMan => ((torusDiffeo z).1 : ℂ) :=
    hcoe.comp (contMDiff_fst.comp torusDiffeo.contMDiff)
  have h2 : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun z : torusMan => ((torusDiffeo z).2 : ℂ) :=
    hcoe.comp (contMDiff_snd.comp torusDiffeo.contMDiff)
  let F : Fin 3 → ℂ × ℂ → ℝ := ![fun w => (2 + Complex.reCLM w.2 / 2) * Complex.reCLM w.1,
    fun w => (2 + Complex.reCLM w.2 / 2) * Complex.imCLM w.1, fun w => Complex.imCLM w.2 / 2]
  have hF : ContDiff ℝ ∞ (F i) := by
    fin_cases i
    · show ContDiff ℝ ∞ fun w : ℂ × ℂ => (2 + Complex.reCLM w.2 / 2) * Complex.reCLM w.1
      fun_prop
    · show ContDiff ℝ ∞ fun w : ℂ × ℂ => (2 + Complex.reCLM w.2 / 2) * Complex.imCLM w.1
      fun_prop
    · show ContDiff ℝ ∞ fun w : ℂ × ℂ => Complex.imCLM w.2 / 2
      fun_prop
  have he : torusCoord i = F i ∘ fun z => (((torusDiffeo z).1 : ℂ), ((torusDiffeo z).2 : ℂ)) := by
    funext z
    fin_cases i <;> rfl
  rw [he]
  exact hF.contMDiff.comp (h1.prodMk_space h2)

/-- The value of a differential along a curve is the derivative of the composite. -/
theorem exists_mfderiv_eq_of_hasDerivAt {M : SmallSmoothManifoldCat} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : M → E}
    (hf : ContMDiff (𝓡 M.dim) 𝓘(ℝ, E) ∞ f) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 M.dim) ∞ γ) {w : E} {t : ℝ} (hd : HasDerivAt (f ∘ γ) w t) :
    ∃ v : TangentSpace (𝓡 M.dim) (γ t), mfderiv (𝓡 M.dim) 𝓘(ℝ, E) f (γ t) v = w := by
  refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡 M.dim) γ t (1 : ℝ), ?_⟩
  have h := (hf.mdifferentiableAt (x := γ t) (by simp)).hasMFDerivAt.comp t
    (hγ.mdifferentiableAt (x := t) (by simp)).hasMFDerivAt
  have h' := hasMFDerivAt_unique h hd.hasFDerivAt.hasMFDerivAt
  exact (DFunLike.congr_fun h' (1 : ℝ)).trans
    (show ContinuousLinearMap.toSpanSingleton ℝ w (1 : ℝ) = w by simp)

theorem hasDerivAt_mul_circleExp (w : Circle) (a : ℝ) :
    HasDerivAt (fun t => ((w * Circle.exp (a * t) : Circle) : ℂ)) (w * (a * Complex.I)) 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).const_mul a).ofReal_comp.mul_const Complex.I).cexp.const_mul
    (w : ℂ)
  simpa using h

/-- The first two coordinates of the torus change with arbitrary rates along a curve, unless the
point lies on an equator. -/
theorem exists_curve_torusCoord (z : torusMan) (W : Fin 2 → ℝ)
    (hW : ((torusDiffeo z).2 : ℂ).im ≠ 0 ∨
      torusCoord 0 z * W 0 + torusCoord 1 z * W 1 = 0) :
    ∃ γ : ℝ → torusMan, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ ∧ γ 0 = z ∧
      ∀ i : Fin 2, HasDerivAt (fun t => torusCoord i.castSucc (γ t)) (W i) 0 := by
  set c := ((torusDiffeo z).1 : ℂ).re with hc
  set s := ((torusDiffeo z).1 : ℂ).im with hs
  set s' := ((torusDiffeo z).2 : ℂ).im with hs'
  have hr : torusRadius z ≠ 0 := by linarith [le_torusRadius z]
  have hcs : c ^ 2 + s ^ 2 = 1 := re_sq_add_im_sq _
  let α := (c * W 1 - s * W 0) / torusRadius z
  let β := -2 * (c * W 0 + s * W 1) / s'
  have hβ : β * s' = -2 * (c * W 0 + s * W 1) := by
    rcases eq_or_ne s' 0 with h | h
    · have h0 : torusRadius z * c * W 0 + torusRadius z * s * W 1 = 0 :=
        hW.resolve_left (fun h' => h' h)
      have h0' : c * W 0 + s * W 1 = 0 := by
        refine mul_left_cancel₀ hr ?_
        linear_combination h0
      rw [h0', h]
      ring
    · exact div_mul_cancel₀ _ h
  refine ⟨fun t => torusDiffeo.symm ((torusDiffeo z).1 * Circle.exp (α * t),
    (torusDiffeo z).2 * Circle.exp (β * t)), ?_, ?_, ?_⟩
  · refine torusDiffeo.symm.contMDiff.comp (ContMDiff.prodMk ?_ ?_) <;>
      exact contMDiff_const.mul (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff)
  · simp
  have h1 := hasDerivAt_mul_circleExp (torusDiffeo z).1 α
  have h2 := hasDerivAt_mul_circleExp (torusDiffeo z).2 β
  have hre := fun {f : ℝ → ℂ} {f' : ℂ} (h : HasDerivAt f f' 0) =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  have him := fun {f : ℝ → ℂ} {f' : ℂ} (h : HasDerivAt f f' 0) =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  have hd0 := (((hre h2).div_const 2).const_add 2).mul (hre h1)
  have hd1 := (((hre h2).div_const 2).const_add 2).mul (him h1)
  simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, mul_zero,
    Circle.exp_zero, mul_one, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im] at hd0 hd1
  have hα : torusRadius z * α = c * W 1 - s * W 0 := mul_div_cancel₀ _ hr
  have hR : 2 + ((torusDiffeo z).2 : ℂ).re / 2 = torusRadius z := rfl
  intro i
  fin_cases i
  · refine (hd0.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · rw [hR, ← hc, ← hs, ← hs']
      show _ = W 0
      linear_combination (-c / 2) * hβ - s * hα + W 0 * hcs
    · show torusCoord 0 _ = _
      simp [torusCoord, torusRadius, Pi.mul_apply]
  · refine (hd1.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · rw [hR, ← hc, ← hs, ← hs']
      show _ = W 1
      linear_combination (-s / 2) * hβ + c * hα + W 1 * hcs
    · show torusCoord 1 _ = _
      simp [torusCoord, torusRadius, Pi.mul_apply]

/-- The differential of a family of the first two coordinates of the torus, shifted by constants,
reaches every value allowed off the equators. -/
theorem exists_mfderiv_torusCoord_eq {ι : Type} [Fintype ι] (k : ι → Fin 2) (a : ι → ℝ)
    (z : torusMan) (W : Fin 2 → ℝ)
    (hW : ((torusDiffeo z).2 : ℂ).im ≠ 0 ∨
      torusCoord 0 z * W 0 + torusCoord 1 z * W 1 = 0) :
    ∃ v : TangentSpace (𝓡 2) z,
      mfderiv (𝓡 2) 𝓘(ℝ, ι → ℝ) (fun z i => torusCoord (k i).castSucc z - a i) z v =
        fun i => W (k i) := by
  obtain ⟨γ, hγ, rfl, hd⟩ := exists_curve_torusCoord z W hW
  exact exists_mfderiv_eq_of_hasDerivAt (M := torusMan)
    (contMDiff_pi_space.2 fun i =>
      (contMDiff_torusCoord (k i).castSucc).sub contMDiff_const) hγ
    (hasDerivAt_pi.2 fun i => (hd (k i)).sub_const (a i))

end StructuredManifoldSite.Sanity
