import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Fields on the three-sphere that are radial near infinity

A smooth field on `ℝ³` that is `p ↦ p` outside a compact set gives, through inverse stereographic
projection, a smooth field on the sphere with a linear zero of index three at the pole.

## Main definitions and results

* `stereoChart`, `antiStereoChart`: the two stereographic charts;
* `sphereField X`: the field on the sphere;
* `contMDiff_sphereField`, `isLinearZero_northPole`, `isLinearZero_toSphereThree`;
* `hasDerivAt_ofSphereThree_comp`: its orbits, read in `ℝ³`, are orbits of `X`;
* `continuous_extendAtPole`: functions with a limit at infinity extend to the sphere.
-/

noncomputable section

open Set Filter Real
open scoped Manifold ContDiff Topology

namespace Canon

open SphereThree

/-- Stereographic projection is smooth away from the north pole. -/
theorem contMDiffOn_ofSphereThree :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ ofSphereThree {northPole}ᶜ := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  have hs : ∀ j : Fin 4, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun q : SphereThree => q.1 j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contMDiff.comp contMDiff_coe_sphere
  have hj : ∀ j : Fin 4,
      ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ (fun q : SphereThree => q.1 j / (1 - q.1 3)) {northPole}ᶜ :=
    fun j => ((contDiff_fst.contDiffOn.div (contDiff_const.sub contDiff_snd).contDiffOn
      fun z (hz : z.2 ≠ 1) => sub_ne_zero.2 hz.symm :
        ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => z.1 / (1 - z.2)) {z | z.2 ≠ 1}).contMDiffOn).comp
      ((hs j).prodMk_space (hs 3)).contMDiffOn
      fun q hq h => hq ((eq_northPole_iff q).2 h)
  have hpi : ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fun q : SphereThree => fun l => ofSphereThree q l) {northPole}ᶜ := by
    refine contMDiffOn_pi_space.2 fun l => ?_
    fin_cases l
    exacts [hj 0, hj 1, hj 2]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.contDiff.contMDiff.comp_contMDiffOn
    hpi

/-- Stereographic projection from the north pole, as a chart. -/
def stereoChart : OpenPartialHomeomorph SphereThree (EuclideanSpace ℝ (Fin 3)) where
  toFun := ofSphereThree
  invFun := toSphereThree
  source := {northPole}ᶜ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' p _ := toSphereThree_ne_northPole p
  left_inv' _ hq := toSphereThree_ofSphereThree hq
  right_inv' p _ := ofSphereThree_toSphereThree p
  open_source := isOpen_compl_singleton
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_ofSphereThree
  continuousOn_invFun := continuous_toSphereThree.continuousOn

/-- Inverse stereographic projection from the south pole. -/
def antiStereo (w : EuclideanSpace ℝ (Fin 3)) : SphereThree := -toSphereThree (-w)

/-- Inverse stereographic projection from the south pole is smooth. -/
theorem contMDiff_antiStereo : ContMDiff (𝓡 3) (𝓡 3) ∞ antiStereo := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  exact contMDiff_neg_sphere.comp (contMDiff_toSphereThree.comp contDiff_neg.contMDiff)

/-- Stereographic projection from the south pole, as a chart. -/
def antiStereoChart : OpenPartialHomeomorph SphereThree (EuclideanSpace ℝ (Fin 3)) where
  toFun q := -ofSphereThree (-q)
  invFun := antiStereo
  source := {-northPole}ᶜ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' p _ := fun h => toSphereThree_ne_northPole (-p) (neg_injective h)
  left_inv' q hq := by
    change -toSphereThree (- -ofSphereThree (-q)) = q
    rw [neg_neg, toSphereThree_ofSphereThree fun h => hq (neg_eq_iff_eq_neg.1 h), neg_neg]
  right_inv' p _ := by
    change -ofSphereThree (- -toSphereThree (-p)) = p
    rw [neg_neg, ofSphereThree_toSphereThree, neg_neg]
  open_source := isOpen_compl_singleton
  open_target := isOpen_univ
  continuousOn_toFun := (continuousOn_ofSphereThree.comp continuous_neg.continuousOn
    fun q (hq : q ∈ ({-northPole}ᶜ : Set SphereThree)) h => hq (neg_eq_iff_eq_neg.1 h)).neg
  continuousOn_invFun := contMDiff_antiStereo.continuous.continuousOn

/-- The chart from the south pole is a smooth chart. -/
theorem antiStereoChart_mem_maximalAtlas :
    antiStereoChart ∈ IsManifold.maximalAtlas (𝓡 3) ∞ SphereThree := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  refine antiStereoChart.mem_maximalAtlas_of_contMDiffOn ?_ contMDiff_antiStereo.contMDiffOn
  exact contDiff_neg.contMDiff.comp_contMDiffOn (contMDiffOn_ofSphereThree.comp
    contMDiff_neg_sphere.contMDiffOn fun q hq h => hq (neg_eq_iff_eq_neg.1 h))

/-- The two inverse projections differ by inversion in the unit sphere. -/
theorem toSphereThree_eq_antiStereo {w : EuclideanSpace ℝ (Fin 3)} (hw : w ≠ 0) :
    toSphereThree ((sqLength w)⁻¹ • w) = antiStereo w := by
  have hs : sqLength w ≠ 0 := by
    intro h
    refine hw (PiLp.ext fun l => ?_)
    simp only [sqLength] at h
    fin_cases l <;> simp <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  have h1 : sqLength ((sqLength w)⁻¹ • w) = (sqLength w)⁻¹ := by
    simp only [sqLength, PiLp.smul_apply, smul_eq_mul] at hs ⊢
    field_simp
  have h2 : sqLength (-w) = sqLength w := by simp [sqLength]
  have h3 := (sqLength_add_one_pos w).ne'
  refine Subtype.ext (PiLp.ext fun i => ?_)
  have h4 : (sqLength w)⁻¹ + 1 = (sqLength w + 1) / sqLength w := by field_simp; ring
  fin_cases i <;> simp [antiStereo, toSphereThree, mk', h1, h2, h4] <;> field_simp
  ring

open scoped Classical in
/-- The field on the sphere that is `X` in stereographic coordinates and zero at the pole. -/
def sphereField (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (q : SphereThree) :
    EuclideanSpace ℝ (Fin 3) :=
  if q = northPole then 0
  else differential (𝓡 3) (𝓡 3) toSphereThree (ofSphereThree q) (X (ofSphereThree q))

variable {X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The field at the pole. -/
@[simp]
theorem sphereField_northPole : sphereField X northPole = 0 := if_pos rfl

/-- The field away from the pole. -/
theorem sphereField_toSphereThree (p : EuclideanSpace ℝ (Fin 3)) :
    sphereField X (toSphereThree p) = differential (𝓡 3) (𝓡 3) toSphereThree p (X p) := by
  rw [sphereField, if_neg (toSphereThree_ne_northPole p), ofSphereThree_toSphereThree]

/-- In stereographic coordinates the field is `X`. -/
theorem differential_ofSphereThree_sphereField {q : SphereThree} (hq : q ≠ northPole) :
    differential (𝓡 3) (𝓡 3) ofSphereThree q (sphereField X q) = X (ofSphereThree q) := by
  have hm : stereoChart.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨contMDiffOn_ofSphereThree.mdifferentiableOn (by simp),
      contMDiff_toSphereThree.contMDiffOn.mdifferentiableOn (by simp)⟩
  have h := DFunLike.congr_fun (hm.comp_symm_deriv (mem_univ (ofSphereThree q)))
    (X (ofSphereThree q))
  change differential (𝓡 3) (𝓡 3) ofSphereThree (toSphereThree (ofSphereThree q))
    (differential (𝓡 3) (𝓡 3) toSphereThree (ofSphereThree q) (X (ofSphereThree q))) = _ at h
  rw [toSphereThree_ofSphereThree hq] at h
  rw [sphereField, if_neg hq]
  exact h

/-- An integral curve that avoids the pole is, in `ℝ³`, an integral curve of `X`. -/
theorem hasDerivAt_ofSphereThree_comp {γ : ℝ → SphereThree} {t : ℝ} (ht : γ t ≠ northPole)
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (sphereField X (γ t)))) :
    HasDerivAt (fun s => ofSphereThree (γ s)) (X (ofSphereThree (γ t))) t := by
  have hd := ((contMDiffOn_ofSphereThree.contMDiffAt
    (isOpen_compl_singleton.mem_nhds ht)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hc : HasFDerivAt (ofSphereThree ∘ γ) ((differential (𝓡 3) (𝓡 3) ofSphereThree (γ t)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (sphereField X (γ t)) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3))) t :=
    hasMFDerivAt_iff_hasFDerivAt.1 (hd.comp t hγ)
  refine hc.hasDerivAt.congr_deriv ?_
  rw [← differential_ofSphereThree_sphereField (X := X) ht]
  simp

/-- The radial field, read at infinity, points to the pole. -/
theorem differential_toSphereThree_self {w : EuclideanSpace ℝ (Fin 3)} (hw : w ≠ 0) :
    differential (𝓡 3) (𝓡 3) toSphereThree ((sqLength w)⁻¹ • w) ((sqLength w)⁻¹ • w) =
      differential (𝓡 3) (𝓡 3) antiStereo w (-w) := by
  set p := (sqLength w)⁻¹ • w
  have hp : HasDerivAt (fun t : ℝ => exp t • p) p 0 := by
    simpa using ((Real.hasDerivAt_exp 0).smul_const p)
  have hv : HasDerivAt (fun t : ℝ => exp (-t) • w) (-w) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).neg).exp.smul_const w)
  have heq : (fun t : ℝ => toSphereThree (exp t • p)) =
      fun t => antiStereo (exp (-t) • w) := funext fun t => by
    have hne : exp (-t) • w ≠ 0 := smul_ne_zero (exp_ne_zero _) hw
    have hs : sqLength (exp (-t) • w) = exp (-t) ^ 2 * sqLength w := by
      simp only [sqLength, PiLp.smul_apply, smul_eq_mul]; ring
    rw [← toSphereThree_eq_antiStereo hne, hs, smul_smul, smul_smul]
    congr 2
    rw [exp_neg, mul_inv, inv_pow, inv_inv]
    field_simp
  have h1 := ((contMDiff_toSphereThree.mdifferentiableAt (x := exp (0 : ℝ) • p)
    (by simp)).hasMFDerivAt).comp (0 : ℝ)
    (hasMFDerivAt_iff_hasFDerivAt.2 hp.hasFDerivAt)
  have h2 := ((contMDiff_antiStereo.mdifferentiableAt (x := exp (-(0 : ℝ)) • w)
    (by simp)).hasMFDerivAt).comp (0 : ℝ)
    (hasMFDerivAt_iff_hasFDerivAt.2 hv.hasFDerivAt)
  simp only [Function.comp_def] at h1 h2
  rw [heq] at h1
  have h := DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (1 : ℝ)
  change differential (𝓡 3) (𝓡 3) toSphereThree (exp (0 : ℝ) • p) ((1 : ℝ) • p) =
    differential (𝓡 3) (𝓡 3) antiStereo (exp (-(0 : ℝ)) • w) ((1 : ℝ) • -w) at h
  simpa using h

/-- Near the pole the field is radial in the chart from the south pole. -/
theorem sphereField_antiStereo {R : ℝ} (hX : ∀ p, R < sqLength p → X p = p)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : sqLength w * (|R| + 1) < 1) :
    sphereField X (antiStereo w) = differential (𝓡 3) (𝓡 3) antiStereo w (-w) := by
  rcases eq_or_ne w 0 with rfl | hne
  · have h0 : antiStereo 0 = northPole := by
      refine Subtype.ext (PiLp.ext fun i => ?_)
      fin_cases i <;> simp [antiStereo, toSphereThree, northPole, mk', sqLength]
    rw [h0, sphereField_northPole, neg_zero, map_zero]
  · have hs : 0 < sqLength w := by
      by_contra h
      refine hne (PiLp.ext fun l => ?_)
      simp only [sqLength] at h
      fin_cases l <;> simp <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
    have h1 : sqLength ((sqLength w)⁻¹ • w) = (sqLength w)⁻¹ := by
      simp only [sqLength, PiLp.smul_apply, smul_eq_mul] at hs ⊢
      field_simp
    have hR : R < (sqLength w)⁻¹ := by
      rw [← one_div, lt_div_iff₀ hs]
      nlinarith [le_abs_self R]
    rw [← toSphereThree_eq_antiStereo hne, sphereField_toSphereThree, hX _ (h1.symm ▸ hR),
      differential_toSphereThree_self hne]

/-- The open set of small vectors on which the field is radial. -/
theorem eventually_sqLength_mul_lt (c : ℝ) :
    ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), sqLength w * c < 1 := by
  have hc : Continuous fun w : EuclideanSpace ℝ (Fin 3) => sqLength w * c := by
    unfold sqLength; fun_prop
  exact (hc.tendsto 0).eventually_lt_const (by simp [sqLength])

/-- The field is smooth. -/
theorem contMDiff_sphereField (hs : ContDiff ℝ ∞ X) {R : ℝ}
    (hX : ∀ p, R < sqLength p → X p = p) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun q => (⟨q, sphereField X q⟩ : TangentBundle (𝓡 3) SphereThree) := by
  intro q
  by_cases hq : q = northPole
  · subst hq
    let V : EuclideanSpace ℝ (Fin 3) → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
      fun w => ⟨w, -w⟩
    have hV : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ V :=
      contMDiff_vectorSpace_iff_contDiff.2 contDiff_neg
    have hsrc : northPole ∈ antiStereoChart.source := by
      intro h
      have := congrArg (fun z : SphereThree => z.1 3) (mem_singleton_iff.1 h)
      simp [northPole, mk'] at this
      norm_num at this
    have h0 : antiStereoChart northPole = 0 := by
      change -ofSphereThree (-northPole) = 0
      ext i; fin_cases i <;> simp [ofSphereThree, northPole, mk']
    have hc := contMDiffOn_of_mem_maximalAtlas antiStereoChart_mem_maximalAtlas
    have h1 := ((contMDiff_antiStereo.contMDiff_tangentMap (m := ∞) (by simp)).comp hV).contMDiffAt
      |>.comp northPole (hc.contMDiffAt (antiStereoChart.open_source.mem_nhds hsrc))
    refine h1.congr_of_eventuallyEq ?_
    have h2 := (antiStereoChart.continuousAt hsrc).eventually_mem
      (h0.symm ▸ eventually_sqLength_mul_lt (|R| + 1))
    filter_upwards [antiStereoChart.open_source.mem_nhds hsrc, h2] with q hq hsmall
    have e : antiStereo (antiStereoChart q) = q := antiStereoChart.left_inv hq
    refine Bundle.TotalSpace.ext e.symm (heq_of_eq ?_)
    change sphereField X q = differential (𝓡 3) (𝓡 3) antiStereo (antiStereoChart q) _
    conv_lhs => rw [← e]
    exact sphereField_antiStereo hX hsmall
  · let V : EuclideanSpace ℝ (Fin 3) → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
      fun p => ⟨p, X p⟩
    have hV : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ V := contMDiff_vectorSpace_iff_contDiff.2 hs
    have hnhds : ({northPole}ᶜ : Set SphereThree) ∈ 𝓝 q := isOpen_compl_singleton.mem_nhds hq
    have h1 := ((contMDiff_toSphereThree.contMDiff_tangentMap (m := ∞) (by simp)).comp
      hV).contMDiffAt |>.comp q (contMDiffOn_ofSphereThree.contMDiffAt hnhds)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with z hz
    refine Bundle.TotalSpace.ext (toSphereThree_ofSphereThree hz).symm (heq_of_eq ?_)
    exact if_neg hz

/-- The pole is a zero at which all three rates are negative. -/
theorem isLinearZero_northPole {R : ℝ} (hX : ∀ p, R < sqLength p → X p = p) :
    IsLinearZero (sphereField X) northPole 3 := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_sqLength_mul_lt (|R| + 1))
  set φ := antiStereoChart ≫ₕ OpenPartialHomeomorph.ofSet (Metric.ball 0 ε) Metric.isOpen_ball
  have hc := antiStereoChart_mem_maximalAtlas
  have h0 : antiStereo 0 = northPole := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i <;> simp [antiStereo, toSphereThree, northPole, mk', sqLength]
  have hp : antiStereoChart northPole = 0 := by
    rw [← h0]; exact antiStereoChart.right_inv (mem_univ _)
  refine ⟨le_rfl, φ, φ.mem_maximalAtlas_of_contMDiffOn
    ((contMDiffOn_of_mem_maximalAtlas hc).mono inter_subset_left)
    (contMDiff_antiStereo.contMDiffOn), ⟨?_, ?_⟩, hp, fun q hq l => ?_⟩
  · exact h0 ▸ antiStereoChart.map_target (mem_univ 0)
  · simpa [hp] using hε
  · have hm : antiStereoChart.MDifferentiable (𝓡 3) (𝓡 3) :=
      ⟨(contMDiffOn_of_mem_maximalAtlas hc).mdifferentiableOn (by simp),
        contMDiff_antiStereo.contMDiffOn.mdifferentiableOn (by simp)⟩
    have e : antiStereo (antiStereoChart q) = q := antiStereoChart.left_inv hq.1
    have h := DFunLike.congr_fun (hm.comp_symm_deriv (mem_univ (antiStereoChart q)))
      (-antiStereoChart q)
    change differential (𝓡 3) (𝓡 3) antiStereoChart (antiStereo (antiStereoChart q))
      (differential (𝓡 3) (𝓡 3) antiStereo (antiStereoChart q) (-antiStereoChart q)) = _ at h
    rw [← sphereField_antiStereo hX (hball (by simpa using hq.2)), e] at h
    change differential (𝓡 3) (𝓡 3) antiStereoChart q (sphereField X q) l = _
    rw [h]
    simp [morseSign, l.isLt]
    rfl

/-- A point near which the field is linear in linear coordinates is a linear zero. -/
theorem isLinearZero_toSphereThree {p : EuclideanSpace ℝ (Fin 3)} {i : ℕ} {ε : ℝ} (hi : i ≤ 3)
    (hε : 0 < ε) (L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hX : ∀ x ∈ Metric.ball p ε, ∀ l, L (X x) l = morseSign i l * L (x - p) l) :
    IsLinearZero (sphereField X) (toSphereThree p) i := by
  set φ := (stereoChart ≫ₕ OpenPartialHomeomorph.ofSet (Metric.ball p ε) Metric.isOpen_ball)
    |>.transHomeomorph ((Homeomorph.addRight (-p)).trans L.toHomeomorph)
  have hfun : ⇑φ = fun q => L (ofSphereThree q + -p) := rfl
  have haff : ContMDiff (𝓡 3) (𝓡 3) ∞ fun x : EuclideanSpace ℝ (Fin 3) => L (x + -p) :=
    (L.contDiff.comp (contDiff_id.add contDiff_const)).contMDiff
  refine ⟨hi, φ, φ.mem_maximalAtlas_of_contMDiffOn
    (haff.comp_contMDiffOn (contMDiffOn_ofSphereThree.mono fun q hq => hq.1))
    (contMDiff_toSphereThree.comp
      ((contDiff_id.add contDiff_const).comp L.symm.contDiff).contMDiff).contMDiffOn,
    ⟨toSphereThree_ne_northPole p, ?_⟩, ?_, fun q hq l => ?_⟩
  · simpa [stereoChart, ofSphereThree_toSphereThree] using hε
  · simp [hfun, ofSphereThree_toSphereThree]
  · have hq1 : q ≠ northPole := hq.1
    have hq2 : ofSphereThree q ∈ Metric.ball p ε := hq.2
    have hd : differential (𝓡 3) (𝓡 3) φ q = (L : _ →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
        (differential (𝓡 3) (𝓡 3) ofSphereThree q) := by
      have h1 : HasFDerivAt (fun x => L (x + -p)) (L : _ →L[ℝ] EuclideanSpace ℝ (Fin 3))
          (ofSphereThree q) := L.hasFDerivAt.comp _ ((hasFDerivAt_id _).add_const (-p))
      exact ((hasMFDerivAt_iff_hasFDerivAt.2 h1).comp q
        ((contMDiffOn_ofSphereThree.contMDiffAt
          (isOpen_compl_singleton.mem_nhds hq1)).mdifferentiableAt
            (by simp)).hasMFDerivAt).mfderiv
    rw [hd, ContinuousLinearMap.comp_apply, differential_ofSphereThree_sphereField hq1, hfun]
    simpa [sub_eq_add_neg] using hX _ hq2 l

open scoped Classical in
/-- A function on `ℝ³` together with its value at the pole, as a function on the sphere. -/
def extendAtPole (f : EuclideanSpace ℝ (Fin 3) → ℝ) (a : ℝ) (q : SphereThree) : ℝ :=
  if q = northPole then a else f (ofSphereThree q)

/-- A continuous function with the limit `a` at infinity extends continuously. -/
theorem continuous_extendAtPole {f : EuclideanSpace ℝ (Fin 3) → ℝ} {a : ℝ} (hf : Continuous f)
    (ha : Tendsto f (cocompact _) (𝓝 a)) : Continuous (extendAtPole f a) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq : q = northPole
  · subst hq
    intro U hU
    rw [extendAtPole, if_pos rfl] at hU
    obtain ⟨K, hK, hKU⟩ := mem_cocompact.1 (ha hU)
    refine mem_map.2 (mem_of_superset ((hK.image continuous_toSphereThree).isClosed.isOpen_compl
      |>.mem_nhds fun ⟨p, _, hp⟩ => toSphereThree_ne_northPole p hp) fun z hz => ?_)
    by_cases h : z = northPole
    · simpa [extendAtPole, h] using mem_of_mem_nhds hU
    · simp only [mem_preimage, extendAtPole, if_neg h]
      exact hKU fun hmem => hz ⟨_, hmem, toSphereThree_ofSphereThree h⟩
  · refine (hf.continuousAt.comp ((continuousOn_ofSphereThree).continuousAt
      (isOpen_compl_singleton.mem_nhds hq))).congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hq] with z hz
    simp only [extendAtPole, Function.comp_apply]
    exact (if_neg (show z ≠ northPole from hz)).symm

end Canon
