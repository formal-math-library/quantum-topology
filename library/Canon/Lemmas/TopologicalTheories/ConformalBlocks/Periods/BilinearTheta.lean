/-
The holomorphic forms of the classes of the first cohomology of a complex curve.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.BilinearExact
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.LoopsExact
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Closed
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Dbar

/-!
# The holomorphic form of a class

The closed real form of a class `a` of the first cohomology is twice the real part of a
holomorphic form `Θ a` plus an exact form.  The period of a holomorphic form `h` on `a` is then
`-2 i ∫ conj (Θ a) h`.

## Main results

* `FarTopology.ConformalBlocks.integral_fieldWedge_covectorOfForm`: products with real forms.
* `FarTopology.ConformalBlocks.exists_holomorphic_classRepresentatives`: the additive map `Θ`.
-/

open Set Filter AlgebraicTopology BordismB StableMappingClass.Moduli
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

/-- The real part of a product, as a real bilinear map. -/
def reMul : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.reCLM).comp (ContinuousLinearMap.mul ℝ ℂ)

/-- The value of `reMul`. -/
@[simp] theorem reMul_apply (u v : ℂ) : reMul u v = (u * v).re :=
  rfl

section Pairing

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]

/-- The pairing is linear in the holomorphic form. -/
theorem formPairing_smul_right (c : ℂ) (σ h : atlas ℂ X → ℂ → ℂ) :
    formPairing σ (c • h) = c * formPairing σ h := by
  rw [formPairing, formPairing, ← integralForm_smul]
  congr 1
  funext e z
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The pairing is additive in the conjugated form. -/
theorem formPairing_conj_add {θ θ' k : atlas ℂ X → ℂ → ℂ} (hθ : θ ∈ realClosedForms X)
    (hθ' : θ' ∈ realClosedForms X) (hk : k ∈ RiemannSurface.holomorphicOneForms X) :
    formPairing (fun e z => conj ((θ + θ') e z)) k =
      formPairing (fun e z => conj (θ e z)) k + formPairing (fun e z => conj (θ' e z)) k := by
  rw [formPairing, formPairing, formPairing, ← integralForm_add
    (isDensity_zeroOne_mul (conj_mem_zeroOneForms hθ) hk)
    (isDensity_zeroOne_mul (conj_mem_zeroOneForms hθ') hk)]
  congr 1
  funext e z
  simp [add_mul]

end Pairing

variable {S : BordismB.ClosedOrientedManifold 2}

section Field

variable [ChartedSpace ℂ S.carrier]

/-- The real field `2 Re (θ dz)` of a family of coefficients. -/
def realField : (atlas ℂ S.carrier → ℂ → ℂ) →ₗ[ℝ] CovectorField S.carrier where
  toFun θ y := ((2 : ℝ) • Complex.ofRealCLM.comp Complex.reCLM).comp (covectorOfForm θ y)
  map_add' θ θ' := funext fun y => by
    rw [map_add, Pi.add_apply, ContinuousLinearMap.comp_add]
    rfl
  map_smul' r θ := funext fun y => ContinuousLinearMap.ext fun v => by
    have h : covectorOfForm (r • θ) y v = (r : ℂ) * covectorOfForm θ y v := by
      rw [← Complex.coe_smul, map_smul]
      rfl
    show (2 : ℝ) • ((covectorOfForm (r • θ) y v).re : ℂ) =
      r • ((2 : ℝ) • ((covectorOfForm θ y v).re : ℂ))
    rw [h, Complex.re_ofReal_mul]
    simp [Complex.real_smul]
    ring

/-- The value of the real field. -/
theorem realField_apply (θ : atlas ℂ S.carrier → ℂ → ℂ) (y : S.carrier)
    (v : TangentSpace (𝓡 2) y) :
    realField θ y v = ((2 * (covectorOfForm θ y v).re : ℝ) : ℂ) :=
  (Complex.real_smul (x := 2)).trans (Complex.ofReal_mul _ _).symm

/-- The real field is the field plus its conjugate. -/
theorem realField_eq (θ : atlas ℂ S.carrier → ℂ → ℂ) :
    realField θ = covectorOfForm θ +
      fun y => Complex.conjCLE.toContinuousLinearMap.comp (covectorOfForm θ y) :=
  funext fun y => ContinuousLinearMap.ext fun v => by
    rw [realField_apply]
    exact (Complex.add_conj _).symm

/-- A function smooth for the complex charts is smooth on the surface. -/
theorem contMDiff_of_contMDiff_complex
    (hs : ∀ e ∈ atlas ℂ S.carrier, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source) [RiemannSurface S.carrier]
    {H : S.carrier → ℝ} (hH : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ H := fun y => by
  let e : atlas ℂ S.carrier := chartMem y
  have hy : y ∈ e.1.source := mem_chart_source ℂ y
  have h := (contDiffAt_chartReading isOpen_univ hH.contMDiffOn e.2 (e.1.map_source hy)
    (mem_univ _)).1.contMDiffAt
  refine (h.comp y ((hs e.1 e.2).contMDiffAt (e.1.open_source.mem_nhds hy))).congr_of_eventuallyEq ?_
  filter_upwards [e.1.open_source.mem_nhds hy] with x hx
  exact (congrArg H (e.1.left_inv hx)).symm

variable [RiemannSurface S.carrier] (hC : HasRegularCharts S.carrier)
  (hs : ∀ e ∈ atlas ℂ S.carrier, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)
  {θ h : atlas ℂ S.carrier → ℂ → ℂ}

include hC in
/-- The differential of a smooth real function is the real field of its `∂`. -/
theorem coordinateDifferential_eq_realField {H : S.carrier → ℝ}
    (hH : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H) (y : S.carrier) :
    coordinateDifferential (fun x => (H x : ℂ)) y = realField (del fun x => (H x : ℂ)) y := by
  rw [mfderiv_eq_covector hC ((isSmoothFunction_ofReal hH).differentiableAt (chartMem y)
    (mem_chart_target ℂ y)), dbar_ofReal hH, covectorOfConjForm_conj, realField_eq]
  rfl

include hC hs in
/-- The real field of `∂H` has the primitive `H`. -/
theorem isPrimitiveOn_realField_del {H : S.carrier → ℝ} (hH : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H) :
    IsPrimitiveOn (realField (del fun x => (H x : ℂ))) univ fun x => (H x : ℂ) :=
  ⟨isOpen_univ,
    (Complex.ofRealCLM.contMDiff.comp (contMDiff_of_contMDiff_complex hs hH)).contMDiffOn,
    fun y _ => (coordinateDifferential_eq_realField hC hH y).symm⟩

include hC hs in
/-- The real field of a holomorphic family is closed, with periods twice the real parts. -/
theorem isClosedField_realField (hθ : θ ∈ RiemannSurface.holomorphicOneForms S.carrier) :
    ∃ hr : IsClosedField (realField θ), ∀ c, hr.periodMap c =
      ((2 * ((isClosedField_of_mem_holomorphicForms hC hs
        (covectorOfForm_mem hC hθ)).periodMap c).re : ℝ) : ℂ) := by
  have hc := isClosedField_of_mem_holomorphicForms hC hs (covectorOfForm_mem hC hθ)
  have key : ∀ (ψ : CovectorField S.carrier) (hψ : IsClosedField ψ),
      ψ = covectorOfForm θ + (fun y => Complex.conjCLE.toContinuousLinearMap.comp
        (covectorOfForm θ y)) → ∀ c, hψ.periodMap c = ((2 * (hc.periodMap c).re : ℝ) : ℂ) := by
    rintro ψ hψ rfl c
    rw [show hψ.periodMap c = (hc.add hc.conj).periodMap c from rfl, hc.periodMap_add hc.conj,
      hc.periodMap_conj, Complex.add_conj]
  exact ⟨realField_eq θ ▸ hc.add hc.conj, key _ _ (realField_eq θ)⟩

include hC hs in
/-- **A holomorphic family with an exact real field vanishes.** -/
theorem eq_zero_of_isPrimitiveOn_realField (hθ : θ ∈ RiemannSurface.holomorphicOneForms S.carrier)
    {F : S.carrier → ℂ} (hF : IsPrimitiveOn (realField θ) univ F)
    (hre : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ fun x => (F x).re) : θ = 0 := by
  have hdel : θ = del fun x => ((F x).re : ℂ) := by
    funext e z
    by_cases hz : z ∈ e.1.target
    · have hy := e.1.map_target hz
      set H : S.carrier → ℝ := fun x => (F x).re
      have hd := isPrimitiveOn_realField_del hC hs hre
      have htr : ∀ {η : atlas ℂ S.carrier → ℂ → ℂ}, (∀ a b : atlas ℂ S.carrier,
          ∀ w ∈ (b.1.symm.trans a.1).source,
            η b w = η a ((b.1.symm.trans a.1) w) * deriv (b.1.symm.trans a.1) w) → ∀ v,
          realField η (e.1.symm z) v =
            ((2 * (η e z * coordinateDifferential e.1 (e.1.symm z) v).re : ℝ) : ℂ) := by
        intro η hη v
        rw [realField_apply, covectorOfForm_apply hC (fun a b w hw _ => hη a b w hw) e hy v,
          e.1.right_inv hz]
      have heq : ∀ v, (θ e z * coordinateDifferential e.1 (e.1.symm z) v).re =
          (del (fun x => (H x : ℂ)) e z * coordinateDifferential e.1 (e.1.symm z) v).re := by
        intro v
        have h1 : realField θ (e.1.symm z) v = realField (del fun x => (H x : ℂ)) (e.1.symm z) v := by
          rw [hd.eq_differential _ (mem_univ _),
            coordinateDifferential_re (hF.mdifferentiableAt (mem_univ _)) v,
            ← hF.eq_differential _ (mem_univ _), realField_apply, Complex.ofReal_re]
        rw [htr (fun a b => (hθ a b).2.2) v,
          htr (fun a b w hw => (dbar_transition (isSmoothFunction_ofReal hre) a b hw).1) v] at h1
        have h2 := Complex.ofReal_inj.1 h1
        linarith
      obtain ⟨v₁, hv₁⟩ := hC.exists_eq_one (IsManifold.subset_maximalAtlas e.2) hy
      obtain ⟨v₂, hv₂⟩ := (hC e.1 e.2 _ hy).2 Complex.I
      have e1 := heq v₁
      have e2 := heq v₂
      rw [hv₁] at e1
      rw [hv₂] at e2
      simp only [mul_one] at e1
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub] at e2
      exact Complex.ext e1 (neg_injective e2)
    · rw [(hθ e e).2.1 hz, del, indicator_of_notMem hz, Pi.zero_apply]
  exact hdel ▸ eq_zero_of_del_mem_holomorphicOneForms hre (hdel ▸ hθ)

end Field

variable (C : ComplexStructure S)

/-- The integral of the product of the field of a holomorphic family with a real closed form. -/
theorem integral_fieldWedge_covectorOfForm :
    letI := C.chartedSpace
    letI := C.isRiemannSurface
    ∀ {h a : atlas ℂ S.carrier → ℂ → ℂ} {η : CovectorField S.carrier},
    h ∈ RiemannSurface.holomorphicOneForms S.carrier → a ∈ realClosedForms S.carrier →
    IsClosedField η → (∀ e : atlas ℂ S.carrier, ∀ x ∈ e.1.source, ∀ v,
      η x v = (2 * (a e (e.1 x) * coordinateDifferential e.1 x v).re : ℝ)) →
    Manifold.integral (𝓡 2) S.orientation (fieldWedge reMul (covectorOfForm h) η) =
      2 * (formPairing (fun e z => conj (a e z)) h).im := by
  let := C.chartedSpace
  have := C.isRiemannSurface
  intro h a η hh ha hη hcoef
  have hC := C.hasRegularCharts
  have hc := isClosedField_of_mem_holomorphicForms hC C.contMDiffOn_chart (covectorOfForm_mem hC hh)
  have hd := isDensity_zeroOne_mul (conj_mem_zeroOneForms ha) hh
  set D : atlas ℂ S.carrier → ℂ → ℂ := (-2 * Complex.I) • fun e z => conj (a e z) * h e z
  have hD : IsDensity D := fun e e' => ⟨(hd e e').1.smul (-2 * Complex.I), fun z hz => by
    simp only [D, Pi.smul_apply, smul_eq_mul, (hd e e').2 z hz]
    ring⟩
  have key : ∀ A H u w : ℂ, ((H * u) * ((2 * (A * w).re : ℝ) : ℂ)).re -
      ((H * w) * ((2 * (A * u).re : ℝ) : ℂ)).re =
        (-2 * Complex.I * (conj A * H)).re * (conj u * w).im := fun A H u w => by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  refine (integral_eq_integralForm C
    (isSmoothForm_fieldWedge reMul hc hη).continuousInCharts hD fun e x hx v => ?_).trans ?_
  · rw [fieldWedge_apply, covectorOfForm_apply hC (fun b d w hw _ => (hh b d).2.2 w hw) e hx,
      covectorOfForm_apply hC (fun b d w hw _ => (hh b d).2.2 w hw) e hx, hcoef e x hx,
      hcoef e x hx]
    exact key (a e (e.1 x)) (h e (e.1 x)) _ _
  · refine (congrArg Complex.re (integralForm_smul _ _)).trans ?_
    show (-2 * Complex.I * formPairing (fun e z => conj (a e z)) h).re = _
    simp

/-- A class has a holomorphic representative: its closed real form differs from the real field
of the representative by an exact one, and periods of holomorphic forms on the class are
pairings with it. -/
theorem exists_holomorphic_representative (a : singularCohomologyB ℤ S.carrier ℤ 1) :
    letI := C.chartedSpace
    letI := C.isRiemannSurface
    ∃ θ ∈ RiemannSurface.holomorphicOneForms S.carrier,
      (∃ η F, IsClassForm a η ∧ IsPrimitiveOn (η - realField θ) univ F) ∧
        ∀ h ∈ RiemannSurface.holomorphicOneForms S.carrier,
          ∀ hc : IsClosedField (covectorOfForm h),
            hc.periodMap a = -2 * Complex.I * formPairing (fun e z => conj (θ e z)) h := by
  let := C.chartedSpace
  have := C.isRiemannSurface
  have hC := C.hasRegularCharts
  obtain ⟨η, hη⟩ := exists_isClassForm a
  obtain ⟨f, hf, hcoef⟩ : ∃ f ∈ realClosedForms S.carrier,
      ∀ e : atlas ℂ S.carrier, ∀ x ∈ e.1.source, ∀ v,
        η x v = (2 * (f e (e.1 x) * coordinateDifferential e.1 x v).re : ℝ) :=
    exists_realClosedForm_of_isClosedField C hη.closed hη.real
  obtain ⟨θ, hθ, H, hH, hsum⟩ := exists_eq_holomorphic_add_del (X := S.carrier)
    (fun σ hσ => (exists_dbar_eq_iff hσ).2) hf
  refine ⟨θ, hθ, ⟨η, fun x => (H x : ℂ), hη, ?_⟩, fun h hh hc => ?_⟩
  · have e : η - realField θ = realField (del fun x => (H x : ℂ)) := by
      rw [sub_eq_iff_eq_add', ← map_add, ← hsum]
      funext x
      refine ContinuousLinearMap.ext fun v => ?_
      refine (hcoef (chartMem x) x (mem_chart_source ℂ x) v).trans
        (Eq.trans ?_ (realField_apply (S := S) f x v).symm)
      exact congrArg (fun t : ℂ => ((2 * t.re : ℝ) : ℂ)) (covectorOfForm_apply hC (θ := f)
        (fun b d w hw _ => realClosedForms_change hf b d hw) (chartMem x) (mem_chart_source ℂ x)
        v).symm
    rw [e]
    exact isPrimitiveOn_realField_del hC C.contMDiffOn_chart hH
  · have hθc := holomorphicOneForms_le_realClosedForms hθ
    have hpair : ∀ k ∈ RiemannSurface.holomorphicOneForms S.carrier,
        formPairing (fun e z => conj (f e z)) k = formPairing (fun e z => conj (θ e z)) k := by
      intro k hk
      have h0 : formPairing (dbar fun x => (H x : ℂ)) k = 0 :=
        formPairing_dbar_eq_zero (isSmoothFunction_ofReal hH) hk
      rw [dbar_ofReal hH] at h0
      rw [hsum]
      refine (formPairing_conj_add hθc (del_mem_realClosedForms hH) hk).trans ?_
      rw [h0, add_zero]
    have hre : ∀ k ∈ RiemannSurface.holomorphicOneForms S.carrier,
        ∀ hk : IsClosedField (covectorOfForm k),
          (hk.periodMap a).re = 2 * (formPairing (fun e z => conj (θ e z)) k).im := by
      intro k hk hkc
      have e := hη.integral_fieldWedge reMul hkc
      rw [integral_fieldWedge_covectorOfForm C hk hf hη.closed hcoef, hpair k hk, reMul_apply,
        mul_one] at e
      exact e.symm
    have hI : (hc.smul Complex.I).periodMap a = Complex.I * hc.periodMap a :=
      hc.periodMap_smul Complex.I a
    have e1 := hre h hh hc
    have hcI : IsClosedField (covectorOfForm (Complex.I • h)) := by
      rw [map_smul]
      exact hc.smul Complex.I
    have e2 := hre (Complex.I • h) (Submodule.smul_mem _ _ hh) hcI
    have e3 : hcI.periodMap a = (hc.smul Complex.I).periodMap a := by
      congr 1
      simp only [map_smul]
    rw [e3, hI, formPairing_smul_right] at e2
    apply Complex.ext
    · simp only [e1, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im]
      ring
    · simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at e2
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im]
      linarith

/-- **The map of the classes to their holomorphic forms** is additive, turns periods of
holomorphic forms into pairings, and a form of each class is the real field of its image plus an
exact one. -/
theorem exists_holomorphic_classRepresentatives :
    letI := C.chartedSpace
    letI := C.isRiemannSurface
    ∃ Θ : singularCohomologyB ℤ S.carrier ℤ 1 →+ RiemannSurface.holomorphicOneForms S.carrier,
      (∀ a, ∃ η F, IsClassForm a η ∧ IsPrimitiveOn (η - realField (Θ a).1) univ F) ∧
        ∀ a, ∀ h ∈ RiemannSurface.holomorphicOneForms S.carrier,
          ∀ hc : IsClosedField (covectorOfForm h),
            hc.periodMap a = -2 * Complex.I * formPairing (fun e z => conj ((Θ a).1 e z)) h := by
  let := C.chartedSpace
  have := C.isRiemannSurface
  have hC := C.hasRegularCharts
  choose θ hθ hη hper using exists_holomorphic_representative C
  have hzero : ∀ {σ : atlas ℂ S.carrier → ℂ → ℂ},
      σ ∈ RiemannSurface.holomorphicOneForms S.carrier →
      (∀ h ∈ RiemannSurface.holomorphicOneForms S.carrier,
        formPairing (fun e z => conj (σ e z)) h = 0) → σ = 0 := fun hσ h =>
    eq_zero_of_formPairing_conj_eq_zero hσ (h _ hσ)
  refine ⟨AddMonoidHom.mk' (fun a => ⟨θ a, hθ a⟩) fun a b => Subtype.ext ?_, hη, hper⟩
  refine sub_eq_zero.1 (hzero (sub_mem (hθ (a + b)) (add_mem (hθ a) (hθ b))) fun h hh => ?_)
  have hc := isClosedField_of_mem_holomorphicForms hC C.contMDiffOn_chart (covectorOfForm_mem hC hh)
  have e := hc.periodMap.map_add a b
  rw [hper (a + b) h hh hc, hper a h hh hc, hper b h hh hc, ← mul_add] at e
  have hr : ∀ {σ : atlas ℂ S.carrier → ℂ → ℂ},
      σ ∈ RiemannSurface.holomorphicOneForms S.carrier → σ ∈ realClosedForms S.carrier :=
    fun hσ => holomorphicOneForms_le_realClosedForms hσ
  have e' := mul_left_cancel₀ (by simp : (-2 * Complex.I) ≠ 0) e
  rw [← formPairing_conj_add (hr (hθ a)) (hr (hθ b)) hh] at e'
  have e'' := formPairing_conj_add (hr (sub_mem (hθ (a + b)) (add_mem (hθ a) (hθ b))))
    (hr (add_mem (hθ a) (hθ b))) hh
  rw [sub_add_cancel, e'] at e''
  exact right_eq_add.1 e''

end FarTopology.ConformalBlocks

end
