/-
Periods and energies of closed real forms, and frames of periods of Lagrangian subgroups.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.BilinearRatio
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Periods

/-!
# Closed real forms and frames of periods

The periods of a closed real form are four times the imaginary parts of the products with its
holomorphic part, and its energy is that of this part plus that of the exact part.  The images of
a basis of a Lagrangian subgroup form a basis of the holomorphic forms, and a matrix of periods
writes the images of one basis in those of the other.

## Main results

* `FarTopology.ConformalBlocks.periodMap_eq_im_formPairing`: periods of closed real forms.
* `FarTopology.ConformalBlocks.formEnergy_add_del`: the energy of a closed real form.
* `FarTopology.ConformalBlocks.exists_eq_sum_conj_smul_of_isPeriodRatio`: ratios as changes of
  frame.
-/

open Set Filter AlgebraicTopology BordismB StableMappingClass.Moduli Module MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

section Energy

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]

omit [CompactSpace X] in
/-- The coefficients of a closed real form are continuous. -/
theorem continuousOn_of_mem_realClosedForms {a : atlas ℂ X → ℂ → ℂ} (ha : a ∈ realClosedForms X)
    (e : atlas ℂ X) : ContinuousOn (a e) e.1.target := by
  simpa [Function.comp_def] using
    Complex.continuous_conj.comp_continuousOn (conj_mem_zeroOneForms ha e e).1.continuousOn

omit [CompactSpace X] in
/-- The squared norm of the coefficients of a closed real form is a density. -/
theorem isDensity_normSq_realClosedForm {a : atlas ℂ X → ℂ → ℂ} (ha : a ∈ realClosedForms X) :
    IsDensity fun e z => (Complex.normSq (a e z) : ℂ) := by
  simpa [Complex.normSq_conj] using isDensity_normSq_of_mem (conj_mem_zeroOneForms ha)

/-- The energy of a closed real form is nonnegative. -/
theorem formEnergy_nonneg {a : atlas ℂ X → ℂ → ℂ} (ha : a ∈ realClosedForms X) :
    0 ≤ formEnergy a := by
  have h0 : IsDensity fun (_ : atlas ℂ X) (_ : ℂ) => ((0 : ℝ) : ℂ) := fun e e' =>
    ⟨locallyIntegrableOn_const _, fun z _ => by simp⟩
  have h := integralForm_re_mono h0 (isDensity_normSq_realClosedForm ha)
    fun e z _ => Complex.normSq_nonneg _
  simpa [formEnergy, integralForm, Cutoffs.integral] using h

/-- **The energy of a holomorphic form plus an exact one** is the sum of their energies. -/
theorem formEnergy_add_del {θ : atlas ℂ X → ℂ → ℂ}
    (hθ : θ ∈ RiemannSurface.holomorphicOneForms X) {H : X → ℝ}
    (hH : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H) :
    formEnergy (θ + del fun x => (H x : ℂ)) =
      formEnergy θ + formEnergy (dbar fun x => (H x : ℂ)) := by
  set g := del fun x => (H x : ℂ)
  have hg : g ∈ realClosedForms X := del_mem_realClosedForms hH
  have hθc := holomorphicOneForms_le_realClosedForms hθ
  have h0 : formPairing (fun e z => conj (g e z)) θ = 0 := by
    have h := formPairing_dbar_eq_zero (isSmoothFunction_ofReal hH) hθ
    rwa [dbar_ofReal hH] at h
  have h1 : formPairing (fun e z => conj (θ e z)) g = 0 := by
    rw [← conj_formPairing_conj, h0, map_zero]
  have hd1 : IsDensity fun e z => conj (g e z) * θ e z :=
    isDensity_zeroOne_mul (conj_mem_zeroOneForms hg) hθ
  have hd2 : IsDensity fun e z => conj (θ e z) * g e z :=
    isDensity_mul (fun e => (conj_mem_zeroOneForms hθc e e).1.continuousOn)
      (continuousOn_of_mem_realClosedForms hg) (fun e e' => (conj_mem_zeroOneForms hθc e e').2.2)
      fun e e' z hz => realClosedForms_change hg e e' hz
  have hθd := isDensity_normSq_realClosedForm hθc
  have hgd := isDensity_normSq_realClosedForm hg
  have hadd : ∀ {D D' : atlas ℂ X → ℂ → ℂ}, IsDensity D → IsDensity D' → IsDensity (D + D') :=
    fun {D D'} hD hD' e e' => ⟨(hD e e').1.add (hD' e e').1, fun z hz => by
      simp only [Pi.add_apply, (hD e e').2 z hz, (hD' e e').2 z hz]
      ring⟩
  have e : (fun e z => (Complex.normSq ((θ + g) e z) : ℂ)) =
      ((fun e z => (Complex.normSq (θ e z) : ℂ)) + fun e z => (Complex.normSq (g e z) : ℂ)) +
        ((fun e z => conj (g e z) * θ e z) + fun e z => conj (θ e z) * g e z) := by
    funext e z
    simp only [Pi.add_apply, Complex.normSq_eq_conj_mul_self, map_add]
    ring
  rw [formPairing] at h0 h1
  rw [formEnergy, e, integralForm_add (hadd hθd hgd) (hadd hd1 hd2), integralForm_add hθd hgd,
    integralForm_add hd1 hd2, h0, h1, add_zero, add_zero, Complex.add_re, dbar_ofReal hH]
  simp [formEnergy, g, Complex.normSq_conj]

/-- The energy of a combination of closed real forms is at most the sum of the squares of the
coefficients times the sum of the energies. -/
theorem formEnergy_sum_smul_le {ι : Type*} [Fintype ι] (r : ι → ℝ)
    {g : ι → atlas ℂ X → ℂ → ℂ} (hg : ∀ i, g i ∈ realClosedForms X) :
    formEnergy (∑ i, r i • g i) ≤ (∑ i, r i ^ 2) * ∑ i, formEnergy (g i) := by
  classical
  set c := ∑ i, r i ^ 2
  have hsum : ∀ s : Finset ι,
      IsDensity (∑ i ∈ s, fun e z => (Complex.normSq (g i e z) : ℂ)) ∧
        integralForm (∑ i ∈ s, fun e z => (Complex.normSq (g i e z) : ℂ)) =
          ∑ i ∈ s, integralForm fun e z => (Complex.normSq (g i e z) : ℂ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun e e' => ⟨locallyIntegrableOn_const _, fun z _ => by simp⟩, ?_⟩
      simp [integralForm, Cutoffs.integral]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      refine ⟨fun e e' => ⟨((isDensity_normSq_realClosedForm (hg i)) e e').1.add (ih.1 e e').1,
        fun z hz => ?_⟩, ?_⟩
      · simp only [Pi.add_apply, (isDensity_normSq_realClosedForm (hg i) e e').2 z hz,
          (ih.1 e e').2 z hz]
        ring
      · rw [integralForm_add (isDensity_normSq_realClosedForm (hg i)) ih.1, ih.2]
  obtain ⟨hd, hint⟩ := hsum Finset.univ
  have he : (fun e z => ((c * ∑ i, Complex.normSq (g i e z) : ℝ) : ℂ)) =
      (c : ℂ) • ∑ i, fun e z => (Complex.normSq (g i e z) : ℂ) := by
    funext e z
    simp [Finset.sum_apply, Finset.mul_sum]
  have hd' : IsDensity fun e z => ((c * ∑ i, Complex.normSq (g i e z) : ℝ) : ℂ) := by
    rw [he]
    exact fun e e' => ⟨(hd e e').1.smul (c : ℂ), fun z hz => by
      simp only [Pi.smul_apply, smul_eq_mul, (hd e e').2 z hz]
      ring⟩
  refine (integralForm_re_mono (d := fun e z => Complex.normSq ((∑ i, r i • g i) e z))
    (d' := fun e z => c * ∑ i, Complex.normSq (g i e z))
    (isDensity_normSq_realClosedForm (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (hg i))) hd' fun e z _ => ?_).trans_eq ?_
  · simp only [Finset.sum_apply, Pi.smul_apply, Complex.normSq_eq_norm_sq]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |r i|) fun i => ‖g i e z‖)
      |>.trans_eq' ?_ |>.trans_eq ?_
    · simp
    · simp [c, sq_abs]
  · rw [he, integralForm_smul, hint, Complex.re_ofReal_mul, Complex.re_sum]
    rfl

end Energy

variable {S : BordismB.ClosedOrientedManifold 2} (C : ComplexStructure S)

/-- The real field of a closed real form in a chart. -/
theorem realField_apply_chart :
    letI := C.chartedSpace
    letI := C.isRiemannSurface
    ∀ {a : atlas ℂ S.carrier → ℂ → ℂ}, a ∈ realClosedForms S.carrier → ∀ e : atlas ℂ S.carrier,
      ∀ x ∈ e.1.source, ∀ v, realField a x v =
        ((2 * (a e (e.1 x) * coordinateDifferential e.1 x v).re : ℝ) : ℂ) := by
  let := C.chartedSpace
  have := C.isRiemannSurface
  intro a ha e x hx v
  rw [realField_apply, covectorOfForm_apply C.hasRegularCharts
    (fun b d w hw _ => realClosedForms_change ha b d hw) e hx]

/-- **The periods of a closed real form** with holomorphic part `θ` on a class are four times the
imaginary parts of the products of the form of the class with `θ`. -/
theorem periodMap_eq_im_formPairing :
    letI := C.chartedSpace
    letI := C.isRiemannSurface
    ∀ {θ φ a : atlas ℂ S.carrier → ℂ → ℂ} {H : S.carrier → ℝ}
      {c : singularCohomologyB ℤ S.carrier ℤ 1},
    θ ∈ RiemannSurface.holomorphicOneForms S.carrier → ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H →
    a = θ + (del fun x => (H x : ℂ)) →
    (∀ h ∈ RiemannSurface.holomorphicOneForms S.carrier,
      ∀ hc : IsClosedField (covectorOfForm h),
        hc.periodMap c = -2 * Complex.I * formPairing (fun e z => conj (φ e z)) h) →
    ∀ {η : CovectorField S.carrier} (hη : IsClosedField η),
    (∀ e : atlas ℂ S.carrier, ∀ x ∈ e.1.source, ∀ v,
      η x v = (2 * (a e (e.1 x) * coordinateDifferential e.1 x v).re : ℝ)) →
    hη.periodMap c = ((4 * (formPairing (fun e z => conj (φ e z)) θ).im : ℝ) : ℂ) := by
  let := C.chartedSpace
  have := C.isRiemannSurface
  intro θ φ a H c hθ hH ha hφ η hη hcoef
  have hC := C.hasRegularCharts
  have ha' : a ∈ realClosedForms S.carrier :=
    ha ▸ add_mem (holomorphicOneForms_le_realClosedForms hθ) (del_mem_realClosedForms hH)
  have e : η = realField θ + realField (del fun x => (H x : ℂ)) := by
    rw [← map_add, ← ha]
    funext x
    refine ContinuousLinearMap.ext fun v => ?_
    exact (hcoef (chartMem x) x (mem_chart_source ℂ x) v).trans
      (realField_apply_chart C ha' (chartMem x) x (mem_chart_source ℂ x) v).symm
  obtain ⟨hr, hrp⟩ := isClosedField_realField hC C.contMDiffOn_chart hθ
  have hP := isPrimitiveOn_realField_del hC C.contMDiffOn_chart hH
  rw [periodMap_congr e hη (hr.add hP.isClosedField), hr.periodMap_add hP.isClosedField,
    hP.periodMap_eq_zero, add_zero, hrp, hφ θ hθ]
  congr 1
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.I_re, Complex.I_im, Complex.mul_im]
  ring

/-- **The images of a basis of a Lagrangian subgroup** form a basis of the holomorphic forms,
with real span maximal among those with real products. -/
theorem periods_of_basis_isCupLagrangian :
    letI := C.chartedSpace
    letI := C.isRiemannSurface
    ∀ (Θ : singularCohomologyB ℤ S.carrier ℤ 1 →+ RiemannSurface.holomorphicOneForms S.carrier),
    Submodule.span ℝ (range Θ) = ⊤ →
    (∀ β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.carrier ℤ 1),
      S.IsCupPairing (p := 1) (q := 1) ℤ β → ∀ a c, (β a c : ℝ) =
        -4 * (formPairing (fun e z => conj ((Θ a).1 e z)) (Θ c).1).im) →
    ∀ {L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}, S.IsCupLagrangian L →
    ∀ {n : ℕ} {a : Fin n → singularCohomologyB ℤ S.carrier ℤ 1}, LinearIndependent ℤ a →
      Submodule.span ℤ (range a) = L →
      n = finrank ℂ (RiemannSurface.holomorphicOneForms S.carrier) ∧
      LinearIndependent ℝ (fun i => Θ (a i)) ∧ LinearIndependent ℂ (fun i => Θ (a i)) ∧
      ∀ z : RiemannSurface.holomorphicOneForms S.carrier,
        (∀ i, (formPairing (fun e w => conj ((Θ (a i)).1 e w)) z.1).im = 0) →
        z ∈ Submodule.span ℝ (range fun i => Θ (a i)) := by
  let := C.chartedSpace
  have := C.isRiemannSurface
  let V := RiemannSurface.holomorphicOneForms S.carrier
  let cd : InnerProductSpace.Core ℂ V := holomorphicCore
  let : NormedAddCommGroup V := cd.toNormedAddCommGroup
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore cd.toCore
  intro Θ hspan hβΘ L hL n a ha hsa
  obtain ⟨β, hβ, -, -⟩ := id hL
  have hW : Submodule.span ℝ (Θ '' (L : Set _)) = Submodule.span ℝ (range fun i => Θ (a i)) :=
    span_image_eq_span_range hsa
  have hiso := im_inner_eq_zero_of_apply_eq_zero (Θ := Θ) (c := -4) (by norm_num) (hβΘ β hβ)
    (hL.apply_eq_zero hβ)
  have hli : LinearIndependent ℝ fun i => Θ (a i) := linearIndependent_real_of_nondegenerate
    (hβΘ β hβ) (fun x hx => eq_zero_of_forall_cupPairing_eq_zero C hβ hx) ha
  refine ⟨(finrank_eq_and_exists_periods_eq C hL ha hsa).1, hli,
    linearIndependent_complex_of_isotropic hiso
      (fun i => hW.ge (Submodule.subset_span (mem_range_self i))) hli, fun z hz => hW.le ?_⟩
  refine mem_span_image_of_forall_im_inner_eq_zero (hβΘ β hβ) hspan
    (fun y hy => hL.mem_of_forall_apply_eq_zero hβ fun b hb =>
      (ClosedOrientedManifold.IsCupPairing.apply_eq_neg_apply (S := S) hβ y b).trans
        (neg_eq_zero.2 (hy b hb))) fun w hw => ?_
  replace hw := hW.le hw
  induction hw using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hz i
  | zero => simp
  | add x y _ _ hx hy => simp [inner_add_left, hx, hy]
  | smul r x _ hx => simp [inner_smul_left_eq_smul, hx]

/-- **A matrix of periods as a change of frame**: the images of the second basis are the
combinations of those of the first by the conjugate matrix. -/
theorem exists_eq_sum_conj_smul_of_isPeriodRatio :
    letI := C.chartedSpace
    letI := C.isRiemannSurface
    ∀ (Θ : singularCohomologyB ℤ S.carrier ℤ 1 →+ RiemannSurface.holomorphicOneForms S.carrier),
    Submodule.span ℝ (range Θ) = ⊤ →
    (∀ β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.carrier ℤ 1),
      S.IsCupPairing (p := 1) (q := 1) ℤ β → ∀ a c, (β a c : ℝ) =
        -4 * (formPairing (fun e z => conj ((Θ a).1 e z)) (Θ c).1).im) →
    (∀ a, ∀ h ∈ RiemannSurface.holomorphicOneForms S.carrier,
      ∀ hc : IsClosedField (covectorOfForm h),
        hc.periodMap a = -2 * Complex.I * formPairing (fun e z => conj ((Θ a).1 e z)) h) →
    ∀ {L L' : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}, S.IsCupLagrangian L →
    ∀ {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}, IsPeriodRatio S L L' R →
      ∃ a b : Fin n → singularCohomologyB ℤ S.carrier ℤ 1,
        LinearIndependent ℤ a ∧ Submodule.span ℤ (range a) = L ∧
        LinearIndependent ℤ b ∧ Submodule.span ℤ (range b) = L' ∧
        ∀ i, Θ (b i) = ∑ j, conj (R i j) • Θ (a j) := by
  let := C.chartedSpace
  have := C.isRiemannSurface
  let V := RiemannSurface.holomorphicOneForms S.carrier
  let cd : InnerProductSpace.Core ℂ V := holomorphicCore
  let : NormedAddCommGroup V := cd.toNormedAddCommGroup
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore cd.toCore
  intro Θ hspan hβΘ hper L L' hL n R hR
  obtain ⟨a, b, γ, δ, ζ, ha, hsa, hb, hsb, hloop, hζ, hval⟩ := hR
  refine ⟨a, b, ha, hsa, hb, hsb, fun i => ?_⟩
  obtain ⟨hn, -, hli, -⟩ := periods_of_basis_isCupLagrangian C Θ hspan hβΘ hL ha hsa
  choose f hf hfζ using fun j => exists_covectorOfForm_eq C.hasRegularCharts (hζ j)
  let F : Fin n → V := fun j => ⟨f j, hf j⟩
  have hp : ∀ c j γ, IsDualLoop S c γ →
      pathIntegral (ζ j) γ = -2 * Complex.I * inner ℂ (Θ c) (F j) := by
    intro c j γ hγ
    have hc := isClosedField_of_mem_holomorphicForms C.hasRegularCharts C.contMDiffOn_chart
      (covectorOfForm_mem C.hasRegularCharts (hf j))
    rw [← hfζ j, hc.pathIntegral_eq_periodMap hγ, hper c _ (hf j) hc]
    rfl
  obtain ⟨X, hX⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
    ((hli.span_eq_top_of_card_eq_finrank' ((Fintype.card_fin n).trans hn)).ge
      (Submodule.mem_top : Θ (b i) ∈ ⊤))
  rw [← hX]
  refine Finset.sum_congr rfl fun j _ => congrArg (· • Θ (a j)) ?_
  have h := (hval i j).2
  rw [hp _ j _ (hloop i).2, ← hX, sum_inner] at h
  have h1 : ∀ l, inner ℂ (Θ (a l)) (F j) = if l = j then Complex.I / 2 else 0 := fun l => by
    have h := (hval l j).1
    rw [hp _ j _ (hloop l).1] at h
    split_ifs with e
    · rw [if_pos e] at h
      linear_combination (Complex.I / 2) * h + inner ℂ (Θ (a l)) (F j) * Complex.I_mul_I
    · rw [if_neg e] at h
      simpa using h
  simp only [inner_smul_left, h1, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at h
  have hR : R i j = conj (X j) := by
    rw [h]
    linear_combination -conj (X j) * Complex.I_mul_I
  rw [hR, Complex.conj_conj]

end FarTopology.ConformalBlocks

end
