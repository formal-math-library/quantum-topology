/-
Metrics in the conformal class of a complex structure.
-/
import Canon.Lemmas.StableMappingClass.Recon.Pinching.Continuity
import Canon.Lemmas.StableMappingClass.Recon.Structures.MetricSimplices

/-!
# Metrics of a complex structure

An orientation preserving diffeomorphism of a surface onto a Riemann surface gives the surface a
rotation of each tangent plane by a right angle.  A metric plus its rotate is a metric for which
the coordinates of the Riemann surface are isothermal, so the Riemann surface is that of a
metric.

## Main results

* `StableMappingClass.Recon.exists_metric_isIsothermalChart`: the metric.
* `StableMappingClass.Recon.exists_biholomorph_isothermalSurface`: the biholomorphism.
-/

open Complex Set Filter Topology Function
open scoped ComplexConjugate Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {X : Type} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X]
  (o : Manifold.Orientation (𝓡 2) X) {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R]
  [RiemannSurface R]

/-- A symmetric form invariant under a square root of minus one is, read in a coordinate that
makes this root multiplication by `i`, the standard form times its value at one. -/
theorem apply_eq_of_rotation_invariant {B : Plane →L[ℝ] Plane →L[ℝ] ℝ}
    (hs : ∀ u v, B u v = B v u) (T : Plane ≃L[ℝ] ℂ)
    (hI : ∀ a b, B (T.symm (I * a)) (T.symm (I * b)) = B (T.symm a) (T.symm b)) (u v : Plane) :
    B u v = B (T.symm 1) (T.symm 1) * (conj (T u) * T v).re := by
  set p := T.symm 1
  set q := T.symm I
  have hdec : ∀ w, w = (T w).re • p + (T w).im • q := fun w => T.injective (by
    simp only [map_add, map_smul, p, q, T.apply_symm_apply]
    simp [Complex.real_smul])
  have hqq : B q q = B p p := by simpa [p, q] using hI 1 1
  have hqp : B p q = 0 := by
    have h : B q (-p) = B p q := by simpa [p, q, map_neg] using hI 1 I
    rw [map_neg, hs q p] at h
    linarith
  conv_lhs => rw [hdec u, hdec v]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hqq, hqp, hs q p,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

omit [IsManifold (𝓡 2) ∞ X] in
/-- Coordinates of a Riemann surface composed with a map have proportional differentials. -/
theorem exists_mfderiv_chart_comp_eq {f : X → R} {x : X}
    (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) f x) {e : OpenPartialHomeomorph R ℂ}
    (he : e ∈ atlas ℂ R) (hx : f x ∈ e.source) :
    MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (e ∘ f) x ∧ ∃ a : ℂ, a ≠ 0 ∧
      (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (e ∘ f) x : Plane →L[ℝ] ℂ) =
        (ContinuousLinearMap.mul ℝ ℂ a).comp
          (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (chartAt ℂ (f x) ∘ f) x) := by
  set c := chartAt ℂ (f x)
  have hy : f x ∈ c.source := mem_chart_source ℂ _
  have hd : ∀ {e₁ e₂ : OpenPartialHomeomorph R ℂ}, e₁ ∈ atlas ℂ R → e₂ ∈ atlas ℂ R →
      f x ∈ e₁.source → f x ∈ e₂.source → DifferentiableAt ℂ (e₂ ∘ e₁.symm) (e₁ (f x)) := by
    intro e₁ e₂ he₁ he₂ h₁ h₂
    have h : ContDiffOn ℂ ω _ _ := ((contDiffGroupoid ω 𝓘(ℂ)).compatible he₁ he₂).1
    simp only [mfld_simps] at h
    refine (h.differentiableOn (by simp)).differentiableAt ?_
    have hm : e₁ (f x) ∈ (e₁.symm ≫ₕ e₂).source := ⟨e₁.map_source h₁, by
      change e₁.symm (e₁ (f x)) ∈ e₂.source
      rwa [e₁.left_inv h₁]⟩
    simpa only [mfld_simps] using (e₁.symm ≫ₕ e₂).open_source.mem_nhds hm
  have h1 := hd (chart_mem_atlas ℂ _) he hy hx
  have h2 := hd he (chart_mem_atlas ℂ _) hx hy
  have hcd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (c ∘ f) x :=
    ((mdifferentiableAt_extChartAt (I := 𝓘(ℝ, ℂ)) hy).comp x hf : _)
  have heq : (e : R → ℂ) ∘ f =ᶠ[𝓝 x] (e ∘ c.symm) ∘ (c ∘ f) := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hy)] with z hz
    simp [c.left_inv hz]
  have h1R : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e ∘ c.symm) ((c ∘ f) x) :=
    (h1.restrictScalars ℝ).mdifferentiableAt
  refine ⟨(h1R.comp x hcd).congr_of_eventuallyEq heq, deriv (e ∘ c.symm) (c (f x)), fun h0 => ?_,
    ?_⟩
  · have hloc : (c ∘ e.symm) ∘ (e ∘ c.symm) =ᶠ[𝓝 (c (f x))] id := by
      have hm : ∀ᶠ z in 𝓝 (c (f x)), z ∈ c.target ∧ c.symm z ∈ e.source :=
        ((c.open_target.eventually_mem (c.map_source hy))).and
          ((c.continuousAt_symm (c.map_source hy)).preimage_mem_nhds
            (e.open_source.mem_nhds (by rwa [c.left_inv hy])))
      filter_upwards [hm] with z hz
      simp [e.left_inv hz.2, c.right_inv hz.1]
    have hval : (e ∘ c.symm) (c (f x)) = e (f x) := by simp [c.left_inv hy]
    have := hloc.deriv_eq
    rw [deriv_comp _ (hval ▸ h2) h1, h0, mul_zero, deriv_id] at this
    exact zero_ne_one this
  · rw [heq.mfderiv_eq, mfderiv_comp x h1R hcd, mfderiv_eq_fderiv,
      show fderiv ℝ (e ∘ c.symm) ((c ∘ f) x) =
        (fderiv ℂ (e ∘ c.symm) (c (f x))).restrictScalars ℝ from h1.fderiv_restrictScalars ℝ]
    ext v
    exact (fderiv_eq_smul_deriv (𝕜 := ℂ) (f := e ∘ c.symm) (x := c (f x))
      ((mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (c ∘ f) x : Plane →L[ℝ] ℂ) v)).trans (mul_comm _ _)

variable [T2Space X] [CompactSpace X]

set_option maxSynthPendingDepth 3 in
/-- **A metric for which the coordinates of a Riemann surface are isothermal.** -/
theorem exists_metric_isIsothermalChart (f : X ≃ₜ R) (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f)
    (hdet : ∀ x, 0 < (coordDeriv o (chartAt ℂ (f x) ∘ f) x).det) :
    ∃ g : MetricField X, IsMetric g ∧ ∀ e ∈ atlas ℂ R,
      IsIsothermalChart o g (f.toOpenPartialHomeomorph.trans e) := by
  obtain ⟨g₀, hg₀'⟩ := exists_isMetricFamilyOn (X := X)
  have hg₀ : IsMetric g₀ := hg₀' ℝ
  let D : X → Plane →L[ℝ] ℂ := fun x => mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (chartAt ℂ (f x) ∘ f) x
  have hbij : ∀ x, ∃ T : Plane ≃L[ℝ] ℂ, (T : Plane →L[ℝ] ℂ) = D x := fun x => by
    have h := (LinearMap.equivOfDetNeZero (coordDeriv o (chartAt ℂ (f x) ∘ f) x : ℂ →ₗ[ℝ] ℂ)
      (hdet x).ne').bijective
    refine ⟨(LinearEquiv.ofBijective (D x : Plane →ₗ[ℝ] ℂ) ?_).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
    exact (Bijective.of_comp_iff _ (orientedModel o x).symm.bijective).1 h
  choose T hT using hbij
  let J : X → Plane →L[ℝ] Plane := fun x =>
    ((T x).symm : ℂ →L[ℝ] Plane).comp ((ContinuousLinearMap.mul ℝ ℂ I).comp (T x : Plane →L[ℝ] ℂ))
  have hJJ : ∀ x u, J x (J x u) = -u := fun x u => by
    simp [J, ← mul_assoc, Complex.I_mul_I]
  have hJT : ∀ x a, J x ((T x).symm a) = (T x).symm (I * a) := fun x a => by simp [J]
  have hs₀ : ∀ x u v, g₀ x u v = g₀ x v u := hg₀.symm 0 trivial
  set g : MetricField X := fun x => g₀ x + (g₀ x).bilinearComp (J x) (J x) with hg
  have hsymm : ∀ x u v, g x u v = g x v u := fun x u v => by
    simp [g, hs₀ x u v, hs₀ x (J x u) (J x v)]
  have hpos : ∀ x u, u ≠ 0 → 0 < g x u u := fun x u hu => by
    have hJu : J x u ≠ 0 := fun h => hu (by simpa [h] using (hJJ x u).symm)
    simpa [g] using add_pos (hg₀.pos 0 trivial x u hu) (hg₀.pos 0 trivial x _ hJu)
  have hinv : ∀ x u v, g x (J x u) (J x v) = g x u v := fun x u v => by
    simp only [g, add_apply, ContinuousLinearMap.bilinearComp_apply, hJJ, map_neg, neg_apply,
      neg_neg]
    ring
  refine ⟨g, ⟨fun x₀ => ?_, fun _ _ => hsymm, fun _ _ => hpos⟩, fun e he => ⟨?_, ?_⟩⟩
  · rintro ⟨t, z⟩ ⟨-, hz⟩
    refine ContDiffAt.contDiffWithinAt ?_
    set φ := extChartAt (𝓡 2) x₀
    have hA : ContDiffAt ℝ ∞ (fun w : ℝ × Plane => metricInChart g₀ x₀ w.2) (t, z) :=
      (hg₀.contDiffOn x₀).contDiffAt
        ((isOpen_univ.prod (isOpen_extChartAt_target x₀)).mem_nhds ⟨trivial, hz⟩)
    set e := chartAt ℂ (f (φ.symm z))
    have hsym : ∀ {w}, w ∈ φ.target → ContMDiffAt (𝓡 2) (𝓡 2) ∞ φ.symm w := fun {w} hw =>
      (contMDiffOn_extChartAt_symm x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hw)
    have he : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (e ∘ f) (φ.symm z) :=
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
        (mem_chart_source ℂ _)).comp _ (hf _)
    have hh : ContDiffAt ℝ ∞ ((e ∘ f) ∘ φ.symm) z := (he.comp z (hsym hz)).contDiffAt
    have hev : ∀ᶠ w in 𝓝 z, w ∈ φ.target ∧ f (φ.symm w) ∈ e.source :=
      ((isOpen_extChartAt_target x₀).eventually_mem hz).and
        ((f.continuous.continuousAt.comp (hsym hz).continuousAt).preimage_mem_nhds
          (e.open_source.mem_nhds (mem_chart_source ℂ _)))
    have hchain : ∀ w, w ∈ φ.target → f (φ.symm w) ∈ e.source → ∃ a : ℂ, a ≠ 0 ∧ ∀ v,
        fderiv ℝ ((e ∘ f) ∘ φ.symm) w v = a * T (φ.symm w) (planeDeriv φ.symm w v) := by
      intro w hw hwe
      obtain ⟨hd, a, ha, hm⟩ := exists_mfderiv_chart_comp_eq
        ((hf (φ.symm w)).mdifferentiableAt (by simp)) (chart_mem_atlas ℂ _) hwe
      refine ⟨a, ha, fun v => ?_⟩
      rw [← mfderiv_eq_fderiv, mfderiv_comp w hd ((hsym hw).mdifferentiableAt (by simp))]
      change (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (e ∘ f) (φ.symm w) : Plane →L[ℝ] ℂ) (planeDeriv φ.symm w v) = _
      rw [hm, ← ContinuousLinearEquiv.coe_coe, hT]
      rfl
    set F : Plane → Plane →L[ℝ] ℂ := fun w => fderiv ℝ ((e ∘ f) ∘ φ.symm) w
    obtain ⟨a, ha, hFz⟩ := hchain z hz (mem_chart_source ℂ _)
    have hFb : ∀ {w} {a : ℂ}, w ∈ φ.target → a ≠ 0 →
        (∀ v, F w v = a * T (φ.symm w) (planeDeriv φ.symm w v)) → Bijective (F w) := by
      intro w a hw ha h
      rw [show (F w : Plane → ℂ) = (a * ·) ∘ T (φ.symm w) ∘ planeDeriv φ.symm w from funext h]
      exact (Equiv.mulLeft₀ a ha).bijective.comp
        ((T (φ.symm w)).bijective.comp (bijective_planeDeriv_symm x₀ hw))
    let L := (LinearEquiv.ofBijective (F z : Plane →ₗ[ℝ] ℂ) (hFb hz ha hFz)).toContinuousLinearEquiv
    have hF : ContDiffAt ℝ ∞ (fun w : ℝ × Plane => F w.2) (t, z) :=
      (hh.fderiv_right (le_of_eq rfl)).comp (f := Prod.snd) (t, z) contDiffAt_snd
    have hinvF : ContDiffAt ℝ ∞ (fun w : ℝ × Plane => (F w.2).inverse) (t, z) :=
      ContDiffAt.comp (g := ContinuousLinearMap.inverse) (t, z)
        (contDiffAt_map_inverse L) hF
    have hK : ContDiffAt ℝ ∞ (fun w : ℝ × Plane =>
        (F w.2).inverse.comp ((ContinuousLinearMap.mul ℝ ℂ I).comp (F w.2))) (t, z) :=
      hinvF.clm_comp (contDiffAt_const.clm_comp hF)
    refine (hA.add (contDiffAt_bilinearComp hA hK)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually hev] with w hw
    obtain ⟨b, hb, hFw⟩ := hchain w.2 hw.1 hw.2
    set P := planeDeriv φ.symm w.2
    let L' := (LinearEquiv.ofBijective (F w.2 : Plane →ₗ[ℝ] ℂ)
      (hFb hw.1 hb hFw)).toContinuousLinearEquiv
    have hK' : ∀ v, P ((F w.2).inverse (I * F w.2 v)) = J (φ.symm w.2) (P v) := fun v => by
      rw [show F w.2 = (L' : Plane →L[ℝ] ℂ) from rfl, ContinuousLinearMap.inverse_equiv]
      refine (T (φ.symm w.2)).injective (mul_left_cancel₀ hb ?_)
      rw [← hFw]
      change L' (L'.symm (I * L' v)) = _
      rw [L'.apply_symm_apply, show L' v = F w.2 v from rfl, hFw]
      simp [J]
      ring
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    change g (φ.symm w.2) (P u) (P v) = g₀ (φ.symm w.2) (P u) (P v) + g₀ (φ.symm w.2)
      (P ((F w.2).inverse (I * F w.2 u))) (P ((F w.2).inverse (I * F w.2 v)))
    rw [hK', hK']
    rfl
  · intro x hx
    exact (((contMDiffAt_of_mem_maximalAtlas (n := ∞) (IsManifold.subset_maximalAtlas he) hx.2).comp
      x (hf x)).of_le (by simp)).contMDiffWithinAt
  · intro x hx
    obtain ⟨hd, a, ha, hm⟩ :=
      exists_mfderiv_chart_comp_eq ((hf x).mdifferentiableAt (by simp)) he hx.2
    have hD : ∀ v, coordDeriv o (e ∘ f) x v = a * coordDeriv o (chartAt ℂ (f x) ∘ f) x v :=
      fun v => congrArg (fun A : Plane →L[ℝ] ℂ => A ((orientedModel o x).symm v)) hm
    refine ⟨hd, ?_, g x ((T x).symm 1) ((T x).symm 1) / Complex.normSq a,
      div_pos (hpos x _ (by simp)) (Complex.normSq_pos.2 ha), fun u v => ?_⟩
    · change 0 < (coordDeriv o (e ∘ f) x).det
      rw [show coordDeriv o (e ∘ f) x = (ContinuousLinearMap.mul ℝ ℂ a).comp
        (coordDeriv o (chartAt ℂ (f x) ∘ f) x) from ContinuousLinearMap.ext hD]
      refine lt_of_lt_of_eq (mul_pos ?_ (hdet x)) (LinearMap.det_comp _ _).symm
      change 0 < LinearMap.det (LinearMap.mul ℝ ℂ a)
      rw [show LinearMap.mul ℝ ℂ a = Algebra.lmul ℝ ℂ a from rfl, ← Algebra.norm_apply,
        Algebra.norm_complex_apply]
      exact Complex.normSq_pos.2 ha
    · change g x ((orientedModel o x).symm u) ((orientedModel o x).symm v) =
        _ * (conj (coordDeriv o (e ∘ f) x u) * coordDeriv o (e ∘ f) x v).re
      rw [hD, hD, apply_eq_of_rotation_invariant (hsymm x) (T x) fun a b => by
        rw [← hJT, ← hJT, hinv]]
      have hcd : ∀ w, coordDeriv o (chartAt ℂ (f x) ∘ f) x w =
          T x ((orientedModel o x).symm w) := fun w =>
        (congrArg (fun A : Plane →L[ℝ] ℂ => A ((orientedModel o x).symm w)) (hT x)).symm
      rw [hcd, hcd, map_mul, mul_mul_mul_comm, ← Complex.normSq_eq_conj_mul_self,
        Complex.re_ofReal_mul]
      field_simp [(Complex.normSq_pos.2 ha).ne']

/-- **A Riemann surface is that of a metric** on any surface diffeomorphic to it preserving
orientation. -/
theorem exists_biholomorph_isothermalSurface (f : X ≃ₜ R) (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f)
    (hdet : ∀ x, 0 < (coordDeriv o (chartAt ℂ (f x) ∘ f) x).det) :
    ∃ (g : MetricField X) (hg : IsMetric g)
      (b : RiemannSurface.Biholomorph (IsothermalSurface o hg) R),
      ∀ x, b.toEquiv (toIsothermal o hg x) = f x := by
  obtain ⟨g, hg, hch⟩ := exists_metric_isIsothermalChart o f hf hdet
  let F : IsothermalSurface o hg ≃ₜ R := (toIsothermal o hg).symm.trans f
  refine ⟨g, hg, ⟨F.toEquiv, fun p => ?_, fun y => ?_⟩, fun x => rfl⟩
  · obtain ⟨x, rfl⟩ := (toIsothermal o hg).surjective p
    set c := chartAt ℂ (f x)
    have hc : f x ∈ c.source := mem_chart_source ℂ _
    have he := mem_maximalAtlas_of_isIsothermalChart (hg := hg) (hch c (chart_mem_atlas ℂ _))
    have h1 := mdifferentiableAt_of_mem_maximalAtlas
      (IsManifold.maximalAtlas_subset_of_le (m := 1) le_top he) (x := toIsothermal o hg x)
      ⟨trivial, hc⟩
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c.symm (c (f x)) :=
      (mdifferentiable_chart (I := 𝓘(ℂ)) (f x)).mdifferentiableAt_symm (c.map_source hc)
    refine (h2.comp (toIsothermal o hg x) h1).congr_of_eventuallyEq ?_
    filter_upwards [F.continuous.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hc)]
      with q hq
    exact (c.left_inv hq).symm
  · set c := chartAt ℂ y
    have hc : y ∈ c.source := mem_chart_source ℂ _
    have he := mem_maximalAtlas_of_isIsothermalChart (hg := hg) (hch c (chart_mem_atlas ℂ _))
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c y :=
      (mdifferentiable_chart (I := 𝓘(ℂ)) y).mdifferentiableAt hc
    have h2 := (contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1)
      (IsManifold.maximalAtlas_subset_of_le (m := 1) le_top he) (x := c y)
      ⟨c.map_source hc, trivial⟩).mdifferentiableAt one_ne_zero
    refine (h2.comp y h1).congr_of_eventuallyEq ?_
    filter_upwards [c.open_source.mem_nhds hc] with q hq
    exact congrArg f.symm (c.left_inv hq).symm

end StableMappingClass.Recon
