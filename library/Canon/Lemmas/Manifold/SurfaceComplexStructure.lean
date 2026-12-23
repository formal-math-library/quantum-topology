/-
A smooth oriented surface carries a compatible structure of a Riemann surface.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.Coordinates
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.StableMappingClass.Recon.Isothermal.Forms
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Complex structures on oriented surfaces

A surface given by charts to `ℂ` whose changes of coordinates are smooth with positive Jacobian
carries a structure of a Riemann surface whose charts are smoothly compatible with the given ones,
with positive Jacobians.  A partition of unity patches the squares of the charts to a metric;
isothermal coordinates of its dilatation in each chart are then holomorphically related, because
a positive linear map of the plane which is conformal is complex linear.  The surface need not be
compact.

## Main results

* `Manifold.exists_riemannSurface_of_positiveCharts`
-/

noncomputable section

open Set Filter Topology Complex
open StableMappingClass.Recon (formDilatation formTotal form_eq_scale_mul
  norm_formDilatation_lt_one contDiffAt_formDilatation exists_eq_mul_shear
  formDilatation_eq_of_form_eq)
open scoped Manifold ContDiff ComplexConjugate RealInnerProductSpace

namespace Manifold

/-- The pullback of the square of the plane by a linear map. -/
def squarePullback (D : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ).bilinearComp D D

theorem squarePullback_apply (D : ℂ →L[ℝ] ℂ) (u v : ℂ) : squarePullback D u v = ⟪D u, D v⟫ :=
  rfl

set_option maxSynthPendingDepth 3 in
theorem contDiff_squarePullback : ContDiff ℝ ∞ squarePullback := by
  have h1 : ContDiff ℝ ∞ fun D : ℂ →L[ℝ] ℂ =>
      ((innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ).comp D).flip :=
    (ContinuousLinearMap.flipₗᵢ ℝ ℂ ℂ ℝ).toContinuousLinearEquiv.contDiff.comp
      (contDiff_const.clm_comp contDiff_id)
  exact (ContinuousLinearMap.flipₗᵢ ℝ ℂ ℂ ℝ).toContinuousLinearEquiv.contDiff.comp
    (h1.clm_comp contDiff_id)

/-- **A smooth oriented surface is a Riemann surface**, with the new structure extending the
given one where that is already complex: at a point where all changes of the given charts are
complex differentiable, so are the changes between given and new charts. -/
theorem exists_riemannSurface_of_positiveCharts_conformal {X : Type*} [TopologicalSpace X] [T2Space X]
    [SigmaCompactSpace X] (c : X → OpenPartialHomeomorph X ℂ) (hmem : ∀ x, x ∈ (c x).source)
    (hsmooth : ∀ x y, ContDiffOn ℝ ∞ (c y ∘ (c x).symm) ((c x).symm.trans (c y)).source)
    (hdet : ∀ x y, ∀ z ∈ ((c x).symm.trans (c y)).source,
      0 < (fderiv ℝ (c y ∘ (c x).symm) z).det) :
    ∃ _ : ChartedSpace ℂ X, RiemannSurface X ∧ ∀ x y : X,
      ContDiffOn ℝ ∞ (chartAt ℂ y ∘ (c x).symm) ((c x).symm.trans (chartAt ℂ y)).source ∧
      ContDiffOn ℝ ∞ (c x ∘ (chartAt ℂ y).symm) ((chartAt ℂ y).symm.trans (c x)).source ∧
      (∀ z ∈ ((c x).symm.trans (chartAt ℂ y)).source,
        0 < (fderiv ℝ (chartAt ℂ y ∘ (c x).symm) z).det) ∧
      ∀ p ∈ (c x).source ∩ (chartAt ℂ y).source,
        (∀ i j, p ∈ (c i).source → p ∈ (c j).source →
          DifferentiableAt ℂ (c j ∘ (c i).symm) (c i p)) →
        DifferentiableAt ℂ (chartAt ℂ y ∘ (c x).symm) (c x p) ∧
          DifferentiableAt ℂ (c x ∘ (chartAt ℂ y).symm) (chartAt ℂ y p) := by
  classical
  -- the real smooth structure of the given charts
  let cs₀ : ChartedSpace ℂ X :=
    { atlas := range c
      chartAt := c
      mem_chart_source := hmem
      chart_mem_atlas := mem_range_self }
  have hman : IsManifold 𝓘(ℝ, ℂ) ∞ X := by
    refine isManifold_of_contDiffOn _ _ X ?_
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    simpa using hsmooth x y
  have hc : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (c i) (c i).source :=
    fun i => contMDiffOn_chart (I := 𝓘(ℝ, ℂ))
  have hcs : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (c i).symm (c i).target :=
    fun i => contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ))
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, ℂ)) (ι := X)
    (s := (univ : Set X)) isClosed_univ (fun i => (c i).source) (fun i => (c i).open_source)
    fun x _ => mem_iUnion.2 ⟨x, hmem x⟩
  set D : X → X → ℂ → ℂ →L[ℝ] ℂ := fun i j z => fderiv ℝ (c j ∘ (c i).symm) z with hD
  -- the chain rule for the changes of coordinates
  have hchain : ∀ i j k, ∀ p ∈ (c i).source ∩ (c j).source ∩ (c k).source,
      D i k (c i p) = (D j k (c j p)).comp (D i j (c i p)) := by
    rintro i j k p ⟨⟨hi, hj⟩, hk⟩
    have h1 : c i p ∈ ((c i).symm.trans (c j)).source :=
      ⟨(c i).map_source hi, by simpa [(c i).left_inv hi] using hj⟩
    have h2 : c j p ∈ ((c j).symm.trans (c k)).source :=
      ⟨(c j).map_source hj, by simpa [(c j).left_inv hj] using hk⟩
    have d1 := ((hsmooth i j).contDiffAt (OpenPartialHomeomorph.open_source _ |>.mem_nhds h1))
      |>.differentiableAt (by simp)
    have d2 := ((hsmooth j k).contDiffAt (OpenPartialHomeomorph.open_source _ |>.mem_nhds h2))
      |>.differentiableAt (by simp)
    have he : (c j ∘ (c i).symm) (c i p) = c j p := by simp [(c i).left_inv hi]
    have heq : c k ∘ (c i).symm =ᶠ[𝓝 (c i p)] (c k ∘ (c j).symm) ∘ (c j ∘ (c i).symm) := by
      filter_upwards [(OpenPartialHomeomorph.open_source _).mem_nhds h1] with w hw
      exact congrArg (c k) ((c j).left_inv hw.2).symm
    rw [hD]
    dsimp only
    rw [heq.fderiv_eq, fderiv_comp _ (he.symm ▸ d2) d1, he]
  -- the metric read in the chart at `i`, as a function of the point
  set P : X → X → X → ℂ →L[ℝ] ℂ →L[ℝ] ℝ := fun i j p => squarePullback (D i j (c i p)) with hP
  set G : X → X → ℂ →L[ℝ] ℂ →L[ℝ] ℝ := fun i p => ∑ᶠ j, χ j p • P i j p with hG
  have hsum : ∀ i p u v, G i p u v =
      ∑ j ∈ χ.finsupport p, χ j p * ⟪D i j (c i p) u, D i j (c i p) v⟫ := by
    intro i p u v
    rw [hG]
    dsimp only
    rw [← χ.sum_finsupport_smul_eq_finsum (φ := fun j p => P i j p)]
    simp [hP, squarePullback_apply]
  have hsrc : ∀ {j p}, j ∈ χ.finsupport p → p ∈ (c j).source := fun {j p} hj =>
    hχ j (subset_closure (χ.mem_finsupport p |>.1 hj))
  have hinj : ∀ i j p, p ∈ (c i).source → p ∈ (c j).source →
      Function.Injective (D i j (c i p)) := fun i j p hi hj =>
    (LinearMap.equivOfDetNeZero (D i j (c i p) : ℂ →ₗ[ℝ] ℂ) (hdet i j (c i p)
      ⟨(c i).map_source hi, by simpa [(c i).left_inv hi] using hj⟩).ne').injective
  have hsymm : ∀ i p u v, G i p u v = G i p v u := fun i p u v => by
    simp only [hsum, real_inner_comm]
  have hpos : ∀ i, ∀ p ∈ (c i).source, ∀ v, v ≠ 0 → 0 < G i p v v := by
    intro i p hp v hv
    obtain ⟨j, hj⟩ := χ.exists_pos_of_mem (mem_univ p)
    have hjm : j ∈ χ.finsupport p := (χ.mem_finsupport p).2 hj.ne'
    rw [hsum]
    refine Finset.sum_pos' (fun k _ => mul_nonneg (χ.nonneg k p) real_inner_self_nonneg)
      ⟨j, hjm, mul_pos hj (real_inner_self_pos.2 fun h => hv ?_)⟩
    exact hinj i j p hp (hsrc hjm) (h.trans (map_zero _).symm)
  have htrans : ∀ i k, ∀ p ∈ (c i).source ∩ (c k).source, ∀ u v,
      G i p u v = G k p (D i k (c i p) u) (D i k (c i p) v) := by
    intro i k p hp u v
    simp only [hsum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hchain i k j p ⟨hp, hsrc hj⟩]
    rfl
  have hGs : ∀ i, ContDiffOn ℝ ∞ (fun z => G i ((c i).symm z)) (c i).target := by
    intro i
    refine contMDiffOn_iff_contDiffOn.1 (ContMDiffOn.comp (g := G i) (t := (c i).source)
      (fun p hp => ?_) (hcs i) fun z hz => (c i).map_target hz)
    refine (χ.contMDiffAt_finsum fun j hj => ?_).contMDiffWithinAt
    have h1 : c i p ∈ ((c i).symm.trans (c j)).source :=
      ⟨(c i).map_source hp, by simpa [(c i).left_inv hp] using hχ j hj⟩
    have h2 : ContDiffAt ℝ ∞ (fun z => squarePullback (D i j z)) (c i p) :=
      contDiff_squarePullback.contDiffAt.comp _
        ((((hsmooth i j).fderiv_of_isOpen (OpenPartialHomeomorph.open_source _) le_rfl).contDiffAt
          ((OpenPartialHomeomorph.open_source _).mem_nhds h1)))
    exact h2.contMDiffAt.comp p ((hc i).contMDiffAt ((c i).open_source.mem_nhds hp))
  -- isothermal coordinates of the dilatation in each chart
  set μ : X → ℂ → ℂ := fun i z => formDilatation (G i ((c i).symm z)) with hμ
  have hμs : ∀ i, ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => μ i q.2) (univ ×ˢ (c i).target) := by
    rintro i ⟨t, z⟩ ⟨-, hz⟩
    have hp := (c i).map_target hz
    have h1 : ContDiffWithinAt ℝ ∞ (fun q : ℝ × ℂ => G i ((c i).symm q.2))
        (univ ×ˢ (c i).target) (t, z) :=
      ContDiffWithinAt.comp (g := fun z => G i ((c i).symm z)) (f := fun q : ℝ × ℂ => q.2) (t, z)
        (hGs i z hz) contDiff_snd.contDiffWithinAt fun q hq => hq.2
    exact (contDiffAt_formDilatation (hsymm i _) (hpos i _ hp)).comp_contDiffWithinAt
      (f := fun q : ℝ × ℂ => G i ((c i).symm q.2)) (t, z) h1
  have hiso : ∀ i, ∃ F : OpenPartialHomeomorph ℂ ℂ, c i i ∈ F.source ∧
      F.source ⊆ (c i).target ∧ ContDiffOn ℝ ∞ F F.source ∧ ContDiffOn ℝ ∞ F.symm F.target ∧
      ∀ z ∈ F.source, ∃ a : ℂ, a ≠ 0 ∧
        ∀ v, fderiv ℝ F z v = a * (v + μ i z * conj v) := by
    intro i
    obtain ⟨e, he0, hesub, hes, hes', hval⟩ := FloerAnalysis.Beltrami.exists_isothermal
      (isOpen_univ.prod (c i).open_target) (hμs i)
      (show ((0 : ℝ), c i i) ∈ univ ×ˢ (c i).target from ⟨trivial, (c i).map_source (hmem i)⟩)
      (norm_formDilatation_lt_one (hsymm i _)
        (hpos i _ ((c i).map_target ((c i).map_source (hmem i)))))
    have hfst : ∀ w ∈ e.target, (e.symm w).1 = w.1 := fun w hw => by
      have := (hval _ (e.map_target hw)).1
      rw [e.right_inv hw] at this
      exact this.symm
    refine ⟨
      { toFun := fun z => (e (0, z)).2
        invFun := fun w => (e.symm (0, w)).2
        source := {z | ((0 : ℝ), z) ∈ e.source}
        target := {w | ((0 : ℝ), w) ∈ e.target}
        map_source' := fun z hz => by
          have h1 := e.map_source hz
          rwa [show e (0, z) = (0, (e (0, z)).2) from Prod.ext (hval _ hz).1 rfl] at h1
        map_target' := fun w hw => by
          have h1 := e.map_target hw
          rwa [show e.symm (0, w) = (0, (e.symm (0, w)).2) from Prod.ext (hfst _ hw) rfl] at h1
        left_inv' := fun z hz => by
          have he : e (0, z) = (0, (e (0, z)).2) := Prod.ext (hval _ hz).1 rfl
          rw [← he, e.left_inv hz]
        right_inv' := fun w hw => by
          have he : e.symm (0, w) = (0, (e.symm (0, w)).2) := Prod.ext (hfst _ hw) rfl
          rw [← he, e.right_inv hw]
        open_source := e.open_source.preimage (Continuous.prodMk_right 0)
        open_target := e.open_target.preimage (Continuous.prodMk_right 0)
        continuousOn_toFun := continuous_snd.comp_continuousOn
          (e.continuousOn.comp (Continuous.prodMk_right 0).continuousOn fun z hz => hz)
        continuousOn_invFun := continuous_snd.comp_continuousOn
          (e.continuousOn_symm.comp (Continuous.prodMk_right 0).continuousOn fun z hz => hz) },
      he0, fun z hz => (hesub hz).2, ?_, ?_, fun z hz => ?_⟩
    · exact contDiff_snd.comp_contDiffOn
        (hes.comp (contDiff_prodMk_right (0 : ℝ)).contDiffOn fun z hz => hz)
    · exact contDiff_snd.comp_contDiffOn
        (hes'.comp (contDiff_prodMk_right (0 : ℝ)).contDiffOn fun z hz => hz)
    · obtain ⟨-, -, hd2, hd1⟩ := hval _ hz
      have hd : DifferentiableAt ℝ (fun q => (e q).2) ((0 : ℝ), z) :=
        differentiableAt_snd.comp _
          ((hes.contDiffAt (e.open_source.mem_nhds hz)).differentiableAt (by simp))
      refine ⟨_, hd2, fun v => ?_⟩
      have h2 : HasFDerivAt (fun w : ℂ => (e (0, w)).2)
          ((fderiv ℝ (fun q => (e q).2) (0, z)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) z :=
        hd.hasFDerivAt.comp z (hasFDerivAt_prodMk_right 0 z)
      show fderiv ℝ (fun w : ℂ => (e (0, w)).2) z v = _
      rw [h2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        FloerAnalysis.Beltrami.fderiv_zero_apply, hd1]
      ring
  choose F hF0 hFsub hFs hFs' hFd using hiso
  set h : X → OpenPartialHomeomorph X ℂ := fun i => (c i).trans (F i) with hh
  have hhmem : ∀ i, i ∈ (h i).source := fun i => ⟨hmem i, hF0 i⟩
  -- smooth compatibility with the given charts
  have hto : ∀ i j, ContDiffOn ℝ ∞ (h j ∘ (c i).symm) ((c i).symm.trans (h j)).source :=
    fun i j => (hFs j).comp ((hsmooth i j).mono fun z hz => ⟨hz.1, hz.2.1⟩) fun z hz => hz.2.2
  have hfrom : ∀ i j, ContDiffOn ℝ ∞ (c i ∘ (h j).symm) ((h j).symm.trans (c i)).source :=
    fun i j => (hsmooth j i).comp ((hFs' j).mono fun z hz => hz.1.1)
      fun z hz => ⟨hz.1.2, hz.2⟩
  -- the differential of a new chart in the given one is positive and conformal
  have hconf : ∀ i, ∀ z ∈ (F i).source, 0 < (fderiv ℝ (F i) z).det ∧ ∃ k > 0, ∀ u v,
      G i ((c i).symm z) u v = k * ⟪fderiv ℝ (F i) z u, fderiv ℝ (F i) z v⟫ := by
    intro i z hz
    have hp := (c i).map_target (hFsub i hz)
    obtain ⟨a, ha, hA⟩ := hFd i z hz
    obtain ⟨hT0, hform⟩ := form_eq_scale_mul (hsymm i _) (hpos i _ hp)
    refine ⟨?_, formTotal (G i ((c i).symm z)) / 4 / normSq a,
      div_pos (by positivity) (normSq_pos.2 ha), fun u v => ?_⟩
    · have hlt := norm_formDilatation_lt_one (hsymm i _) (hpos i _ hp)
      have hw := StableMappingClass.Moduli.eq_wirtinger_of_fderiv_apply (f := F i) (z := z)
        (a := a) (b := a * μ i z) fun w => by rw [hA]; ring
      rw [StableMappingClass.Moduli.det_fderiv, hw.1, hw.2, normSq_mul,
        normSq_eq_norm_sq (μ i z)]
      nlinarith [mul_pos (normSq_pos.2 ha)
        (show 0 < 1 - ‖μ i z‖ ^ 2 by nlinarith [norm_nonneg (μ i z)])]
    · have hn := (normSq_pos.2 ha).ne'
      rw [hform, hA, hA, Complex.inner, map_mul,
        show ∀ b b' : ℂ, a * b' * (conj a * conj b) = (a * conj a) * (b' * conj b) from
          fun _ _ => by ring, mul_conj, re_ofReal_mul, mul_comm (conj _) (_ : ℂ)]
      simp only [μ]
      field_simp
  -- changes of the new charts are complex differentiable
  have hhol : ∀ i j, ∀ w ∈ ((h i).symm.trans (h j)).source,
      DifferentiableAt ℂ (h j ∘ (h i).symm) w := by
    rintro i j w ⟨⟨hw1, hw2⟩, hw3, hw4⟩
    set z := (F i).symm w
    have hz : z ∈ (F i).source := (F i).map_target hw1
    set p := (c i).symm z
    have hp : p ∈ (c i).source := (c i).map_target hw2
    have hpj : p ∈ (c j).source := hw3
    have hz' : c j p ∈ (F j).source := hw4
    have hcp : c i p = z := (c i).right_inv hw2
    have hT1 : z ∈ ((c i).symm.trans (c j)).source := ⟨hw2, hpj⟩
    set R : ℂ →L[ℝ] ℂ := D i j z
    set L : ℂ →L[ℝ] ℂ := fderiv ℝ (h j ∘ (h i).symm) w
    have dI := ((hFs' i).contDiffAt ((F i).open_target.mem_nhds hw1)).differentiableAt (by simp)
    have dT := ((hsmooth i j).contDiffAt
      ((OpenPartialHomeomorph.open_source _).mem_nhds hT1)).differentiableAt (by simp)
    have dJ := ((hFs j).contDiffAt ((F j).open_source.mem_nhds hz')).differentiableAt (by simp)
    have hd : DifferentiableAt ℝ (h j ∘ (h i).symm) w :=
      DifferentiableAt.comp (g := F j) w dJ
        (DifferentiableAt.comp (g := c j ∘ (c i).symm) w dT dI)
    have hL : L = (fderiv ℝ (F j) (c j p)).comp (R.comp (fderiv ℝ (F i).symm w)) := by
      show fderiv ℝ (F j ∘ ((c j ∘ (c i).symm) ∘ (F i).symm)) w = _
      rw [fderiv_comp (f := (c j ∘ (c i).symm) ∘ (F i).symm) (g := F j) w dJ
        (DifferentiableAt.comp (g := c j ∘ (c i).symm) w dT dI),
        fderiv_comp (f := (F i).symm) (g := c j ∘ (c i).symm) w dT dI]
      rfl
    have hId : (fderiv ℝ (F i) z).comp (fderiv ℝ (F i).symm w) = ContinuousLinearMap.id ℝ ℂ := by
      have he : F i ∘ (F i).symm =ᶠ[𝓝 w] id := by
        filter_upwards [(F i).open_target.mem_nhds hw1] with x hx
        exact (F i).right_inv hx
      have h0 := fderiv_comp (f := (F i).symm) (g := F i) w
        (((hFs i).contDiffAt ((F i).open_source.mem_nhds hz)).differentiableAt (by simp)) dI
      rw [he.fderiv_eq, fderiv_id] at h0
      exact h0.symm
    obtain ⟨hdi, k, hk, hki⟩ := hconf i z hz
    obtain ⟨hdj, k', hk', hkj⟩ := hconf j _ hz'
    rw [(c j).left_inv hpj] at hkj
    have hdetL : 0 < L.det := by
      have hmul : ∀ A B : ℂ →L[ℝ] ℂ, (A.comp B).det = A.det * B.det := fun A B =>
        LinearMap.det_comp (A : ℂ →ₗ[ℝ] ℂ) B
      have h1 : (fderiv ℝ (F i) z).det * (fderiv ℝ (F i).symm w).det = 1 := by
        rw [← hmul, hId]
        exact LinearMap.det_id
      rw [hL, hmul, hmul]
      have hS : 0 < (fderiv ℝ (F i).symm w).det := by
        by_contra! hle
        linarith [mul_nonpos_of_nonneg_of_nonpos hdi.le hle]
      exact mul_pos hdj (mul_pos (hdet i j z hT1) hS)
    obtain ⟨a, -, ha⟩ := exists_eq_mul_shear (B := innerSL ℝ) hdetL (div_pos hk' hk) fun u v => by
      have h1 := hki (fderiv ℝ (F i).symm w u) (fderiv ℝ (F i).symm w v)
      have hu : ∀ x, fderiv ℝ (F i) z (fderiv ℝ (F i).symm w x) = x :=
        fun x => ContinuousLinearMap.ext_iff.1 hId x
      rw [hu u, hu v, htrans i j p ⟨hp, hpj⟩, hcp, hkj] at h1
      rw [innerSL_apply_apply, hL]
      have h2 : (conj ((fderiv ℝ (F j) (c j p)) (R (fderiv ℝ (F i).symm w u))) *
          (fderiv ℝ (F j) (c j p)) (R (fderiv ℝ (F i).symm w v))).re =
          ⟪(fderiv ℝ (F j) (c j p)) (R (fderiv ℝ (F i).symm w u)),
            (fderiv ℝ (F j) (c j p)) (R (fderiv ℝ (F i).symm w v))⟫ := by
        rw [Complex.inner, mul_comm]
      simp only [ContinuousLinearMap.comp_apply, h2]
      field_simp
      linarith
    have h0 : formDilatation (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) = 0 :=
      formDilatation_eq_of_form_eq one_pos (by simp) fun u v => by
        rw [show (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) u v = ⟪u, v⟫ from rfl, Complex.inner]
        simp
        ring
    rw [h0] at ha
    refine (differentiableAt_iff_restrictScalars ℝ hd).2
      ⟨a • (1 : ℂ →L[ℂ] ℂ), ContinuousLinearMap.ext fun v => ?_⟩
    rw [show fderiv ℝ (h j ∘ (h i).symm) w v = L v from rfl, ha v]
    simp
  -- where the given changes of coordinates are conformal, so are the new charts
  have hsame : ∀ i j, ∀ p ∈ (c i).source ∩ (h j).source,
      (∀ i j, p ∈ (c i).source → p ∈ (c j).source →
        DifferentiableAt ℂ (c j ∘ (c i).symm) (c i p)) →
      DifferentiableAt ℂ (h j ∘ (c i).symm) (c i p) ∧
        DifferentiableAt ℂ (c i ∘ (h j).symm) (h j p) := by
    rintro i j p ⟨hpi, hpj, hpF⟩ hc'
    have hzero : μ j (c j p) = 0 := by
      have hcoef : ∀ k ∈ χ.finsupport p, ∃ s : ℝ, ∀ u v,
          ⟪D j k (c j p) u, D j k (c j p) v⟫ = s * ⟪u, v⟫ := by
        intro k hk
        have hdk := hc' j k hpj (hsrc hk)
        refine ⟨normSq (deriv (c k ∘ (c j).symm) (c j p)), fun u v => ?_⟩
        have hmul : ∀ w, D j k (c j p) w = w * deriv (c k ∘ (c j).symm) (c j p) := fun w => by
          show fderiv ℝ (c k ∘ (c j).symm) (c j p) w = _
          rw [(hdk.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
          rfl
        rw [hmul, hmul, Complex.inner, Complex.inner, map_mul, mul_mul_mul_comm,
          mul_conj, mul_comm, re_ofReal_mul]
      choose! s hs using hcoef
      have hform : ∀ u v, G j p u v = (∑ k ∈ χ.finsupport p, χ k p * s k) * ⟪u, v⟫ := by
        intro u v
        rw [hsum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k hk => by rw [hs k hk, mul_assoc]
      show formDilatation (G j ((c j).symm (c j p))) = 0
      rw [(c j).left_inv hpj]
      refine formDilatation_eq_of_form_eq (c := ∑ k ∈ χ.finsupport p, χ k p * s k) ?_ (by simp)
        fun u v => ?_
      · have h1 := hform 1 1
        have h2 := hpos j p hpj 1 one_ne_zero
        rw [h1, real_inner_self_eq_norm_sq, norm_one, one_pow, mul_one] at h2
        exact h2
      · rw [hform, Complex.inner]
        simp [mul_comm]
    obtain ⟨a, ha, hA⟩ := hFd j (c j p) hpF
    have hFc : HasDerivAt (F j) a (c j p) := by
      have hd := ((hFs j).contDiffAt ((F j).open_source.mem_nhds hpF)).differentiableAt (by simp)
      refine (hasFDerivAt_of_restrictScalars ℝ hd.hasFDerivAt
        (f' := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a) ?_).hasDerivAt.congr_deriv (by simp)
      ext v
      refine Eq.trans ?_ (hA v).symm
      rw [hzero]
      simp [mul_comm]
    have hFi : DifferentiableAt ℂ (F j).symm (F j (c j p)) := by
      refine (OpenPartialHomeomorph.hasDerivAt_symm (F j) ((F j).map_source hpF) ha ?_)
        |>.differentiableAt
      rwa [(F j).left_inv hpF]
    have e₁ : (c j ∘ (c i).symm) (c i p) = c j p := congrArg (c j) ((c i).left_inv hpi)
    have hFc' : DifferentiableAt ℂ (F j) ((c j ∘ (c i).symm) (c i p)) := by
      rw [e₁]
      exact hFc.differentiableAt
    have hout : DifferentiableAt ℂ (c i ∘ (c j).symm) ((F j).symm (F j (c j p))) := by
      rw [show (F j).symm (F j (c j p)) = c j p from (F j).left_inv hpF]
      exact hc' j i hpj hpi
    exact ⟨DifferentiableAt.comp (g := F j) (c i p) hFc' (hc' i j hpi hpj),
      DifferentiableAt.comp (g := c i ∘ (c j).symm) (f := (F j).symm) (F j (c j p)) hout hFi⟩
  refine ⟨⟨range h, h, hhmem, mem_range_self⟩, ?_,
    fun i j => ⟨hto i j, hfrom i j, fun z hz => ?_, hsame i j⟩⟩
  · let cs : ChartedSpace ℂ X := ⟨range h, h, hhmem, mem_range_self⟩
    exact
      { toIsManifold := by
          refine isManifold_of_contDiffOn _ _ X ?_
          rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
          have hd : DifferentiableOn ℂ (h j ∘ (h i).symm) ((h i).symm.trans (h j)).source :=
            fun w hw => (hhol i j w hw).differentiableWithinAt
          simpa using (hd.analyticOnNhd ((h i).symm.trans (h j)).open_source).contDiffOn
            (n := ω) ((h i).symm.trans (h j)).open_source.uniqueDiffOn
        toT2Space := inferInstance }
  · show 0 < (fderiv ℝ (F j ∘ (c j ∘ (c i).symm)) z).det
    have h1 : z ∈ ((c i).symm.trans (c j)).source := ⟨hz.1, hz.2.1⟩
    rw [fderiv_comp z (((hFs j).contDiffAt ((F j).open_source.mem_nhds hz.2.2)).differentiableAt
        (by simp)) (((hsmooth i j).contDiffAt
          ((OpenPartialHomeomorph.open_source _).mem_nhds h1)).differentiableAt (by simp))]
    have := mul_pos (hconf j _ hz.2.2).1 (hdet i j z h1)
    rwa [show ((fderiv ℝ (F j) ((c j ∘ (c i).symm) z)).comp
        (fderiv ℝ (c j ∘ (c i).symm) z)).det = _ from LinearMap.det_comp
          (fderiv ℝ (F j) ((c j ∘ (c i).symm) z) : ℂ →ₗ[ℝ] ℂ) _]

/-- **A smooth oriented surface is a Riemann surface**: charts to `ℂ` with smooth changes of
coordinates of positive Jacobian have a holomorphic atlas smoothly and positively compatible with
them. -/
theorem exists_riemannSurface_of_positiveCharts {X : Type*} [TopologicalSpace X] [T2Space X]
    [SigmaCompactSpace X] (c : X → OpenPartialHomeomorph X ℂ) (hmem : ∀ x, x ∈ (c x).source)
    (hsmooth : ∀ x y, ContDiffOn ℝ ∞ (c y ∘ (c x).symm) ((c x).symm.trans (c y)).source)
    (hdet : ∀ x y, ∀ z ∈ ((c x).symm.trans (c y)).source,
      0 < (fderiv ℝ (c y ∘ (c x).symm) z).det) :
    ∃ _ : ChartedSpace ℂ X, RiemannSurface X ∧ ∀ x y : X,
      ContDiffOn ℝ ∞ (chartAt ℂ y ∘ (c x).symm) ((c x).symm.trans (chartAt ℂ y)).source ∧
      ContDiffOn ℝ ∞ (c x ∘ (chartAt ℂ y).symm) ((chartAt ℂ y).symm.trans (c x)).source ∧
      ∀ z ∈ ((c x).symm.trans (chartAt ℂ y)).source,
        0 < (fderiv ℝ (chartAt ℂ y ∘ (c x).symm) z).det := by
  obtain ⟨cs, hR, h⟩ := exists_riemannSurface_of_positiveCharts_conformal c hmem hsmooth hdet
  exact ⟨cs, hR, fun x y => ⟨(h x y).1, (h x y).2.1, (h x y).2.2.1⟩⟩

end Manifold
