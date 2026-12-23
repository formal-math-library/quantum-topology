import Canon.CobordismLow.Framed.Surface
import Canon.Lemmas.CobordismLow.Submanifold
import Canon.Lemmas.Manifold.SubmersionChart
import Canon.Lemmas.MarkedSurface.Moves.LineChart
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Line charts and charts of a submanifold

In a line chart `MarkedSurface.IsLineChart M L ψ` of a surface the set `L` is the real axis, and no
marked point lies in its domain. Such charts are topological. Off the marked points they are the
charts in which a curve diagram is a line. On a two-dimensional vector space the smooth ones exist
exactly where `L` has an official chart `CobordismLow.SubmanifoldChart 1 L` of a smooth submanifold.
A set with a corner has a line chart there, but no chart of a smooth submanifold.

## Main results

* `Published3.Links.planarAt_iff_exists_isLineChart`: line charts and curve diagrams.
* `Published3.Links.exists_submanifoldChart_iff_exists_isLineChart`: the smooth line charts are the
  charts of one-dimensional submanifolds.
* `Published3.Links.exists_isLineChart_corner`,
  `Published3.Links.not_exists_submanifoldChart_corner`: the corner.
-/

open Set Module
open scoped ContDiff Manifold Topology

namespace Published3.Links

open MarkedSurface CobordismLow

section Topological

variable {S : Type*} [TopologicalSpace S] {M L : Set S}

/-- A chart sends the part of `L` in its domain onto the part of the real axis in its image exactly
when the points of `L` are those with a real coordinate. -/
theorem image_inter_source_eq_iff {ψ : OpenPartialHomeomorph S ℂ} :
    ψ '' (L ∩ ψ.source) = {z : ℂ | z.im = 0} ∩ ψ.target ↔
      ∀ y ∈ ψ.source, (y ∈ L ↔ (ψ y).im = 0) := by
  refine ⟨fun h y hy => ⟨fun hL => ?_, fun h0 => ?_⟩, fun h => ?_⟩
  · exact (h.subset (mem_image_of_mem _ ⟨hL, hy⟩)).1
  · obtain ⟨y', hy', e⟩ := h.superset ⟨h0, ψ.map_source hy⟩
    exact ψ.injOn hy'.2 hy e ▸ hy'.1
  · ext z
    constructor
    · rintro ⟨y, ⟨hL, hy⟩, rfl⟩
      exact ⟨(h y hy).1 hL, ψ.map_source hy⟩
    · rintro ⟨h0, hz⟩
      refine ⟨ψ.symm z, ⟨(h _ (ψ.map_target hz)).2 ?_, ψ.map_target hz⟩, ψ.right_inv hz⟩
      rwa [ψ.right_inv hz]

/-- A chart is a line chart when its domain has no marked point and it gives real coordinates
exactly to the points of the set. -/
theorem isLineChart_iff {ψ : OpenPartialHomeomorph S ℂ} :
    IsLineChart M L ψ ↔ ψ.source ∩ M = ∅ ∧ ∀ y ∈ ψ.source, (y ∈ L ↔ (ψ y).im = 0) :=
  and_congr_right fun _ => image_inter_source_eq_iff

/-- **Line charts of a curve diagram.** For a closed set of marked points, a set looks like a line
near the unmarked point `p`, as a curve diagram does off its crossings, exactly when it has a line
chart that sends `p` to the origin. -/
theorem planarAt_iff_exists_isLineChart (hM : IsClosed M) {p : S} (hp : p ∉ M) :
    PlanarAt L p {z | z.im = 0} ↔
      ∃ ψ : OpenPartialHomeomorph S ℂ, p ∈ ψ.source ∧ ψ p = 0 ∧ IsLineChart M L ψ := by
  constructor
  · rintro ⟨e, hpe, he, h⟩
    refine ⟨e.restrOpen Mᶜ hM.isOpen_compl, ⟨hpe, hp⟩, he, isLineChart_iff.2 ⟨?_, fun y hy => ?_⟩⟩
    · exact eq_empty_of_forall_notMem fun q hq => hq.1.2 hq.2
    · exact image_inter_source_eq_iff.1 h y hy.1
  · rintro ⟨ψ, hpψ, hψ, h⟩
    exact ⟨ψ, hpψ, hψ, h.2⟩

end Topological

section Smooth

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {M L : Set V} {p : V}

/-- A smooth line chart gives a chart of a one-dimensional submanifold. -/
theorem exists_submanifoldChart_of_isLineChart {ψ : OpenPartialHomeomorph V ℂ}
    (h : IsLineChart M L ψ) (hψ : ContDiffOn ℝ ∞ ψ ψ.source)
    (hψ' : ContDiffOn ℝ ∞ ψ.symm ψ.target) (hpL : p ∈ L) (hp : p ∈ ψ.source) :
    ∃ c : SubmanifoldChart 1 L, p ∈ c.source := by
  have hl := (isLineChart_iff.1 h).2
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ψ.open_target _ (ψ.map_source hp)
  have him : ((ψ p).re : ℂ) = ψ p := Complex.ext rfl ((hl p hp).1 hpL).symm
  have hmem : ∀ x : Fin 1 → ℝ, x ∈ {x : Fin 1 → ℝ | |x 0 - (ψ p).re| < ε} →
      (x 0 : ℂ) ∈ Metric.ball (ψ p) ε := fun x hx => by
    rw [Metric.mem_ball, ← him, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]
    exact hx
  exact ⟨{
    domain := {x | |x 0 - (ψ p).re| < ε}
    source := ψ.source ∩ ψ ⁻¹' Metric.ball (ψ p) ε
    param := fun x => ψ.symm (x 0 : ℂ)
    coord := fun y _ => (ψ y).re
    isOpen_domain := isOpen_lt (by fun_prop) continuous_const
    isOpen_source := ψ.isOpen_inter_preimage Metric.isOpen_ball
    contDiffOn_param := hψ'.comp (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 0)).contDiffOn
      fun x hx => hball (hmem x hx)
    contDiffOn_coord := contDiffOn_pi.2 fun _ => Complex.reCLM.contDiff.comp_contDiffOn
      (hψ.mono inter_subset_left)
    param_mem := fun x hx => by
      have ht := hball (hmem x hx)
      refine ⟨(hl _ (ψ.map_target ht)).2 ?_, ψ.map_target ht, ?_⟩
      · rw [ψ.right_inv ht, Complex.ofReal_im]
      · rw [mem_preimage, ψ.right_inv ht]
        exact hmem x hx
    coord_mem := fun y hy => by
      have := hy.2
      rw [mem_preimage, Metric.mem_ball, Complex.dist_eq] at this
      exact lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (ψ y - ψ p)) this
    coord_param := fun x hx => by
      funext i
      rw [ψ.right_inv (hball (hmem x hx)), Complex.ofReal_re, Subsingleton.elim i 0]
    param_coord := fun y hy => by
      have : ((ψ y).re : ℂ) = ψ y := Complex.ext rfl ((hl y hy.2.1).1 hy.1).symm
      rw [this, ψ.left_inv hy.2.1] }, hp, Metric.mem_ball_self hε⟩

/-- A chart of a one-dimensional submanifold of a two-dimensional space gives a smooth line
chart. -/
theorem exists_isLineChart_of_submanifoldChart (hV : finrank ℝ V = 2) (hM : IsClosed M)
    (c : SubmanifoldChart 1 L) (hpL : p ∈ L) (hpM : p ∉ M) (hp : p ∈ c.source) :
    ∃ ψ : OpenPartialHomeomorph V ℂ, p ∈ ψ.source ∧ IsLineChart M L ψ ∧
      ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target := by
  have : FiniteDimensional ℝ V := .of_finrank_pos (by omega)
  set D := fderiv ℝ c.coord p
  set P := fderiv ℝ c.param (c.coord p)
  have hDP : ∀ a, D (P a) = a := fun a => by
    have := c.fderiv_coord_param (c.coord_mem p hp) a
    rwa [c.param_coord p ⟨hpL, hp⟩] at this
  have hker : finrank ℝ (LinearMap.ker D.toLinearMap) = 1 := by
    have h1 := D.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 fun a => ⟨P a, hDP a⟩, finrank_top, finrank_fin_fun, hV] at h1
    omega
  obtain ⟨⟨v, hv⟩, hv0, hspan⟩ := finrank_eq_one_iff'.1 hker
  obtain ⟨l, hl⟩ := SeparatingDual.exists_eq_one (R := ℝ) (x := v) fun h => hv0 (Subtype.ext h)
  -- the second coordinate measures the distance from the submanifold
  set Φ : V → ℂ := fun q => Complex.equivRealProdCLM.symm (c.coord q 0, l (q - c.param (c.coord q)))
  have hsm : ContDiffOn ℝ ∞ (fun q => c.param (c.coord q)) c.source :=
    c.contDiffOn_param.comp c.contDiffOn_coord c.coord_mem
  have hΦs : ContDiffOn ℝ ∞ Φ c.source := Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn
    (((contDiff_apply ℝ ℝ 0).comp_contDiffOn c.contDiffOn_coord).prodMk
      (l.contDiff.comp_contDiffOn (contDiffOn_id.sub hsm)))
  have hd : HasFDerivAt Φ (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      (((ContinuousLinearMap.proj 0).comp D).prod
        (l.comp (ContinuousLinearMap.id ℝ V - P.comp D)))) p := by
    have hc := (c.differentiableAt_coord hp).hasFDerivAt
    have hc' := (c.differentiableAt_param (c.coord_mem p hp)).hasFDerivAt.comp p hc
    have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt.comp p hc
    exact Complex.equivRealProdCLM.symm.hasFDerivAt.comp p
      (h0.prodMk (l.hasFDerivAt.comp p ((hasFDerivAt_id p).sub hc')))
  have hinj : Function.Injective (fderiv ℝ Φ p) := by
    rw [hd.fderiv, injective_iff_map_eq_zero]
    intro w hw
    have hw' := Complex.equivRealProdCLM.symm.map_eq_zero_iff.1 hw
    have h1 : D w = 0 := funext fun i => by
      rw [Subsingleton.elim i 0]
      exact congrArg Prod.fst hw'
    have h2 : l (w - P (D w)) = 0 := congrArg Prod.snd hw'
    obtain ⟨t, ht⟩ := hspan ⟨w, h1⟩
    have ht' : t • v = w := congrArg Subtype.val ht
    rw [h1, map_zero, sub_zero, ← ht', map_smul, hl, smul_eq_mul, mul_one] at h2
    rw [← ht', h2, zero_smul]
  have hbij : Function.Bijective (fderiv ℝ Φ p) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ Φ p).toLinearMap) (by rw [hV, Complex.finrank_real_complex])).1 hinj⟩
  obtain ⟨e, hpe, -, hef, he, he'⟩ :=
    Manifold.exists_openPartialHomeomorph_of_bijective_fderiv (J := 𝓘(ℝ, V)) c.isOpen_source hp
      (contMDiffOn_iff_contDiffOn.2 hΦs) hbij
  set U : Set V := (c.source ∩ (fun q => c.param (c.coord q)) ⁻¹' e.source) \ M
  have hU : IsOpen U :=
    (hsm.continuousOn.isOpen_inter_preimage c.isOpen_source e.open_source).sdiff hM
  refine ⟨e.restrOpen U hU, ⟨hpe, ⟨hp, ?_⟩, hpM⟩, isLineChart_iff.2 ⟨?_, fun q hq => ?_⟩,
    (contMDiffOn_iff_contDiffOn.1 he).mono inter_subset_left,
    (contMDiffOn_iff_contDiffOn.1 he').mono inter_subset_left⟩
  · rwa [mem_preimage, c.param_coord p ⟨hpL, hp⟩]
  · exact eq_empty_of_forall_notMem fun q hq => hq.1.2.2 hq.2
  · have hqs : q ∈ c.source := hq.2.1.1
    have him : (e q).im = l (q - c.param (c.coord q)) := congrArg Complex.im (hef q hq.1)
    refine ⟨fun hL => ?_, fun h => ?_⟩
    · exact him.trans (by rw [c.param_coord q ⟨hL, hqs⟩, sub_self, map_zero])
    · have hqe : c.param (c.coord q) ∈ e.source := hq.2.1.2
      have : e (c.param (c.coord q)) = e q := by
        rw [hef _ hqe, hef _ hq.1]
        refine congrArg Complex.equivRealProdCLM.symm (Prod.ext ?_ ?_)
        · rw [c.coord_param _ (c.coord_mem q hqs)]
        · rw [c.coord_param _ (c.coord_mem q hqs), sub_self, map_zero]
          exact (him.symm.trans h).symm
      exact e.injOn hqe hq.1 this ▸ (c.param_mem _ (c.coord_mem q hqs)).1

/-- **Smooth line charts.** In a real vector space of dimension two, and for a closed set of marked
points, a set has an official chart of a one-dimensional submanifold at one of its unmarked points
exactly when it has a line chart there that is smooth with smooth inverse. -/
theorem exists_submanifoldChart_iff_exists_isLineChart (hV : finrank ℝ V = 2) (hM : IsClosed M)
    (hpL : p ∈ L) (hpM : p ∉ M) :
    (∃ c : SubmanifoldChart 1 L, p ∈ c.source) ↔
      ∃ ψ : OpenPartialHomeomorph V ℂ, p ∈ ψ.source ∧ IsLineChart M L ψ ∧
        ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target :=
  ⟨fun ⟨c, hp⟩ => exists_isLineChart_of_submanifoldChart hV hM c hpL hpM hp,
    fun ⟨_, hp, h, hψ, hψ'⟩ => exists_submanifoldChart_of_isLineChart h hψ hψ' hpL hp⟩

end Smooth

/-- The graph of the absolute value has a line chart at its corner. -/
theorem exists_isLineChart_corner :
    ∃ ψ : OpenPartialHomeomorph ℂ ℂ, 0 ∈ ψ.source ∧ IsLineChart ∅ {z : ℂ | z.im = |z.re|} ψ := by
  let h : ℂ ≃ₜ ℂ := {
    toFun := fun z => ⟨z.re, z.im - |z.re|⟩
    invFun := fun z => ⟨z.re, z.im + |z.re|⟩
    left_inv := fun z => Complex.ext rfl (sub_add_cancel _ _)
    right_inv := fun z => Complex.ext rfl (add_sub_cancel_right _ _)
    continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
      (Complex.continuous_re.prodMk (Complex.continuous_im.sub Complex.continuous_re.abs))
    continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp
      (Complex.continuous_re.prodMk (Complex.continuous_im.add Complex.continuous_re.abs)) }
  exact ⟨h.toOpenPartialHomeomorph, mem_univ _, isLineChart_iff.2 ⟨inter_empty _, fun z _ =>
    sub_eq_zero.symm⟩⟩

/-- The graph of the absolute value has no chart of a smooth submanifold at its corner. -/
theorem not_exists_submanifoldChart_corner :
    ¬∃ c : SubmanifoldChart 1 {z : ℂ | z.im = |z.re|}, 0 ∈ c.source := by
  rintro ⟨c, hc⟩
  have h0 : c.param (c.coord 0) = 0 := c.param_coord 0 ⟨by simp, hc⟩
  have hx := c.coord_mem 0 hc
  have hd := (c.differentiableAt_param hx).hasFDerivAt
  -- a functional that is not negative on the graph vanishes on the tangent vectors
  have key : ∀ l : ℂ →L[ℝ] ℝ, (∀ z ∈ {z : ℂ | z.im = |z.re|}, 0 ≤ l z) →
      ∀ a, l (fderiv ℝ c.param (c.coord 0) a) = 0 := fun l hl a => by
    have hmin : IsLocalMin (l ∘ c.param) (c.coord 0) := by
      filter_upwards [c.isOpen_domain.mem_nhds hx] with y hy
      rw [Function.comp_apply, Function.comp_apply, h0, map_zero]
      exact hl _ (c.param_mem y hy).1
    exact DFunLike.congr_fun (hmin.hasFDerivAt_eq_zero (l.hasFDerivAt.comp _ hd)) a
  have h1 := key (Complex.imCLM - Complex.reCLM) (fun z hz => by
    have hz' : z.im = |z.re| := hz
    simpa [hz'] using le_abs_self z.re) 1
  have h2 := key (Complex.imCLM + Complex.reCLM) (fun z hz => by
    have hz' : z.im = |z.re| := hz
    have := neg_abs_le z.re
    simp only [add_apply, Complex.imCLM_apply, Complex.reCLM_apply]
    linarith) 1
  simp only [sub_apply, add_apply, Complex.imCLM_apply,
    Complex.reCLM_apply] at h1 h2
  have h3 : fderiv ℝ c.param (c.coord 0) 1 = 0 :=
    Complex.ext (by simp; linarith) (by simp; linarith)
  have h4 := c.fderiv_coord_param hx 1
  rw [h3, map_zero] at h4
  exact zero_ne_one (congrFun h4 0)

end Published3.Links
